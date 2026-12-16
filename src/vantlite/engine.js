// VantLite build orchestrator: parse+compile to IR, lower to the register
// machine, assign a per-build opcode map, pack+compress+encrypt, and wrap the
// image with the decoder tables and the runtime. Every build is a fully
// self-contained file; the interpreter path is always used (no native layer).
import * as vlFs from 'fs';
import { compileProgram, CompileError } from './compiler.js';
import { lower, ARITY } from './register.js';
import { encode, compress, inflateLua } from './pack.js';
import { compact, renameOutsideStrings, makeLocalMap, spans } from './lua.js';
import { runtime } from './runtime.js';
import { collectNatives } from './native.js';
import cipher from './cipher.js';

function collectOps(p, used) {
  p.code.forEach((ins) => used.add(ins[0]));
  p.protos.forEach((c) => collectOps(c, used));
}

export function build(source, opts = {}) {
  if (typeof source !== 'string' || !source.trim()) throw new Error('Lua source is required');
  let program;
  try {
    program = compileProgram(source);
  } catch (error) {
    if (error instanceof CompileError || error.line) {
      error.code = 'VANTLITE_COMPILE';
      throw error;
    }
    throw error;
  }
  const reg = lower(program.proto);
  const natives = opts.nativeFactories ? collectNatives(reg) : [];
  const used = new Set();
  collectOps(reg, used);
  const rng = cipher.makeRng(opts.seedHex ? Buffer.from(opts.seedHex, 'hex') : null);
  // Constantes de la schedule UNROLLED por build (idea 4). Multiplicadores
  // chicos (< 2^21): todo producto queda < 2^53 y es EXACTO igual en los
  // doubles de JS y de Lua.
  const SC = {
    c1: 1 + (cipher.u32(rng) % 2097151),
    c2: cipher.u32(rng),
    c3: 1 + (cipher.u32(rng) % 2097151),
    c4: cipher.u32(rng),
    c5: 1 + (cipher.u32(rng) % 2097151),
    c6: cipher.u32(rng),
  };
  // Misma mezcla unrolled que pack y runtime (5 rondas, sin loop).
  const vlMixJ = (a, b, c, d) => {
    let v = (a * SC.c1 + SC.c2 + (b % 4294967296)) % 4294967296;
    v = (v * SC.c3 + SC.c4 + (c % 4294967296)) % 4294967296;
    v = (v * SC.c5 + SC.c6 + (d % 4294967296)) % 4294967296;
    v = (v * SC.c1 + SC.c2 + ((b + c) % 4294967296)) % 4294967296;
    v = (v * SC.c3 + SC.c4 + ((a + d) % 4294967296)) % 4294967296;
    return v >>> 0;
  };
  const values = cipher.shuffled(Array.from({ length: 127 }, (_, i) => i + 1), rng);
  const opcodes = Object.fromEntries(Object.keys(ARITY).map((op, i) => [op, values[i]]));
  if (process.env.VL_MAP_DBG) console.log('DBGMAP ' + JSON.stringify(opcodes));
  // Strings del runtime codificadas por build (XOR con clave derivada del mapa
  // de opcodes): el output no contiene ningun string legible del motor.
  let strAcc = 0;
  for (const k in opcodes) strAcc = (strAcc + opcodes[k] * 31) % 65536;
  const STRK = strAcc % 255;
  const M0 = cipher.u32(rng);
  // Master de la schedule (VLR6): la MISMA mezcla unrolled que recorre el
  // runtime; ninguna formula de una linea reconocible.
  const masterM = vlMixJ(STRK, 0, 0, M0);
  // Constante por build de las claves de PIEZA (derivadas en el loader,
  // nunca viajan en el wire).
  const M1 = cipher.u32(rng);

  // Suma modular en vez de XOR: sin operadores bit a bit, corre igual en
  // cualquier Lua 5.1/Luau.
  const encStr = (s) => Array.from(Buffer.from(s, 'utf8'), (b) => (b + STRK) % 256);
  // Idea 14: cada nombre global que usa el programa se reemplaza por un
  // alias por build; el par (alias, nombre real) viaja cifrado con la STRK
  // y el ambiente que ve el programa es un proxy que resuelve el alias.
  const aliases = [];
  {
    const aliasOf = new Map();
    const aliasBack = new Map();
    const walk = (p) => {
      p.code.forEach((ins) => {
        const op = ins[0];
        if (op === 'GLOBAL' || op === 'SETGLOBAL') {
          const cidx = op === 'GLOBAL' ? ins[2] : ins[1];
          // Los operandos de const del compilador van en base 1 (el runtime
          // lee la tabla en base 1); el array JS de consts es base 0.
          const slot = cidx - 1;
          let real = p.consts[slot];
          // Una pasada previa sobre esta misma const pudo reemplazarla por
          // su alias: resolver de vuelta al nombre real para no crear un
          // alias del alias cuando el mismo global se usa mas de una vez.
          if (aliasBack.has(real)) real = aliasBack.get(real);
          if (typeof real === 'string' && real) {
            if (!aliasOf.has(real)) {
              const al = '_g' + aliasOf.size.toString(36) + (cipher.u32(rng) % 1679616).toString(36);
              aliasOf.set(real, al);
              aliasBack.set(al, real);
              aliases.push({ a: encStr(al), r: encStr(real) });
            }
            p.consts[slot] = aliasOf.get(real);
          }
        }
      });
      p.protos.forEach(walk);
    };
    walk(reg);
  }
  const strs = {
    dam: encStr('[Hyperium] imagen daniada'),
    err: encStr('[Hyperium] error de ejecucion'),
    blok: encStr('[Infernus] bloque alterado'),
    hook: encStr('__INFERNUS_DUMP_REPORT__'),
    magic: encStr('VLR6'),
    integrity: encStr('[Hyperium] Image integrity check failed'),
    lz: encStr('[VantLite] Damaged image'),
    vm: encStr('[Infernus] runtime daniado'),
  };
  const image = encode(
    [{ requireSuccess: false, proto: reg }],
    [],
    opcodes,
    null,
    // Lane keys por proto, consumidas en el mismo orden en que el encoder
    // recorre los protos; quedan dentro de la imagen cifrada.
    () => ({ seed: cipher.u32(rng) % 127, step: 1 + (cipher.u32(rng) % 126) }),
    // STRK llega al encoder: magic, templates y strings del pool viajan
    // codificados en la imagen (un dump no ve nada legible).
    STRK,
    // Master de la schedule: mezcla unrolled de la STRK con una constante
    // por build; las claves de bloque se DERIVAN de vlM + hash del padre +
    // hash propio + id, nada viaja guardado en la imagen.
    masterM,
    // Constantes de la schedule unrolled: pack y runtime las comparten.
    SC,
  );
  const originalBytes = image.bytes.length;
  const zipped = compress(image.bytes);
  const compressed = zipped.length + 16 < originalBytes;
  const payload = compressed ? zipped : image.bytes;
  const cfg = cipher.makeCipher(rng);
  // Todo numero del descifrador viaja como expresion aritmetica por build
  // (idea 13): la tabla K, el sbox inverso, el alfabeto y los estados del
  // LCG no quedan como literales reconocibles en el output.
  cfg.obf = (v) => cipher.numExpr(v, rng);
  const hash = cipher.rollingHash(payload);
  const b64 = cipher.b64encode(cipher.encrypt(payload, cfg), cfg.alpha);
  const N = { CHR: 'vlChars', AL: 'vlAlphabet', B64: 'vlBase64', INV: 'vlInverse', DEC: 'vlDecrypt', S: 'vlS' };
  // Tablas del decodificador (sbox inverso y alfabeto b64) tambien codificadas
  // por build con la misma suma modular: en el output no queda ninguna cadena
  // larga mas que el propio payload cifrado.
  cfg.alphaEnc = encStr(cfg.alpha);
  cfg.sboxEnc = Array.from(cfg.sbox, (b) => (b + STRK) % 256);
  const decoder = cipher
    .luaTables(cfg, N)
    .replace(/\{1,2,4,8,16,32,64,128\}\[/g, '({1,2,4,8,16,32,64,128})[');
  // El VM entero (vlCreate) viaja cifrado por piezas: el chunk es
  // autocontenido, recibe vlKey, vlS y vlChars como varargs y devuelve el
  // executor. En el output no queda ni un bloque legible del motor: solo el
  // payload cifrado, tablas numericas y el loader.
  // La master de la schedule viaja como formula en el prelude del chunk:
  // (vlKey*2654435761 + M0) % 2^32, con M0 constante por build. Igual que en
  // el packer, mezcla la clave STRK que llega por varargs.
  // Parentesis obligatorios: sin ellos un `(A+B)%2^32` tras un `*` en el
  // template hace que el modulo aplique al PRODUCTO (aritmetica Lua de
  // dobles pierde bits bajos y la clave derivada sale distinta).
  const ce = (v) => '(' + cipher.numExpr(v >>> 0, rng) + ')';
  // Master unrolled en el prelude del chunk: la MISMA mezcla vlMix de 5
  // rondas que corre el engine en JS. Nada de formula de una linea.
  const chunk =
    'local vlKey,vlS,vlChars=...\n' +
    'local vlM=(vlKey*' + ce(SC.c1) + '+' + ce(SC.c2) + '+0)%4294967296\n' +
    'vlM=(vlM*' + ce(SC.c3) + '+' + ce(SC.c4) + '+0)%4294967296\n' +
    'vlM=(vlM*' + ce(SC.c5) + '+' + ce(SC.c6) + '+' + ce(M0) + ')%4294967296\n' +
    'vlM=(vlM*' + ce(SC.c1) + '+' + ce(SC.c2) + '+0)%4294967296\n' +
    'vlM=(vlM*' + ce(SC.c3) + '+' + ce(SC.c4) + '+(vlKey+' + ce(M0) + ')%4294967296)%4294967296\n' +
    runtime(opcodes, natives, strs, rng, SC, aliases) +
    '\nreturn vlCreate';
  // Tablas POSICIONALES (vlT[1]=indice, vlT[2]=clave, vlT[3]=bytes): los
  // campos nombrados serian renombrados por el pase lexico y la lookup desde
  // las tablas inyectadas daria nil. Los indices numericos sobreviven intactos.
  // VLR5.1 extiende el cifrado de piezas: ya no es una clave estatica de un
  // byte (vulnerable a analisis de frecuencia / fuerza bruta de 256 valores),
  // sino el mismo LCG de 32 bits usado para los bloques de proto (vlT[2]=z,
  // vlT[3]=mul, vlT[4]=add): el keystream evoluciona byte a byte y solo el
  // low byte del estado se usa como clave, igual que en vlLoadBlock.
  // vlPK: derivacion unrolled de la clave de pieza j (misma mezcla vlMix
  // con vlKey como semilla y M1 por build); constantes como expresiones.
  const vlPKLua =
    'local function vlPK(vlJ)\n' +
    '  local vlV=(vlKey*' + ce(SC.c1) + '+' + ce(SC.c2) + '+' + ce(M1) + ')%4294967296\n' +
    '  vlV=(vlV*' + ce(SC.c3) + '+' + ce(SC.c4) + '+vlJ)%4294967296\n' +
    '  vlV=(vlV*' + ce(SC.c5) + '+' + ce(SC.c6) + '+7)%4294967296\n' +
    '  vlV=(vlV*' + ce(SC.c1) + '+' + ce(SC.c2) + '+(' + ce(M1) + '+vlJ)%4294967296)%4294967296\n' +
    '  vlV=(vlV*' + ce(SC.c3) + '+' + ce(SC.c4) + '+(vlKey+7)%4294967296)%4294967296\n' +
    '  local vlZ=vlV\n' +
    '  local vlW=(vlZ*' + ce(SC.c1) + '+' + ce(SC.c2) + '+vlJ)%4294967296\n' +
    '  vlW=(vlW*' + ce(SC.c3) + '+' + ce(SC.c4) + '+' + ce(M1) + ')%4294967296\n' +
    '  vlW=(vlW*' + ce(SC.c5) + '+' + ce(SC.c6) + '+5)%4294967296\n' +
    '  vlW=(vlW*' + ce(SC.c1) + '+' + ce(SC.c2) + '+(vlJ+' + ce(M1) + ')%4294967296)%4294967296\n' +
    '  vlW=(vlW*' + ce(SC.c3) + '+' + ce(SC.c4) + '+(vlZ+5)%4294967296)%4294967296\n' +
    '  local vlMu=1+2*(vlW%524286)\n' +
    '  local vlW2=(vlMu*' + ce(SC.c1) + '+' + ce(SC.c2) + '+9)%4294967296\n' +
    '  vlW2=(vlW2*' + ce(SC.c3) + '+' + ce(SC.c4) + '+vlKey)%4294967296\n' +
    '  vlW2=(vlW2*' + ce(SC.c5) + '+' + ce(SC.c6) + '+vlJ)%4294967296\n' +
    '  vlW2=(vlW2*' + ce(SC.c1) + '+' + ce(SC.c2) + '+(9+vlKey)%4294967296)%4294967296\n' +
    '  vlW2=(vlW2*' + ce(SC.c3) + '+' + ce(SC.c4) + '+(vlMu+vlJ)%4294967296)%4294967296\n' +
    '  return vlZ,vlMu,vlW2\n' +
    'end\n';
  const loaderSkeleton =
    'local vlRT={}\n' +
    'local vlSB={}\n' +
    vlPKLua +
    'for _,vlT in ipairs(vlRT) do\n' +
    '  local st,mu,ad=vlPK(vlT[1])\n' +
    '  local s={}\n' +
    '  for j=1,#vlT[2] do st=(mu*st+ad)%4294967296 s[j]=string.char((vlT[2][j]-st%256)%256) end\n' +
    '  vlSB[vlT[1]]=table.concat(s)\n' +
    'end\n' +
    'local vlVMf=loadstring(table.concat(vlSB))\n' +
    'if not vlVMf then error(vlS({' + strs.vm.join(',') + '}),0) end\n' +
    'local vlCreate=vlVMf(vlKey,vlS,vlChars)\n';
  const wrapA = `(function(...)
local vlKey=(${cipher.numExpr(STRK, rng)})
local function vlS(t)local s={}for i=1,#t do s[i]=string.char((t[i]-vlKey)%256)end return table.concat(s)end
${decoder}
${cipher.luaInvSbox(cfg, N.INV, N.S)}
${cipher.luaDecryptFn(N.DEC, cfg, N)}
local vlImage,vlHash=vlDecrypt(vlBase64(${cipher.luaStr(b64)}))
if vlHash~=(${cipher.numExpr(hash, rng)}) then error(vlS({${strs.integrity.join(',')}}),0) end
${compressed ? inflateLua.split('__VLDAM__').join('vlS({' + strs.lz.join(',') + '})') + '\nvlImage=vlInflate(vlImage,(' + cipher.numExpr(originalBytes, rng) + '),vlChars)' : ''}
do
  local vlOpA=(vlKey*${ce(cipher.u32(rng) % 4096 + 3)}+${ce(cipher.u32(rng))})%256
  if vlOpA>255 then error(vlS({${strs.err.join(',')}}),0) end
  local vlOpB=((vlKey+${ce(cipher.u32(rng))})%2)
  if vlOpB>1 then error(vlS({${strs.err.join(',')}}),0) end
  if vlOpA<0 or vlOpA>=256 then error(vlS({${strs.err.join(',')}}),0) end
end
local vlEnvironment
pcall(function() if type(getfenv)=="function" then vlEnvironment=getfenv(1) end end)
if type(vlEnvironment)~="table" then pcall(function() vlEnvironment=_ENV end) end
if type(vlEnvironment)~="table" then vlEnvironment=_G end
` + loaderSkeleton;
  const wrapB = `local vlExecute=vlCreate(vlImage,vlEnvironment)
vlImage=nil
return vlExecute(...)
end)(${opts.expression ? '' : '...'})`;
  // Rename lexico completo (tecnica Kingmor, nunca regex dentro de strings)
  // con UN mapa sobre wrapper y chunk: la llamada del wrapper y el return del
  // chunk quedan con el mismo identificador.
  const RESERVED = new Set([
    'and', 'break', 'do', 'else', 'elseif', 'end', 'false', 'for', 'function',
    'goto', 'if', 'in', 'local', 'nil', 'not', 'or', 'repeat', 'return', 'then',
    'true', 'until', 'while', 'continue', 'export', 'type',
    '_ENV', '_G', 'getfenv', 'getgenv', 'error', 'pcall', 'xpcall', 'type',
    'select', 'tonumber', 'tostring', 'string', 'table', 'math', 'unpack',
    'rawget', 'rawset', 'rawequal', 'assert', 'setmetatable', 'getmetatable',
    'next', 'ipairs', 'pairs', 'os', 'coroutine', 'loadstring',
    'print', 'warn', 'getgenv', 'game', 'task', 'script', 'shared', 'workspace',
    'n', 'byte', 'sub', 'char', 'concat', 'floor', 'pack', 'find', 'format',
    'gmatch', 'gsub', 'len', 'rep', 'insert', 'remove', 'sort', 'abs', 'max',
    'min', 'ceil', 'huge', 'random', 'clock', 'time',
  ]);
  const seen = new Set();
  const names = [];
  for (const [kind, text] of spans(wrapA + wrapB + chunk)) {
    if (kind !== 'name' || RESERVED.has(text) || seen.has(text)) continue;
    seen.add(text);
    names.push(text);
  }
  const localMap = makeLocalMap(opts.seedHex || 'infernus', names, RESERVED);
  const wrapAC = compact(renameOutsideStrings(wrapA, localMap));
  const wrapBC = compact(renameOutsideStrings(wrapB, localMap));
  const chunkC = compact(renameOutsideStrings(chunk, localMap));
  // Partir el chunk RENOMBRADO en piezas por frontera de token (los spans no
  // cortan dentro de literales) y cifrar cada pieza con su propia clave; el
  // orden viaja barajado y el loader lo rearma por indice. Las tablas son
  // numeros puros: se inyectan en el loader ya renombrado.
  const toks = spans(chunkC);
  if (process.env.VL_CHUNK_DBG) vlFs.writeFileSync('/tmp/vl_chunk.lua', chunkC);
  const np = Math.min(8, Math.max(2, Math.round(chunkC.length / 3000)));
  const target = Math.ceil(chunkC.length / np);
  const pieces = [];
  let cur = [];
  let curLen = 0;
  for (const t of toks) {
    cur.push(t[1]);
    curLen += t[1].length;
    if (curLen >= target) { pieces.push(cur.join('')); cur = []; curLen = 0; }
  }
  if (cur.length) pieces.push(cur.join(''));
  // El primer campo es el indice de CONTENIDO de la pieza (el loader rearma
  // por ahi); el barajado solo cambia el orden de aparicion en el fuente.
  // Cada pieza lleva su propio LCG de 32 bits (z, mul, add) en vez de una
  // clave estatica de un byte: el keystream nunca se repite dentro de una
  // pieza, asi que un ataque de frecuencia sobre los bytes cifrados no gana
  // nada (a diferencia del XOR/suma de clave fija de una version anterior).
  // Idea 4 en el loader: las claves de las piezas ya NO viajan en el wire
  // (antes eran literales z/mul/add en tablas: el descriptor que hyper leia
  // en plano). Se derivan de vlKey + constante por build via la MISMA
  // mezcla unrolled; el loader las recalcula por indice.
  // Claves derivadas del ID de contenido que viaja en vlT[1] (base 1): el
  // loader rearma por ese id, asi que la derivacion usa el MISMO indice que
  // vera vlPK en Lua (antes j base 0 con id j+1: cada pieza caia con la
  // clave de su vecina y loadstring recibia basura).
  const pieceKeys = pieces.map((_, j) => {
    const id = j + 1;
    const z = vlMixJ(STRK, M1, id, 7);
    const mul = 1 + 2 * (vlMixJ(z, id, M1, 5) % 524286);
    const add = vlMixJ(mul, 9, STRK, id);
    return { z, mul, add };
  });
  const tables = pieces.map((p, j) => {
    const k = pieceKeys[j];
    const bytes = Buffer.from(p, 'utf8');
    const t = new Array(bytes.length);
    let st = k.z >>> 0;
    for (let i = 0; i < bytes.length; i++) {
      st = (Math.imul(k.mul, st) + k.add) >>> 0;
      t[i] = (bytes[i] + (st % 256)) % 256;
    }
    // Tabla posicional: [1]=id de contenido, [2]=bytes cifrados. Ni z, ni
    // mul, ni add viajan: se derivan en el loader (idea 2+4).
    return '{' + (j + 1) + ',{' + t.join(',') + '}}';
  });
  const pieceTables = cipher.shuffled(tables, rng);
  const rtName = localMap.vlRT;
  const needle = rtName + '={}';
  if (!wrapAC.includes(needle)) { throw new Error('VantLite: loader table no encontrada'); }
  const wrapFinal = wrapAC.replace(needle, rtName + '={' + pieceTables.join(',') + '}');
  const lua = '-- this file is Protect by Infernus\n' + (opts.expression ? '' : 'return ') + wrapFinal + '\n' + wrapBC + '\n';
  const dbg = process.env.VL_DBG ? { masterM, SC, M0, STRK, M1, poolLen: image.constants, image: Buffer.from(image.bytes).toString('base64') } : undefined;
  return {
    dbg,
    lua,
    stats: {
      sourceBytes: Buffer.byteLength(source),
      outputBytes: Buffer.byteLength(lua),
      imageBytes: originalBytes,
      storedBytes: payload.length,
      compression: compressed ? 'lzss' : 'none',
      pooledConstants: image.constants,
      instructions: program.stats.n,
      protos: program.stats.protos,
      nativeFactories: natives.length,
      wire: 'VLR6',
      lanes: true,
      blocks: true,
      cff: chunkC.includes('%16384'),
      runtimePieces: pieces.length,
    },
  };
}

export default { build };
