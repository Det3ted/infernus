// VantLite build orchestrator: parse+compile to IR, lower to the register
// machine, assign a per-build opcode map, pack+compress+encrypt, and wrap the
// image with the decoder tables and the runtime. Every build is a fully
// self-contained file; the interpreter path is always used (no native layer).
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
  const values = cipher.shuffled(Array.from({ length: 127 }, (_, i) => i + 1), rng);
  const opcodes = Object.fromEntries(Object.keys(ARITY).map((op, i) => [op, values[i]]));
  // Strings del runtime codificadas por build (XOR con clave derivada del mapa
  // de opcodes): el output no contiene ningun string legible del motor.
  let strAcc = 0;
  for (const k in opcodes) strAcc = (strAcc + opcodes[k] * 31) % 65536;
  const STRK = strAcc % 255;
  const M0 = cipher.u32(rng);
  const masterM = (STRK * 2654435761 + M0) % 4294967296;

  // Suma modular en vez de XOR: sin operadores bit a bit, corre igual en
  // cualquier Lua 5.1/Luau.
  const encStr = (s) => Array.from(Buffer.from(s, 'utf8'), (b) => (b + STRK) % 256);
  const strs = {
    dam: encStr('[Hyperium] imagen daniada'),
    err: encStr('[Hyperium] error de ejecucion'),
    blok: encStr('[Infernus] bloque alterado'),
    hook: encStr('__INFERNUS_DUMP_REPORT__'),
    magic: encStr('VLR5'),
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
    // Master de la schedule (VLR5.1): vlM = mezcla de la STRK con una
    // constante por build; las claves de bloque se DERIVAN de vlM + hash del
    // padre + id, nada viaja guardado en la imagen.
    masterM,
  );
  const originalBytes = image.bytes.length;
  const zipped = compress(image.bytes);
  const compressed = zipped.length + 16 < originalBytes;
  const payload = compressed ? zipped : image.bytes;
  const cfg = cipher.makeCipher(rng);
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
  const chunk = 'local vlKey,vlS,vlChars=...\nlocal vlM=(vlKey*2654435761+(' + cipher.numExpr(M0, rng) + '))%4294967296\n' + runtime(opcodes, natives, strs, rng) + '\nreturn vlCreate';
  // Tablas POSICIONALES (vlT[1]=indice, vlT[2]=clave, vlT[3]=bytes): los
  // campos nombrados serian renombrados por el pase lexico y la lookup desde
  // las tablas inyectadas daria nil. Los indices numericos sobreviven intactos.
  // VLR5.1 extiende el cifrado de piezas: ya no es una clave estatica de un
  // byte (vulnerable a analisis de frecuencia / fuerza bruta de 256 valores),
  // sino el mismo LCG de 32 bits usado para los bloques de proto (vlT[2]=z,
  // vlT[3]=mul, vlT[4]=add): el keystream evoluciona byte a byte y solo el
  // low byte del estado se usa como clave, igual que en vlLoadBlock.
  const loaderSkeleton =
    'local vlRT={}\n' +
    'local vlSB={}\n' +
    'for _,vlT in ipairs(vlRT) do\n' +
    '  local s={} local st,mu,ad=vlT[2],vlT[3],vlT[4]\n' +
    '  for j=1,#vlT[5] do st=(mu*st+ad)%4294967296 s[j]=string.char((vlT[5][j]-st%256)%256) end\n' +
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
  const pieceKeys = pieces.map(() => ({
    z: cipher.u32(rng),
    mul: 1 + 2 * (cipher.u32(rng) % 524286),
    add: cipher.u32(rng),
  }));
  const tables = pieces.map((p, j) => {
    const k = pieceKeys[j];
    const bytes = Buffer.from(p, 'utf8');
    const t = new Array(bytes.length);
    let st = k.z >>> 0;
    for (let i = 0; i < bytes.length; i++) {
      st = (Math.imul(k.mul, st) + k.add) >>> 0;
      t[i] = (bytes[i] + (st % 256)) % 256;
    }
    return '{' + (j + 1) + ',' + k.z + ',' + k.mul + ',' + k.add + ',{' + t.join(',') + '}}';
  });
  const pieceTables = cipher.shuffled(tables, rng);
  const rtName = localMap.vlRT;
  const needle = rtName + '={}';
  if (!wrapAC.includes(needle)) { throw new Error('VantLite: loader table no encontrada'); }
  const wrapFinal = wrapAC.replace(needle, rtName + '={' + pieceTables.join(',') + '}');
  const lua = '-- this file is Protect by Infernus\n' + (opts.expression ? '' : 'return ') + wrapFinal + '\n' + wrapBC + '\n';
  return {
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
      wire: 'VLR5',
      lanes: true,
      blocks: true,
      cff: chunkC.includes('%16384'),
      runtimePieces: pieces.length,
    },
  };
}

export default { build };
