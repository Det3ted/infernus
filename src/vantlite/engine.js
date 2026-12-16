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
  // Suma modular en vez de XOR: sin operadores bit a bit, corre igual en
  // cualquier Lua 5.1/Luau.
  const encStr = (s) => Array.from(Buffer.from(s, 'utf8'), (b) => (b + STRK) % 256);
  const strs = {
    dam: encStr('[Hyperium] imagen daniada'),
    err: encStr('[Hyperium] error de ejecucion'),
    blok: encStr('[Infernus] bloque alterado'),
    hook: encStr('__INFERNUS_DUMP_REPORT__'),
    magic: encStr('VLR4'),
    integrity: encStr('[Hyperium] Image integrity check failed'),
    lz: encStr('[VantLite] Damaged image'),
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
  const wrapped = `(function(...)
local vlKey=${STRK}
local function vlS(t)local s={}for i=1,#t do s[i]=string.char((t[i]-vlKey)%256)end return table.concat(s)end
${decoder}
${cipher.luaInvSbox(cfg, N.INV, N.S)}
${cipher.luaDecryptFn(N.DEC, cfg, N)}
local vlImage,vlHash=vlDecrypt(vlBase64(${cipher.luaStr(b64)}))
if vlHash~=${hash} then error(vlS({${strs.integrity.join(',')}}),0) end
${compressed ? inflateLua.split('__VLDAM__').join('vlS({' + strs.lz.join(',') + '})') + '\nvlImage=vlInflate(vlImage,' + originalBytes + ',vlChars)' : ''}
local vlEnvironment
pcall(function() if type(getfenv)=="function" then vlEnvironment=getfenv(1) end end)
if type(vlEnvironment)~="table" then pcall(function() vlEnvironment=_ENV end) end
if type(vlEnvironment)~="table" then vlEnvironment=_G end
${renameOutsideStrings(runtime(opcodes, natives, strs, rng), {})}
local vlExecute=vlCreate(vlImage,vlEnvironment)
vlImage=nil
return vlExecute(...)
end)(${opts.expression ? '' : '...'})`;
  // Rename lexico completo (tecnica Kingmor, nunca regex dentro de strings):
  // cada identificador generado recibe un nombre corto por build; quedan solo
  // los nombres de la biblioteca estandar y palabras clave. Nada del motor
  // queda legible en el output.
  const RESERVED = new Set([
    'and', 'break', 'do', 'else', 'elseif', 'end', 'false', 'for', 'function',
    'goto', 'if', 'in', 'local', 'nil', 'not', 'or', 'repeat', 'return', 'then',
    'true', 'until', 'while', 'continue', 'export', 'type',
    '_ENV', '_G', 'getfenv', 'getgenv', 'error', 'pcall', 'xpcall', 'type',
    'select', 'tonumber', 'tostring', 'string', 'table', 'math', 'unpack',
    'rawget', 'rawset', 'rawequal', 'assert', 'setmetatable', 'getmetatable',
    'next', 'ipairs', 'pairs', 'os', 'coroutine',
    'n', 'byte', 'sub', 'char', 'concat', 'floor', 'pack', 'find', 'format',
    'gmatch', 'gsub', 'len', 'rep', 'insert', 'remove', 'sort', 'abs', 'max',
    'min', 'ceil', 'huge', 'random', 'clock', 'time',
  ]);
  const seen = new Set();
  const names = [];
  for (const [kind, text] of spans(wrapped)) {
    if (kind !== 'name' || RESERVED.has(text) || seen.has(text)) continue;
    seen.add(text);
    names.push(text);
  }
  const renamed = renameOutsideStrings(
    wrapped,
    makeLocalMap(opts.seedHex || 'infernus', names, RESERVED),
  );
  const lua = '-- this file is Protect by Infernus\n' + (opts.expression ? '' : 'return ') + compact(renamed) + '\n';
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
      wire: 'VLR4',
      lanes: true,
    },
  };
}

export default { build };
