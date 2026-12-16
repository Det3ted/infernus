// VantLite build orchestrator: parse+compile to IR, lower to the register
// machine, assign a per-build opcode map, pack+compress+encrypt, and wrap the
// image with the decoder tables and the runtime. Every build is a fully
// self-contained file; the interpreter path is always used (no native layer).
import { compileProgram, CompileError } from './compiler.js';
import { lower, ARITY } from './register.js';
import { encode, compress, inflateLua } from './pack.js';
import { compact, privateNames, renameOutsideStrings } from './lua.js';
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
  const image = encode(
    [{ requireSuccess: false, proto: reg }],
    [],
    opcodes,
    null,
    // Lane keys por proto, consumidas en el mismo orden en que el encoder
    // recorre los protos; quedan dentro de la imagen cifrada.
    () => ({ seed: cipher.u32(rng) % 127, step: 1 + (cipher.u32(rng) % 126) }),
  );
  const originalBytes = image.bytes.length;
  const zipped = compress(image.bytes);
  const compressed = zipped.length + 16 < originalBytes;
  const payload = compressed ? zipped : image.bytes;
  const cfg = cipher.makeCipher(rng);
  const hash = cipher.rollingHash(payload);
  const b64 = cipher.b64encode(cipher.encrypt(payload, cfg), cfg.alpha);
  const N = { CHR: 'vlChars', AL: 'vlAlphabet', B64: 'vlBase64', INV: 'vlInverse', DEC: 'vlDecrypt' };
  const decoder = cipher
    .luaTables(cfg, N)
    .replace(/\{1,2,4,8,16,32,64,128\}\[/g, '({1,2,4,8,16,32,64,128})[');
  const wrapped = `(function(...)
${decoder}
${cipher.luaInvSbox(cfg, N.INV)}
${cipher.luaDecryptFn(N.DEC, cfg, N)}
local vlImage,vlHash=vlDecrypt(vlBase64(${cipher.luaStr(b64)}))
if vlHash~=${hash} then error("[Hyperium] Image integrity check failed",0) end
${compressed ? inflateLua + '\nvlImage=vlInflate(vlImage,' + originalBytes + ',vlChars)' : ''}
local vlEnvironment
pcall(function() if type(getfenv)=="function" then vlEnvironment=getfenv(1) end end)
if type(vlEnvironment)~="table" then pcall(function() vlEnvironment=_ENV end) end
if type(vlEnvironment)~="table" then vlEnvironment=_G end
${renameOutsideStrings(runtime(opcodes, natives), {})}
local vlExecute=vlCreate(vlImage,vlEnvironment)
vlImage=nil
return vlExecute(...)
end)(${opts.expression ? '' : '...'})`;
  const lua = (opts.expression ? '' : 'return ') + compact(privateNames(wrapped)) + '\n';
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
