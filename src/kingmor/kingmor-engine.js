'use strict';

// Obf Kingmor: a maintained in-repository compiler + native/register hybrid.
// No external obfuscator runtime, source decrypt-and-load fallback, stack VM,
// cosmetic opcode renumbering of a third-party VM, or padding/junk layers.
const crypto = require('node:crypto');
const compiler = require('./kingmor-compiler');
const register = require('./kingmor-register');
const pack = require('./kingmor-pack');
const lua = require('./kingmor-lua');
const runtime = require('./kingmor-runtime');
const lowerNative = require('./kingmor-native');
const createLayout = require('./kingmor-layout');

// The byte budget is the primary admission limit. The old 1,024-shape ceiling
// silently sent late frame/input callbacks in heterogeneous libraries to the
// interpreter even with space left. Factories remain lazy; do not raise the
// byte/worker/input limits or add callback wrappers to avoid that count cliff.
const NATIVE_TEMPLATE_LIMIT = 4096;
const NATIVE_TEMPLATE_BYTE_LIMIT = 2 * 1024 * 1024;
// Bound each factory as well as the total template image. Oversized native
// functions keep the exact register VM; never depend on an executor rejecting
// their compilation to choose the fallback.
const NATIVE_TEMPLATE_SINGLE_LIMIT = 96000;

function hasSetfenvInTree(p) {
  if (p.consts && p.consts.some(v => (Buffer.isBuffer(v) ? v.toString('utf8') : v) === 'setfenv')) return true;
  return Boolean(p.protos && p.protos.some(hasSetfenvInTree));
}

function nativePrograms(programs, enabled, layout) {
  const dynamicEnv = programs.some((p) => hasSetfenvInTree(p.proto));
  const shapes = new Map(),
    templates = [];
  let bytes = 0,
    nativePrototypes = 0,
    nativeBlockDispatchPrototypes = 0,
    nativeBudgetFallbackPrototypes = 0,
    nativeIneligiblePrototypes = 0,
    interpretedPrototypes = 0;
  function plan(p, root = false) {
    // A one-shot literal return gains nothing from compiling an extra native
    // factory. Use the smaller VM-only bootstrap; hot/nested functions still
    // receive exactly the same native planning and fast invocation path.
    const tinyRoot =
      root &&
      p.code.length <= 4 &&
      !p.protos.length &&
      p.code.every((ins) =>
        [
          compiler.SOP.LOADK,
          compiler.SOP.LOADNIL,
          compiler.SOP.LOADBOOL,
          compiler.SOP.RETURN,
          compiler.SOP.UNM,
        ].includes(ins[0]),
      );
    const protos = p.protos.map((child) => plan(child));
    // Keep the old smaller plan for large one-shot library initializers. Their
    // nested callbacks get the expanded limits, but an acyclic top-level chunk
    // should not pay a huge extra native template merely to construct them once.
    // A top-level loop may itself be hot, so never classify it as a cold root.
    const O = compiler.SOP;
    const coldRoot = root && p.protos.length > 0 && !p.code.some(([op,a,b,c],i) =>
      [O.FORPREP,O.FORLOOP,O.TFORCALL,O.TFORCALLC].includes(op) ||
      [O.JMP,O.JMPF,O.JMPF_KEEP,O.JMPT_KEEP].includes(op) && a <= i + 1);
    // Let the verified native lowerer budget actual locals + operand stack +
    // contiguous call scratch. The old arbitrary 150-register prefilter sent
    // safe 151–180-local frame callbacks into instruction-by-instruction VM
    // dispatch. This changes native admission, not any input/resource ceiling.
    const withinFrameLimits = p.code.length <= (coldRoot ? 3000 : 12000) &&
      p.maxRegs <= 200 && p.upvals.length <= 140;
    const generic = enabled && !tinyRoot && withinFrameLimits ? lowerNative(p, O, {specialize:false,coldRoot,dynamicEnv}) : null;
    let group;
    if (generic) {
      // Source strings stay in the encrypted constant pool, not in code passed to
      // an executor's compiler. Numeric specialization keeps hot arithmetic fast.
      group = shapes.get(generic);
      // After a shared shape needs pooled numeric constants, another specialized
      // lowering cannot make it specialized again. Avoid repeating that full CFG
      // pass for thousands of label/index variants in generated UI libraries.
      if (!group || group.specialize) {
        const specialized = lowerNative(p, compiler.SOP, { strings: false, dynamicEnv });
        if (!group) {
          group = { source: specialized, first: specialized, proto: p, specialize: true, count: 0, index: 0 };
          shapes.set(generic, group);
        } else if (group.first !== specialized) { group.source = generic; group.specialize = false; }
      }
      group.count++;
    }
    return { ...p, protos, group };
  }
  const planned = programs.map((p) => ({ ...p, proto: plan(p.proto, true) }));
  for (const group of [...shapes.values()].sort((a, b) => b.count - a.count)) {
    const varied = lowerNative(group.proto, compiler.SOP, {strings: false,
      specialize: group.specialize, random: layout.int, dynamicEnv});
    // finish() counts fallback per prototype (including shared shapes), once.
    if (varied.length > NATIVE_TEMPLATE_SINGLE_LIMIT) continue;
    const source = layout.factory(varied);
    if (templates.length < NATIVE_TEMPLATE_LIMIT && bytes + source.length <= NATIVE_TEMPLATE_BYTE_LIMIT) {
      group.index = templates.push(source);
      bytes += source.length;
    }
  }
  function finish(p) {
    const { group, ...proto } = p,
      index = group?.index || 0;
    if (index) {
      nativePrototypes++;
      if (/\blocal pc=/.test(group.source)) nativeBlockDispatchPrototypes++;
    } else {
      interpretedPrototypes++;
      if (group) nativeBudgetFallbackPrototypes++;
      else nativeIneligiblePrototypes++;
    }
    return { ...proto, nativeIndex: index, protos: p.protos.map(finish) };
  }
  return {
    programs: planned.map((p) => ({ ...p, proto: finish(p.proto) })),
    templates,
    stats: {
      nativePrototypes,
      nativeStructuredPrototypes: nativePrototypes - nativeBlockDispatchPrototypes,
      nativeBlockDispatchPrototypes,
      interpretedPrototypes,
      nativeBudgetFallbackPrototypes,
      nativeIneligiblePrototypes,
      nativeCandidateTemplates: shapes.size,
      nativeTemplates: templates.length,
      nativeTemplateBytes: bytes,
      nativeTemplateLimit: NATIVE_TEMPLATE_LIMIT,
      nativeTemplateByteLimit: NATIVE_TEMPLATE_BYTE_LIMIT,
      nativeTemplateSingleLimit: NATIVE_TEMPLATE_SINGLE_LIMIT,
    },
  };
}

module.exports = function createKingmor({
  cipher: Cipher,
  guardSource,
  gateSource,
}) {
  function buildChunk(options = {}) {
    const programs = options.programs?.length
      ? options.programs
      : [compiler.compileProgram(options.source)];
    const rng = Cipher.makeRng(options.seedHex ? Buffer.from(options.seedHex, 'hex') : null);
    const layout = createLayout(Cipher, rng);
    const native = nativePrograms(programs, options.native !== false, layout),
      used = new Set();
    let instructionsBefore = 0,
      instructionsAfter = 0,
      registers = 0,
      elidedMoves = 0;
    function inspect(p) {
      const s = p.registerStats;
      instructionsBefore += s.input;
      instructionsAfter += s.output;
      registers = Math.max(registers, p.registers);
      elidedMoves += s.removedMoves;
      p.code.forEach((ins) => used.add(ins[0]));
      p.protos.forEach(inspect);
    }
    for (const p of native.programs) {
      p.proto = register.lower(p.proto);
      inspect(p.proto);
    }
    const values = Cipher.shuffled(
        Array.from({ length: 127 }, (_, i) => i + 1),
        rng,
      ),
      opcodes = Object.fromEntries([...used].map((op, i) => [op, values[i]]));
    const image = pack.encode(native.programs, native.templates, opcodes, layout),
      originalBytes = image.bytes.length;
    const zipped = pack.compress(image.bytes),
      compressed = zipped.length + 16 < originalBytes,
      payload = compressed ? zipped : image.bytes;
    const cfg = Cipher.makeCipher(rng),
      hash = Cipher.rollingHash(payload),
      b64 = Cipher.b64encode(Cipher.encrypt(payload, cfg), cfg.alpha);
    const N = {
      CHR: 'kmChars',
      AL: 'kmAlphabet',
      B64: 'kmBase64',
      INV: 'kmInverse',
      DEC: 'kmDecrypt',
    };
    const decoder = Cipher.luaTables(cfg, N).replace(
      /\{1,2,4,8,16,32,64,128\}\[/g,
      '({1,2,4,8,16,32,64,128})[',
    );
    // Preserve errors (including table/nil objects), yields and all returns.
    // The official loader handles its own diagnostics; warn-and-return here
    // would turn an execution failure into success and discard its error object.
    const source = `(function(...)
${decoder}
${Cipher.luaInvSbox(cfg, N.INV)}
${Cipher.luaDecryptFn(N.DEC, cfg, N)}
local kmImage,kmHash=kmDecrypt(kmBase64(${Cipher.luaStr(b64)}))
if kmHash~=${hash} then error("[Kingmor] Image integrity check failed",0) end
${compressed ? pack.inflateLua + '\nkmImage=kmInflate(kmImage,' + originalBytes + ',kmChars)' : ''}
local kmEnvironment
pcall(function() if type(getfenv)=="function" then kmEnvironment=getfenv(1) end end)
if type(kmEnvironment)~="table" then pcall(function() kmEnvironment=_ENV end) end
if type(kmEnvironment)~="table" then kmEnvironment=_G end
${lua.renameOutsideStrings(runtime(opcodes, { native: native.templates.length > 0, layout }), layout.fields)}
local kmExecute=kmCreate(kmImage,kmEnvironment)
kmImage=nil
return kmExecute(...)
end)(${options.expression ? '' : '...'})`;
    const expression = lua.compact(lua.privateNames(source));
    return {
      lua: (options.expression ? '' : 'return ') + expression + '\n',
      cfg,
      stats: {
        ...programs.at(-1).stats,
        programs: programs.length,
        ...native.stats,
        instructionsBefore,
        instructionsAfter,
        elidedMoves,
        maxRegisters: registers,
        runtimeSlotWidth:
          1 + Math.max(...[...used].map((op) => register.ARITY[op])),
        wire: 'KMR2',
        hardening: 'prototype-lanes / operand-order / native-layout',
        compression: compressed ? 'lzss' : 'none',
        imageBytes: originalBytes,
        storedBytes: payload.length,
        pooledConstants: image.constants,
        b64: b64.length,
        shards: 1,
        hash,
      },
    };
  }
  function protect(source, options = {}) {
    if (typeof source !== 'string' || !source.trim())
      throw new Error('Lua source is required');
    const programs = [],
      sid = String(options.sid || '');
    // Platform additions are reusable across script IDs, but are never an
    // offline/standalone build: require the current loader's checked session.
    if (sid || options.requireSession === true)
      programs.push({
        ...compiler.compileProgram(gateSource(sid, true, !sid && options.requireSession === true)),
        requireSuccess: true,
      });
    let program;
    try {
      program = compiler.compileProgram(source);
    } catch (error) {
      const match = /\bline (\d+)\b/.exec(error.message);
      if (Number.isInteger(error.line)) error.sourceLine = error.line;
      else if (match) error.sourceLine = Number(match[1]);
      error.code = 'KM_KINGMOR_COMPILE';
      throw error;
    }
    programs.push(program);
    const built = buildChunk({
      programs,
      native: options.native,
      seedHex: options.seedHex,
    });
    const output = '-- Obf Kingmor\n' + built.lua;
    return {
      lua: output,
      meta: {
        engine: 'kingmor',
        version: 'Obf Kingmor',
        macro: 'kingmor',
        build: lua.buildId(),
        stats: {
          ...built.stats,
          sourceBytes: Buffer.byteLength(source),
          outputBytes: Buffer.byteLength(output),
        },
        note: 'Kingmor native/register hybrid; standalone offline, Dashboard Protect session-bound',
      },
    };
  }
  const guardCache = new Map();
  function guardProgram(options = {}) {
    const q = (v) => Cipher.luaStr(v == null ? '' : String(v)),
      config =
        '{sid=' +
        q(options.sid) +
        ',base=' +
        q(options.base) +
        ',hwid=' +
        q(options.hwid) +
        ',arm=' +
        (Number(options.arm) || 180) +
        ',seed=' +
        q(options.seed || crypto.randomBytes(8).toString('hex')) +
        '}';
    let program = guardCache.get(config);
    if (!program) {
      program = compiler.compileProgram(
        'return ' + guardSource + '(' + config + ')',
      );
      if (guardCache.size >= 16)
        guardCache.delete(guardCache.keys().next().value);
      guardCache.set(config, program);
    }
    return program;
  }
  // Guard code is public policy, not a per-player grant. Compile its factory
  // once, then create a fresh environment/seed per bootstrap. Never cache the
  // live guard state, a user's key, or an authorization result.
  let guardFactory;
  function buildGuardChunk(options = {}) {
    if (!guardFactory) guardFactory=buildChunk({source:'return '+guardSource,expression:true}).lua.trim();
    const config='{sid='+Cipher.luaStr(String(options.sid||''))+',base='+Cipher.luaStr(String(options.base||''))+
      ',hwid='+Cipher.luaStr(String(options.hwid||''))+',arm='+(Number(options.arm)||180)+
      ',seed='+Cipher.luaStr(String(options.seed||crypto.randomBytes(8).toString('hex')))+'}';
    return '('+guardFactory+')('+config+')';
  }
  return {
    ...compiler,
    parse: require('./kingmor-parser').parse,
    buildProgram: compiler.compileProgram,
    buildChunk,
    protect,
    guardProgram,
    buildGuardChunk,
    ...lua,
  };
};
