'use strict';

// Native factories (Kingmor-native port). A proto with no control flow, no
// calls and no captured state is a straight-line expression tree, so it can
// ship as a plain Lua function instead of running the VM. Factories are
// optional: each one is keyed by nativeIndex in the image, the VM stays as
// the mandatory fallback, and only shapes this generator represents exactly
// are ever marked. Off unless the build asks for it: native source is
// readable Lua, which is the wrong trade for a protector by default.
const PURE = new Set([
  'K', 'NIL', 'BOOL', 'MOVE',
  'ADD', 'SUB', 'MUL', 'DIV', 'MOD', 'POW', 'IDIV', 'CONCAT',
  'EQ', 'LT', 'LE', 'GT', 'GE', 'NEG', 'NOT', 'LEN',
  'RETURN0', 'RETURN1', 'RETURN2',
]);
const BIN_LUA = {
  ADD: '+', SUB: '-', MUL: '*', DIV: '/', MOD: '%', POW: '^', IDIV: '//',
  CONCAT: '..', EQ: '==', LT: '<', LE: '<=', GT: '>', GE: '>=',
};
const ARGS = ['vlA', 'vlB', 'vlC', 'vlD'];

function luaLiteral(v) {
  if (v === null || v === undefined) return 'nil';
  if (v === true) return 'true';
  if (v === false) return 'false';
  if (typeof v === 'number') {
    if (v === Infinity) return '1e999';
    if (v === -Infinity) return '-1e999';
    return String(v);
  }
  const bytes = Buffer.isBuffer(v) ? v : Buffer.from(String(v), 'utf8');
  let out = '';
  for (const ch of bytes) {
    if (ch === 0x5c) out += '\\\\';
    else if (ch === 0x22) out += '\\"';
    else if (ch === 10) out += '\\n';
    else if (ch === 13) out += '\\r';
    else if (ch === 9) out += '\\t';
    else if (ch < 32 || ch > 126) out += '\\' + String(ch).padStart(3, '0');
    else out += String.fromCharCode(ch);
  }
  return '"' + out + '"';
}

function factory(p) {
  if (p.isVararg || p.params > 4 || p.upvals.length || p.protos.length) return null;
  if (!p.code.length || p.code.length > 16) return null;
  const last = p.code[p.code.length - 1];
  if (last[0] !== 'RETURN0' && last[0] !== 'RETURN1' && last[0] !== 'RETURN2')
    return null;
  const regs = {};
  for (let i = 1; i <= p.params; i++) regs[i] = ARGS[i - 1];
  for (const [op, a, b, c] of p.code) {
    if (!PURE.has(op)) return null;
    if (op === 'K') regs[a] = luaLiteral(p.consts[b - 1]);
    else if (op === 'NIL') regs[a] = 'nil';
    else if (op === 'BOOL') regs[a] = b === 1 ? 'true' : 'false';
    else if (op === 'MOVE') {
      if (regs[b] === undefined) return null;
      regs[a] = regs[b];
    } else if (BIN_LUA[op]) {
      if (regs[b] === undefined || regs[c] === undefined) return null;
      regs[a] = '(' + regs[b] + BIN_LUA[op] + regs[c] + ')';
    } else if (op === 'NEG' || op === 'NOT' || op === 'LEN') {
      if (regs[b] === undefined) return null;
      regs[a] = (op === 'NEG' ? '-' : op === 'NOT' ? 'not ' : '#') + '(' + regs[b] + ')';
    } else if (op === 'RETURN0') return { args: p.params, body: 'return' };
    else if (op === 'RETURN1') {
      if (regs[a] === undefined) return null;
      return { args: p.params, body: 'return ' + regs[a] };
    } else if (op === 'RETURN2') {
      if (regs[a] === undefined || regs[a + 1] === undefined) return null;
      return { args: p.params, body: 'return ' + regs[a] + ',' + regs[a + 1] };
    }
  }
  return null;
}

export function collectNatives(root) {
  const sources = [];
  function walk(p) {
    const f = factory(p);
    if (f) {
      const args = ARGS.slice(0, f.args).join(',');
      sources.push('function(' + args + ') ' + f.body + ' end');
      p.nativeIndex = sources.length;
    }
    p.protos.forEach(walk);
  }
  walk(root);
  return sources;
}
