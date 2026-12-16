'use strict';

// VantLite's compile-time IR. This expression IR is NEVER shipped/executed as
// a stack VM: vantlite-register lowers it to explicit register instructions;
// vantlite-native lowers safe hot prototypes directly to scalar native closures.
import { parse, ParseError } from "./parser.js";
const jumpField = (op) =>
  [SOP.JMP, SOP.JMPF, SOP.JMPF_KEEP, SOP.JMPT_KEEP].includes(op)
    ? 1
    : [SOP.FORPREP, SOP.FORLOOP].includes(op)
      ? 2
      : [SOP.TFORCALL, SOP.TFORCALLC].includes(op)
        ? 3
        : 0;
const SOP = {
  LOADK: 1,
  LOADNIL: 2,
  LOADBOOL: 3,
  GETGLOBAL: 4,
  SETGLOBAL: 5,
  GETLOCAL: 6,
  SETLOCAL: 7,
  GETUPVAL: 8,
  SETUPVAL: 9,
  NEWTABLE: 10,
  GETTABLE: 11,
  SETTABLE: 12,
  SETLIST: 13,
  SELF: 14,
  ADD: 15,
  SUB: 16,
  MUL: 17,
  DIV: 18,
  MOD: 19,
  POW: 20,
  IDIV: 21,
  CONCAT: 22,
  EQ: 23,
  LT: 24,
  LE: 25,
  UNM: 26,
  NOT: 27,
  LEN: 28,
  JMP: 29,
  JMPF: 30,
  JMPF_KEEP: 31,
  JMPT_KEEP: 32,
  CALL: 33,
  CALLM: 34,
  RETURN: 35,
  RETURNM: 36,
  CLOSURE: 37,
  POP: 38,
  DUP: 39,
  VARARG: 40,
  FORPREP: 41,
  FORLOOP: 42,
  TFORCALL: 43,
  NEWLOCAL: 44,
  GT: 45,
  GE: 46,
  TFORPREP: 47,
  GETCELL: 48,
  SETCELL: 49,
  NEWCELL: 50,
  BOXARG: 51,
  TFORCALLC: 52,
  TAILCALL: 53,
};
const OP_COUNT = Object.keys(SOP).length;
const LOCAL_SLOT_OPS = new Set([
  SOP.GETLOCAL,
  SOP.SETLOCAL,
  SOP.NEWLOCAL,
  SOP.FORPREP,
  SOP.FORLOOP,
]);

class CompileError extends Error {}

const isMulti = (e) =>
  e && (e.type === 'Call' || e.type === 'Method' || e.type === 'Vararg');

function numStr(v) {
  if (v === Infinity) return '1e999';
  if (v === -Infinity) return '-1e999';
  if (!Number.isFinite(v)) throw new CompileError('invalid numeric constant');
  if (Object.is(v, -0)) return '0';
  return String(v);
}

// ---- prototype -----------------------------------------------------------
class SProto {
  constructor(parent) {
    this.parent = parent || null;
    this.params = 0;
    this.isVararg = false;
    this.maxRegs = 0;
    this.locals = []; // live lexical bindings; slots can be reused
    this.bindings = []; // binding identities survive scope exit until analysis
    this.scope = 0;
    this.upvals = []; // { isLocal, index, name }
    this.upNames = new Map();
    this.consts = [];
    this.constMap = new Map();
    this.code = []; // [op, a, b, c]
    this.protos = [];
    this.breaks = []; // stack of jump arrays
    this.conts = []; // stack of continue jump arrays
  }
  addConst(v) {
    let key;
    if (v === null || v === undefined) key = 'n';
    else if (typeof v === 'boolean') key = 'b:' + v;
    else if (typeof v === 'number') key = 'd:' + v;
    else if (typeof v === 'bigint') key = 'i:' + v;
    else if (Buffer.isBuffer(v)) key = 's:' + v.toString('hex');
    else key = 's:' + Buffer.from(String(v), 'utf8').toString('hex');
    if (this.constMap.has(key)) return this.constMap.get(key);
    const idx = this.consts.length;
    this.consts.push(v);
    this.constMap.set(key, idx);
    return idx;
  }
  emit(op, a = 0, b = 0, c = 0) {
    if (op == null) throw new CompileError('unknown opcode emitted');
    const ins = [op, a, b, c];
    if (LOCAL_SLOT_OPS.has(op)) {
      ins.binding = this.locals[a - 1];
      if (op === SOP.SETLOCAL) ins.binding.writes++;
    } else if (op === SOP.SETUPVAL) {
      this.upvals[a].binding.upWrites++;
    } else if (op === SOP.CLOSURE) {
      for (const up of this.protos[a].upvals) {
        if (up.isLocal) up.binding.captures.push(this.code.length + 1);
      }
    } else if (op === SOP.TFORCALL) {
      ins.bindings = Array.from(
        { length: b },
        (_, i) => this.locals[a + 2 + i],
      );
    }
    this.code.push(ins);
    return this.code.length; // 1-based pc
  }
  pc() {
    return this.code.length + 1;
  }
  patch(pc, target) {
    const ins = this.code[pc - 1];
    if (!ins) throw new CompileError('bad jump patch');
    if (ins[0] === SOP.FORPREP || ins[0] === SOP.FORLOOP) ins[2] = target;
    else if (ins[0] === SOP.TFORCALL) ins[3] = target;
    else ins[1] = target;
  }
  pushScope() {
    this.scope += 1;
  }
  popScope() {
    const d = this.scope;
    this.scope -= 1;
    while (
      this.locals.length &&
      this.locals[this.locals.length - 1].scope === d
    )
      this.locals.pop();
  }
  allocLocal(name, initialize = true) {
    const slot = this.locals.length + 1;
    const binding = {name, slot, scope: this.scope, parameter: !initialize,
      writes: 0, upWrites: 0, captures: [], initialPC: 0};
    this.locals.push(binding);
    this.bindings.push(binding);
    if (slot > this.maxRegs) this.maxRegs = slot;
    // Re-entering a declaration creates a new lexical variable. Do not
    // mutate the cell still owned by callbacks from an earlier scope or
    // iteration, even when this declaration reuses the same register.
    if (initialize) this.emit(SOP.NEWLOCAL, slot);
    return slot;
  }
  initLocal(slot) {
    this.locals[slot - 1].initialPC = this.emit(SOP.SETLOCAL, slot);
  }
  resolveLocal(name) {
    for (let i = this.locals.length - 1; i >= 0; i--) {
      if (this.locals[i].name === name) return this.locals[i].slot;
    }
    return null;
  }
  resolveUpval(name) {
    if (this.upNames.has(name)) return this.upNames.get(name);
    if (!this.parent) return null;
    const slot = this.parent.resolveLocal(name);
    if (slot != null) {
      const binding = this.parent.locals[slot - 1];
      binding.captured = true;
      const idx = this.upvals.length;
      this.upvals.push({ isLocal: true, index: slot - 1, name, binding });
      this.upNames.set(name, idx);
      return idx;
    }
    const up = this.parent.resolveUpval(name);
    if (up != null) {
      const idx = this.upvals.length;
      this.upvals.push({ isLocal: false, index: up, name,
        binding: this.parent.upvals[up].binding });
      this.upNames.set(name, idx);
      return idx;
    }
    return null;
  }
}

// ---- compiler ------------------------------------------------------------
class Compiler {
  compileChunk(src) {
    const ast = parse(src);
    const p = new SProto(null);
    p.isVararg = true;
    this.block(p, ast.body);
    p.emit(SOP.RETURN, 0);
    return p;
  }

  block(p, stmts) {
    p.pushScope();
    for (const st of stmts) this.stat(p, st);
    p.popScope();
  }

  stat(p, st) {
    switch (st.type) {
      case 'TypeAlias':
      case 'TypeFunction':
        return;
      case 'Do':
        return this.block(p, st.body);
      case 'Local':
        return this.local(p, st);
      case 'LocalFunc':
        return this.localFunc(p, st);
      case 'Assign':
        return this.assign(p, st);
      case 'CompoundAssign':
        return this.compound(p, st);
      case 'CallStat':
        return this.exp(p, st.call, 0);
      case 'Return':
        return this.ret(p, st);
      case 'If':
        return this.ifStat(p, st);
      case 'While':
        return this.whileStat(p, st);
      case 'Repeat':
        return this.repeatStat(p, st);
      case 'NumFor':
        return this.numFor(p, st);
      case 'GenFor':
        return this.genFor(p, st);
      case 'Break': {
        if (!p.breaks.length) throw new CompileError('break outside loop');
        p.breaks[p.breaks.length - 1].push(p.emit(SOP.JMP, 0));
        return;
      }
      case 'Continue': {
        if (!p.conts.length) throw new CompileError('continue outside loop');
        p.conts[p.conts.length - 1].push(p.emit(SOP.JMP, 0));
        return;
      }
      default:
        throw new CompileError('unsupported statement ' + st.type);
    }
  }

  local(p, st) {
    const n = st.names.length;
    this.explistFixed(p, st.exprs, n);
    const slots = st.names.map((nm) => p.allocLocal(nm));
    for (let i = slots.length - 1; i >= 0; i--) p.initLocal(slots[i]);
  }

  localFunc(p, st) {
    const slot = p.allocLocal(st.name);
    const idx = this.func(p, st.func);
    p.emit(SOP.CLOSURE, idx);
    p.initLocal(slot);
  }

  assign(p, st) {
    const n = st.targets.length;
    if (n === 1 && st.targets[0].type === 'Name') {
      this.explistFixed(p, st.exprs, 1);
      this.store(p, st.targets[0]);
      return;
    }
    if (n === 1 && st.targets[0].type === 'Index') {
      this.exp(p, st.targets[0].obj, 1);
      this.exp(p, st.targets[0].key, 1);
      this.explistFixed(p, st.exprs, 1);
      p.emit(SOP.SETTABLE);
      return;
    }
    p.pushScope();
    // Lua evaluates every indexed lvalue before the RHS. Save both the
    // object and key: t[i], i = v, j must still write the old t/old i.
    const targets = st.targets.map((target) => {
      if (target.type !== 'Index') return target;
      this.exp(p, target.obj, 1);
      const obj = p.allocLocal('(assignment object)');
      p.emit(SOP.SETLOCAL, obj);
      this.exp(p, target.key, 1);
      const key = p.allocLocal('(assignment key)');
      p.emit(SOP.SETLOCAL, key);
      return { type: 'SavedIndex', obj, key };
    });
    this.explistFixed(p, st.exprs, n);
    const values = targets.map(() => p.allocLocal('(assignment value)'));
    for (let i = n - 1; i >= 0; i--) p.emit(SOP.SETLOCAL, values[i]);
    // Stores are left-to-right in Luau (including duplicate targets and
    // __newindex callbacks), after all RHS values have been captured.
    for (let i = 0; i < n; i++) {
      const target = targets[i];
      if (target.type === 'SavedIndex') {
        p.emit(SOP.GETLOCAL, target.obj);
        p.emit(SOP.GETLOCAL, target.key);
        p.emit(SOP.GETLOCAL, values[i]);
        p.emit(SOP.SETTABLE);
      } else {
        p.emit(SOP.GETLOCAL, values[i]);
        this.store(p, target);
      }
    }
    p.popScope();
  }

  compound(p, st) {
    const bin = this.binOp(st.op);
    if (st.target.type === 'Name') {
      this.exp(p, st.target, 1);
      this.exp(p, st.rhs, 1);
      p.emit(bin);
      this.store(p, st.target);
      return;
    }
    if (st.target.type === 'Index') {
      const isLexicalObj =
        st.target.obj.type === 'Name' &&
        (p.resolveLocal(st.target.obj.name) != null ||
          p.resolveUpval(st.target.obj.name) != null);
      const isLiteralKey = ['Str', 'Num', 'True', 'False'].includes(
        st.target.key.type,
      );
      if (isLexicalObj && isLiteralKey) {
        this.exp(p, st.target.obj, 1);
        this.exp(p, st.target.key, 1);
        this.exp(p, st.target.obj, 1);
        this.exp(p, st.target.key, 1);
        p.emit(SOP.GETTABLE);
        this.exp(p, st.rhs, 1);
        p.emit(bin);
        p.emit(SOP.SETTABLE);
        return;
      }
      p.pushScope();
      const objTmp = p.allocLocal('(obj)');
      const keyTmp = p.allocLocal('(key)');
      this.exp(p, st.target.obj, 1);
      p.emit(SOP.SETLOCAL, objTmp);
      this.exp(p, st.target.key, 1);
      p.emit(SOP.SETLOCAL, keyTmp);
      p.emit(SOP.GETLOCAL, objTmp);
      p.emit(SOP.GETLOCAL, keyTmp);
      p.emit(SOP.GETLOCAL, objTmp);
      p.emit(SOP.GETLOCAL, keyTmp);
      p.emit(SOP.GETTABLE);
      this.exp(p, st.rhs, 1);
      p.emit(bin);
      p.emit(SOP.SETTABLE);
      p.popScope();
      return;
    }
    throw new CompileError('unsupported compound assignment target');
  }

  binOp(op) {
    switch (op) {
      case '+':
        return SOP.ADD;
      case '-':
        return SOP.SUB;
      case '*':
        return SOP.MUL;
      case '/':
        return SOP.DIV;
      case '%':
        return SOP.MOD;
      case '^':
        return SOP.POW;
      case '//':
        return SOP.IDIV;
      case '..':
        return SOP.CONCAT;
      default:
        throw new CompileError('unsupported operator ' + op);
    }
  }

  store(p, tgt) {
    if (tgt.type === 'Name') {
      const slot = p.resolveLocal(tgt.name);
      if (slot != null) return p.emit(SOP.SETLOCAL, slot);
      const up = p.resolveUpval(tgt.name);
      if (up != null) return p.emit(SOP.SETUPVAL, up);
      return p.emit(SOP.SETGLOBAL, p.addConst(tgt.name));
    }
    if (tgt.type === 'Index') {
      const tmp = p.allocLocal('(store)');
      p.emit(SOP.SETLOCAL, tmp);
      this.exp(p, tgt.obj, 1);
      this.exp(p, tgt.key, 1);
      p.emit(SOP.GETLOCAL, tmp);
      return p.emit(SOP.SETTABLE);
    }
    throw new CompileError('invalid assignment target');
  }

  ret(p, st) {
    if (!st.exprs.length) return p.emit(SOP.RETURN, 0);
    const last = st.exprs[st.exprs.length - 1];
    if (isMulti(last)) {
      for (let i = 0; i < st.exprs.length - 1; i++) this.exp(p, st.exprs[i], 1);
      this.exp(p, last, 255);
      p.emit(SOP.RETURNM, st.exprs.length - 1);
    } else {
      for (const e of st.exprs) this.exp(p, e, 1);
      p.emit(SOP.RETURN, st.exprs.length);
    }
  }

  ifStat(p, st) {
    const endJumps = [];
    for (const clause of st.clauses) {
      p.pushScope();
      if (clause.binding) {
        this.exp(p, clause.binding.init, 1);
        const slot = p.allocLocal(clause.binding.name);
        p.initLocal(slot);
      }
      this.exp(p, clause.cond, 1);
      const jf = p.emit(SOP.JMPF, 0);
      this.block(p, clause.body);
      endJumps.push(p.emit(SOP.JMP, 0));
      p.patch(jf, p.pc());
      p.popScope();
    }
    if (st.orelse) this.block(p, st.orelse);
    const end = p.pc();
    for (const j of endJumps) p.patch(j, end);
  }

  whileStat(p, st) {
    p.pushScope();
    const top = p.pc();
    this.exp(p, st.cond, 1);
    const jf = p.emit(SOP.JMPF, 0);
    p.breaks.push([]);
    p.conts.push([]);
    this.block(p, st.body);
    const cont = p.pc();
    for (const j of p.conts.pop()) p.patch(j, cont);
    p.emit(SOP.JMP, top);
    p.patch(jf, p.pc());
    for (const j of p.breaks.pop()) p.patch(j, p.pc());
    p.popScope();
  }

  repeatStat(p, st) {
    p.pushScope();
    p.breaks.push([]);
    p.conts.push([]);
    const top = p.pc();
    for (const s of st.body) this.stat(p, s);
    const cont = p.pc();
    for (const j of p.conts.pop()) p.patch(j, cont);
    this.exp(p, st.cond, 1);
    p.emit(SOP.JMPF, top);
    for (const j of p.breaks.pop()) p.patch(j, p.pc());
    p.popScope();
  }

  numFor(p, st) {
    // Bounds are outside the scope of the newly declared loop variable.
    this.exp(p, st.start, 1);
    this.exp(p, st.stop, 1);
    if (st.step) this.exp(p, st.step, 1);
    else p.emit(SOP.LOADK, p.addConst(1));
    p.pushScope();
    const varSlot = p.allocLocal(st.name);
    p.locals[varSlot - 1].iteration = true;
    p.allocLocal('(for index)');
    p.allocLocal('(for limit)');
    p.allocLocal('(for step)');
    const prep = p.emit(SOP.FORPREP, varSlot, 0);
    p.breaks.push([]);
    p.conts.push([]);
    const bodyTop = p.pc();
    this.block(p, st.body);
    const cont = p.pc();
    for (const j of p.conts.pop()) p.patch(j, cont);
    const loop = p.emit(SOP.FORLOOP, varSlot, 0);
    const breaksArr = p.breaks.pop();
    p.patch(prep, p.pc());
    p.patch(loop, bodyTop);
    for (const j of breaksArr) p.patch(j, p.pc());
    p.popScope();
  }

  genFor(p, st) {
    this.explistFixed(p, st.exprs, 3);
    p.pushScope();
    const fnSlot = p.allocLocal('(iterator)');
    p.allocLocal('(state)');
    p.allocLocal('(control)');
    const varSlots = st.names.map((nm) => {
      const slot = p.allocLocal(nm);
      p.locals[slot - 1].iteration = true;
      return slot;
    });
    p.emit(SOP.SETLOCAL, fnSlot + 2);
    p.emit(SOP.SETLOCAL, fnSlot + 1);
    p.emit(SOP.SETLOCAL, fnSlot);
    p.emit(SOP.TFORPREP, fnSlot);
    const jmp = p.emit(SOP.JMP, 0);
    p.breaks.push([]);
    p.conts.push([]);
    const bodyTop = p.pc();
    this.block(p, st.body);
    const cont = p.pc();
    for (const j of p.conts.pop()) p.patch(j, cont);
    const call = p.emit(SOP.TFORCALL, fnSlot, varSlots.length, 0);
    const breaksArr = p.breaks.pop();
    p.patch(jmp, call);
    p.patch(call, bodyTop);
    for (const j of breaksArr) p.patch(j, p.pc());
    p.popScope();
  }

  explistFixed(p, exprs, n) {
    if (!exprs.length) {
      for (let i = 0; i < n; i++) p.emit(SOP.LOADK, p.addConst(null));
      return;
    }
    if (exprs.length >= n) {
      for (let i = 0; i < n; i++) this.exp(p, exprs[i], 1);
      for (let i = n; i < exprs.length; i++) this.exp(p, exprs[i], 0);
      return;
    }
    for (let i = 0; i < exprs.length - 1; i++) this.exp(p, exprs[i], 1);
    const rem = n - (exprs.length - 1);
    const last = exprs[exprs.length - 1];
    if (isMulti(last)) {
      this.exp(p, last, rem);
    } else {
      this.exp(p, last, 1);
      for (let i = 0; i < rem - 1; i++) p.emit(SOP.LOADK, p.addConst(null));
    }
  }

  func(p, fn) {
    const cp = new SProto(p);
    cp.params = fn.params.length;
    cp.isVararg = !!fn.isVararg;
    cp.pushScope();
    for (const nm of fn.params) cp.allocLocal(nm, false);
    this.block(cp, fn.body);
    cp.popScope();
    cp.emit(SOP.RETURN, 0);
    p.protos.push(cp);
    return p.protos.length - 1;
  }

  exp(p, e, nret) {
    if (nret === 0 && !isMulti(e)) {
      // Excess RHS values are discarded, not unevaluated. An index,
      // arithmetic/metamethod, table or parenthesized call can have effects.
      this.exp(p, e, 1);
      p.emit(SOP.POP, 1);
      return;
    }
    switch (e.type) {
      case 'Nil':
        p.emit(SOP.LOADK, p.addConst(null));
        break;
      case 'True':
        p.emit(SOP.LOADK, p.addConst(true));
        break;
      case 'False':
        p.emit(SOP.LOADK, p.addConst(false));
        break;
      case 'Num':
        p.emit(SOP.LOADK, p.addConst(e.v));
        break;
      case 'Int':
        p.emit(SOP.LOADK, p.addConst(BigInt(e.v)));
        break;
      case 'IntNeg':
        p.emit(SOP.LOADK, p.addConst(BigInt(e.v)));
        break;
      case 'Str':
        p.emit(
          SOP.LOADK,
          p.addConst(Buffer.isBuffer(e.v) ? e.v : Buffer.from(e.v, 'utf8')),
        );
        break;
      case 'Paren':
        this.exp(p, e.e, 1);
        break;
      case 'Vararg':
        if (!p.isVararg)
          throw new CompileError(
            'cannot use varargs outside a vararg function',
          );
        if (nret === 0) return;
        p.emit(SOP.VARARG, nret === 255 ? 0 : nret);
        return;
      case 'Name': {
        const slot = p.resolveLocal(e.name);
        if (slot != null) return p.emit(SOP.GETLOCAL, slot);
        const up = p.resolveUpval(e.name);
        if (up != null) return p.emit(SOP.GETUPVAL, up);
        p.emit(SOP.GETGLOBAL, p.addConst(e.name));
        break;
      }
      case 'Index':
        this.exp(p, e.obj, 1);
        this.exp(p, e.key, 1);
        p.emit(SOP.GETTABLE);
        break;
      case 'Table':
        return this.table(p, e);
      case 'Un':
        this.exp(p, e.e, 1);
        p.emit(e.op === '-' ? SOP.UNM : e.op === 'not' ? SOP.NOT : SOP.LEN);
        break;
      case 'Bin':
        return this.bin(p, e);
      case 'Func': {
        const idx = this.func(p, e);
        p.emit(SOP.CLOSURE, idx);
        break;
      }
      case 'IfExpr':
        return this.ifExpr(p, e);
      case 'Call':
      case 'Method':
        return this.call(p, e, nret);
      default:
        throw new CompileError('unsupported expression ' + e.type);
    }
    if (nret !== 255 && nret > 1) {
      for (let i = 0; i < nret - 1; i++) p.emit(SOP.LOADK, p.addConst(null));
    }
  }

  table(p, e) {
    p.emit(SOP.NEWTABLE);
    let batch = [],
      nextIndex = 1;
    const flush = (expandLast = false) => {
      if (!batch.length) return;
      const fixed = batch.length - (expandLast ? 1 : 0);
      for (let i = 0; i < fixed; i++) this.exp(p, batch[i], 1);
      if (expandLast) this.exp(p, batch[fixed], 255);
      p.emit(SOP.SETLIST, fixed, nextIndex, expandLast ? 1 : 0);
      nextIndex += batch.length;
      batch = [];
    };
    for (let i = 0; i < e.fields.length; i++) {
      const f = e.fields[i];
      if (!f.k) {
        batch.push(f.v);
        if (i === e.fields.length - 1) flush(isMulti(f.v));
      } else {
        flush();
        p.emit(SOP.DUP);
        this.exp(p, f.k, 1);
        this.exp(p, f.v, 1);
        p.emit(SOP.SETTABLE);
      }
    }
    flush();
  }

  bin(p, e) {
    if (e.op === 'and') {
      this.exp(p, e.l, 1);
      const j = p.emit(SOP.JMPF_KEEP, 0);
      this.exp(p, e.r, 1);
      p.patch(j, p.pc());
      return;
    }
    if (e.op === 'or') {
      this.exp(p, e.l, 1);
      const j = p.emit(SOP.JMPT_KEEP, 0);
      this.exp(p, e.r, 1);
      p.patch(j, p.pc());
      return;
    }
    if (e.op === '~=') {
      this.exp(p, e.l, 1);
      this.exp(p, e.r, 1);
      p.emit(SOP.EQ);
      p.emit(SOP.NOT);
      return;
    }
    const op = {
      '+': SOP.ADD,
      '-': SOP.SUB,
      '*': SOP.MUL,
      '/': SOP.DIV,
      '%': SOP.MOD,
      '^': SOP.POW,
      '..': SOP.CONCAT,
      '==': SOP.EQ,
      '<': SOP.LT,
      '<=': SOP.LE,
      '>': SOP.GT,
      '>=': SOP.GE,
      '//': SOP.IDIV,
    }[e.op];
    if (op == null) throw new CompileError('unsupported operator ' + e.op);
    this.exp(p, e.l, 1);
    this.exp(p, e.r, 1);
    p.emit(op);
  }

  ifExpr(p, e) {
    const endJumps = [];
    for (const clause of e.clauses) {
      p.pushScope();
      if (clause.binding) {
        this.exp(p, clause.binding.init, 1);
        const slot = p.allocLocal(clause.binding.name);
        p.initLocal(slot);
      }
      this.exp(p, clause.cond, 1);
      const jf = p.emit(SOP.JMPF, 0);
      this.exp(p, clause.val, 1);
      endJumps.push(p.emit(SOP.JMP, 0));
      p.patch(jf, p.pc());
      p.popScope();
    }
    this.exp(p, e.orelse, 1);
    for (const j of endJumps) p.patch(j, p.pc());
  }

  call(p, e, nret) {
    let extra = 0;
    if (e.type === 'Method') {
      this.exp(p, e.obj, 1);
      p.emit(SOP.SELF, p.addConst(e.name));
      extra = 1;
    } else {
      this.exp(p, e.fn, 1);
    }
    const args = e.args || [];
    const lastMulti = args.length && isMulti(args[args.length - 1]);
    const want = nret === 255 ? 255 : nret;
    if (lastMulti) {
      for (let i = 0; i < args.length - 1; i++) this.exp(p, args[i], 1);
      this.exp(p, args[args.length - 1], 255);
      p.emit(SOP.CALLM, args.length - 1 + extra, want);
    } else {
      for (const a of args) this.exp(p, a, 1);
      p.emit(SOP.CALL, args.length + extra, want);
    }
  }
}

function countOps(p, acc) {
  acc = acc || { n: 0, protos: 0, consts: 0 };
  acc.n += p.code.length;
  acc.protos += 1;
  acc.consts += p.consts.length;
  for (const cp of p.protos) countOps(cp, acc);
  return acc;
}

// Capture immutable lexical bindings by value, like Luau's value upvalues.
// This is binding-identity analysis, never a slot/name union: shadowed locals
// and different loop iterations cannot accidentally share an old cell. A
// write from ANY descendant keeps a reference cell, as do recursion/forward
// initialization and every non-declaration assignment. Mutating a table's
// contents is not rebinding that table's lexical variable.
function analyzeCaptures(p) {
  const forward = [];
  for (let i = 0; i < p.code.length; i++) {
    const ins = p.code[i], field = jumpField(ins[0]);
    if (field && ins[field] > i + 1) forward.push([i + 1, ins[field]]);
  }
  let budget = 1000000;
  for (const binding of p.bindings) {
    if (!binding.captured || binding.upWrites) continue;
    if (binding.parameter || binding.iteration) {
      binding.byValue = binding.writes === 0;
      continue;
    }
    if (!binding.initialPC || binding.writes !== 1 ||
        binding.captures.some(pc => pc < binding.initialPC)) continue;
    let last = 0;
    for (const pc of binding.captures) if (pc > last) last = pc;
    let safe = true;
    for (const [from, to] of forward) {
      // Bound pathological generated input. Missing an optimization is safe;
      // a branch that bypasses initialization must never capture a snapshot.
      if (--budget < 0 || from < binding.initialPC &&
          to > binding.initialPC && to <= last) { safe = false; break; }
    }
    binding.byValue = safe;
  }
  for (const child of p.protos) analyzeCaptures(child);
}

// Decide cell access once on the server. Previously *every* local read and
// write called two Lua helpers + type/rawget to guess whether a value was a
// cell. Escaping lexical bindings are boxed; unrelated bindings that reuse
// their slots stay raw. Immutable captures are snapshots; mutable captures
// retain a fresh cell per declaration/loop iteration, including parameters.
function prepareProto(p) {
  for (const child of p.protos) prepareProto(child);
  const needsCell = binding => binding?.captured && !binding.byValue;
  const prefix = [];
  for (let i = 1; i <= p.params; i++) {
    if (needsCell(p.bindings[i - 1])) prefix.push([SOP.BOXARG, i, 0, 0]);
  }
  for (const ins of p.code) {
    if (needsCell(ins.binding)) {
      if (ins[0] === SOP.GETLOCAL) ins[0] = SOP.GETCELL;
      else if (ins[0] === SOP.SETLOCAL) ins[0] = SOP.SETCELL;
      else if (ins[0] === SOP.NEWLOCAL) ins[0] = SOP.NEWCELL;
      else if (ins[0] === SOP.FORPREP || ins[0] === SOP.FORLOOP) ins[3] = 1;
    }
    if (ins[0] === SOP.TFORCALL) {
      const mask = Buffer.alloc(ins[2]);
      let captured = false;
      for (let i = 0; i < mask.length; i++) {
        if (needsCell(ins.bindings[i])) {
          mask[i] = 1;
          captured = true;
        }
      }
      if (captured) {
        ins[0] = SOP.TFORCALLC;
        ins[2] = p.addConst(mask);
      }
    }
    if (prefix.length) {
      if (
        ins[0] === SOP.JMP ||
        ins[0] === SOP.JMPF ||
        ins[0] === SOP.JMPF_KEEP ||
        ins[0] === SOP.JMPT_KEEP
      )
        ins[1] += prefix.length;
      else if (ins[0] === SOP.FORPREP || ins[0] === SOP.FORLOOP)
        ins[2] += prefix.length;
      else if (ins[0] === SOP.TFORCALL || ins[0] === SOP.TFORCALLC)
        ins[3] += prefix.length;
    }
  }
  if (prefix.length) p.code = prefix.concat(p.code);
  // Tail calls do not need a result pack/unpack round-trip. Keep the old
  // return instruction as a boundary until the relocation pass below.
  const targets = new Set();
  for (const ins of p.code) {
    const field = jumpField(ins[0]);
    if (field) targets.add(ins[field]);
  }
  for (let i = 0; i + 1 < p.code.length; i++) {
    const ins = p.code[i],
      next = p.code[i + 1];
    if (
      (ins[0] === SOP.CALL || ins[0] === SOP.CALLM) &&
      ins[2] === 255 &&
      next[0] === SOP.RETURNM &&
      next[1] === 0 &&
      !targets.has(i + 2)
    ) {
      ins[2] = ins[0] === SOP.CALLM ? 1 : 0;
      ins[0] = SOP.TAILCALL;
    }
  }
  return p;
}

function compileProgram(src) {
  const compiled = new Compiler().compileChunk(src);
  analyzeCaptures(compiled);
  const prepared = prepareProto(compiled);
  // Binding objects and parent links are compile-time only. Do not retain a
  // whole AST/scope graph through native planning, packing and encryption.
  const clean = (p, depth = 1) => {
    if (depth > 200)
      throw new CompileError('function nesting exceeds the supported limit');
    return {
      params: p.params,
      isVararg: p.isVararg,
      maxRegs: p.maxRegs,
      consts: p.consts,
      upvals: p.upvals.map((u) => ({ isLocal: u.isLocal, index: u.index,
        ...(u.binding.byValue ? {byValue: true} : {}) })),
      code: p.code.map((ins) => ins.slice(0, 4)),
      protos: p.protos.map((child) => clean(child, depth + 1)),
    };
  };
  const proto = clean(prepared);
  return { proto, stats: countOps(proto) };
}


export { compileProgram };
export { SOP };
export { OP_COUNT };
export { numStr };
export { CompileError };
