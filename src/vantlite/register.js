'use strict';

// VantLite register backend. Expression IR is a server-side convenience only:
// the shipped machine has explicit source/destination registers, no operand
// stack, no dynamic instruction unmasking, and no inherited stack-VM runtime.
// Calls and returns carry fixed shapes on hot paths: CALL0-4/RETURN0-2/TAIL0-2
// replace a counted CALL + table.unpack/table.pack pair with direct register
// expressions in both the VM and native fallback paths.
import { SOP as O } from "./compiler.js";
const ARITY = {
  K: 2,
  NIL: 1,
  BOOL: 2,
  MOVE: 2,
  GLOBAL: 2,
  SETGLOBAL: 2,
  UP: 2,
  VALUEUP: 2,
  SETUP: 2,
  CELLGET: 2,
  CELLSET: 2,
  NEW: 1,
  BOX: 1,
  INDEX: 3,
  STORE: 3,
  LIST: 4,
  LISTOPEN: 5,
  METHOD: 3,
  ADD: 3,
  SUB: 3,
  MUL: 3,
  DIV: 3,
  MOD: 3,
  POW: 3,
  IDIV: 3,
  CONCAT: 3,
  EQ: 3,
  LT: 3,
  LE: 3,
  GT: 3,
  GE: 3,
  NEG: 2,
  NOT: 2,
  LEN: 2,
  JUMP: 1,
  FALSE: 2,
  TRUE: 2,
  CALL: 3,
  CALLOPEN: 4,
  CALL0: 2,
  CALL1: 2,
  CALL2: 2,
  CALL3: 2,
  CALL4: 2,
  RETURN: 2,
  RETURNOPEN: 3,
  RETURN0: 1,
  RETURN1: 1,
  RETURN2: 1,
  TAIL: 2,
  TAIL0: 1,
  TAIL1: 1,
  TAIL2: 1,
  TAILOPEN: 3,
  CLOSURE: 2,
  VARARG: 2,
  FOR: 4,
  NEXTFOR: 3,
  ITERPREP: 1,
  ITER: 4,
};
const JUMP = { JUMP: 1, FALSE: 2, TRUE: 2, FOR: 2, NEXTFOR: 2, ITER: 4 };
const binary = new Map(
  [
    'ADD',
    'SUB',
    'MUL',
    'DIV',
    'MOD',
    'POW',
    'IDIV',
    'CONCAT',
    'EQ',
    'LT',
    'LE',
    'GT',
    'GE',
  ].map((name) => [O[name], name]),
);
const producers = new Set([
  'K',
  'NIL',
  'BOOL',
  'MOVE',
  'GLOBAL',
  'UP',
  'VALUEUP',
  'CELLGET',
  'NEW',
  'INDEX',
  ...binary.values(),
  'NEG',
  'NOT',
  'LEN',
  'CLOSURE',
]);

function lower(p) {
  const n = p.code.length,
    heights = new Int32Array(n).fill(-1),
    work = [[1, 0]];
  let maxStack = 0;
  while (work.length) {
    const [pc, h] = work.pop();
    if (pc < 1 || pc > n || h < 0)
      throw new Error('VantLite: invalid IR control flow');
    if (heights[pc - 1] >= 0) {
      if (heights[pc - 1] !== h)
        throw new Error('VantLite: inconsistent register flow');
      continue;
    }
    heights[pc - 1] = h;
    maxStack = Math.max(maxStack, h);
    const [op, a, b, c] = p.code[pc - 1];
    let need = 0,
      delta = 0,
      edges;
    if (
      [
        O.LOADK,
        O.LOADNIL,
        O.LOADBOOL,
        O.GETGLOBAL,
        O.GETLOCAL,
        O.GETUPVAL,
        O.GETCELL,
        O.NEWTABLE,
        O.CLOSURE,
      ].includes(op)
    )
      delta = 1;
    else if ([O.SETGLOBAL, O.SETLOCAL, O.SETUPVAL, O.SETCELL].includes(op)) {
      need = 1;
      delta = -1;
    } else if (binary.has(op) || op === O.GETTABLE) {
      need = 2;
      delta = -1;
    } else if ([O.UNM, O.NOT, O.LEN].includes(op)) need = 1;
    else if (op === O.SETTABLE) {
      need = 3;
      delta = -3;
    } else if (op === O.SETLIST) {
      need = a + 1 + (c ? 1 : 0);
      delta = -a - (c ? 1 : 0);
    } else if (op === O.SELF) {
      need = 1;
      delta = 1;
    } else if (op === O.POP) {
      need = a;
      delta = -a;
    } else if (op === O.DUP) {
      need = 1;
      delta = 1;
    } else if (op === O.VARARG) delta = a || 1;
    else if (op === O.CALL || op === O.CALLM) {
      need = a + 1 + (op === O.CALLM ? 1 : 0);
      delta = (b === 255 ? 1 : b) - need;
    } else if (op === O.RETURN || op === O.RETURNM || op === O.TAILCALL) {
      need =
        op === O.RETURN ? a : op === O.RETURNM ? a + 1 : a + 1 + (b ? 1 : 0);
      edges = [];
    } else if (op === O.JMP) edges = [[a, h]];
    else if (op === O.JMPF) {
      need = 1;
      edges = [
        [a, h - 1],
        [pc + 1, h - 1],
      ];
    } else if (op === O.JMPF_KEEP || op === O.JMPT_KEEP) {
      need = 1;
      edges = [
        [a, h],
        [pc + 1, h - 1],
      ];
    } else if (op === O.FORPREP) {
      need = 3;
      edges = [
        [b, h - 3],
        [pc + 1, h - 3],
      ];
    } else if (op === O.FORLOOP)
      edges = [
        [b, h],
        [pc + 1, h],
      ];
    else if (op === O.TFORCALL || op === O.TFORCALLC)
      edges = [
        [c, h],
        [pc + 1, h],
      ];
    else if (![O.NEWLOCAL, O.NEWCELL, O.BOXARG, O.TFORPREP].includes(op))
      throw new Error('VantLite: unknown IR operation');
    if (h < need) throw new Error('VantLite: invalid register operand');
    work.push(...(edges || [[pc + 1, h + delta]]));
  }
  const t = (i) => p.maxRegs + i,
    code = [],
    positions = new Int32Array(n + 1),
    targets = new Set();
  for (const ins of p.code) {
    const field = [O.JMP, O.JMPF, O.JMPF_KEEP, O.JMPT_KEEP].includes(ins[0])
      ? 1
      : [O.FORPREP, O.FORLOOP].includes(ins[0])
        ? 2
        : [O.TFORCALL, O.TFORCALLC].includes(ins[0])
          ? 3
          : 0;
    if (field) targets.add(ins[field]);
  }
  let removedMoves = 0;
  const emittedCodeAt = [];
  for (let i = 0; i < n; i++) {
    if (heights[i] < 0) continue;
    const [op, a, b, c] = p.code[i],
      h = heights[i];
    const emit = (...ins) => { emittedCodeAt.push(i); code.push(ins); };
    if (op === O.LOADK) emit('K', t(h + 1), a + 1);
    else if (op === O.LOADNIL) emit('NIL', t(h + 1));
    else if (op === O.LOADBOOL) emit('BOOL', t(h + 1), a);
    else if (op === O.GETGLOBAL) emit('GLOBAL', t(h + 1), a + 1);
    else if (op === O.SETGLOBAL) emit('SETGLOBAL', a + 1, t(h));
    else if (op === O.GETLOCAL) emit('MOVE', t(h + 1), a);
    else if (op === O.SETLOCAL) {
      const last = code[code.length - 1];
      // A last-use result can be written directly to its lexical destination.
      // Never cross a branch target or change a pre-existing operand read.
      if (
        !targets.has(i + 1) &&
        last &&
        producers.has(last[0]) &&
        last[1] === t(h)
      ) {
        last[1] = a;
        removedMoves++;
      } else emit('MOVE', a, t(h));
    } else if (op === O.GETUPVAL) emit(p.upvals[a].byValue ? 'VALUEUP' : 'UP', t(h + 1), a + 1);
    else if (op === O.SETUPVAL) emit('SETUP', a + 1, t(h));
    else if (op === O.GETCELL) emit('CELLGET', t(h + 1), a);
    else if (op === O.SETCELL) emit('CELLSET', a, t(h));
    else if (op === O.NEWTABLE) emit('NEW', t(h + 1));
    else if (op === O.GETTABLE) emit('INDEX', t(h - 1), t(h - 1), t(h));
    else if (op === O.SETTABLE) emit('STORE', t(h - 2), t(h - 1), t(h));
    else if (op === O.SETLIST) {
      if (c) emit('LISTOPEN', t(h - a - 1), b, a, t(h - a), t(h));
      else emit('LIST', t(h - a), b, a, t(h - a + 1));
    } else if (op === O.SELF) emit('METHOD', t(h), t(h), a + 1);
    else if (binary.has(op)) emit(binary.get(op), t(h - 1), t(h - 1), t(h));
    else if ([O.UNM, O.NOT, O.LEN].includes(op))
      emit(op === O.UNM ? 'NEG' : op === O.NOT ? 'NOT' : 'LEN', t(h), t(h));
    else if (op === O.NEWLOCAL) emit('NIL', a);
    else if (op === O.NEWCELL) emit('NEW', a);
    else if (op === O.BOXARG) emit('BOX', a);
    else if (op === O.DUP) emit('MOVE', t(h + 1), t(h));
    else if (op === O.POP) {
      /* lifetime ends statically; no runtime stack pop */
    } else if (op === O.CALL) {
      // Fixed argument shapes unpack registers directly: no table.unpack and
      // no table.pack on the call path. These are the shapes hot code is full
      // of; wider calls and open results keep the counted forms.
      if (b !== 255 && a <= 4) emit('CALL' + a, t(h - a), b);
      else emit('CALL', t(h - a), a, b);
    } else if (op === O.CALLM) emit('CALLOPEN', t(h - a - 1), a, b, t(h));
    else if (op === O.RETURN) {
      // Zero, one and two fixed returns, the shapes closures actually return
      // with, skip table.unpack entirely.
      if (a <= 2) emit('RETURN' + a, a ? t(h - a + 1) : 0);
      else emit('RETURN', a ? t(h - a + 1) : 0, a);
    } else if (op === O.RETURNM) emit('RETURNOPEN', t(h - a), a, t(h));
    else if (op === O.TAILCALL) {
      if (!b && a <= 2) emit('TAIL' + a, t(h - a));
      else
        emit(
          b ? 'TAILOPEN' : 'TAIL',
          t(h - a - (b ? 1 : 0)),
          a,
          ...(b ? [t(h)] : []),
        );
    } else if (op === O.VARARG) emit('VARARG', t(h + 1), a);
    else if (op === O.CLOSURE) emit('CLOSURE', t(h + 1), a + 1);
    else if (op === O.JMP) {
      if (a !== i + 2) emit('JUMP', a);
    }
    else if (op === O.JMPF || op === O.JMPF_KEEP || op === O.JMPT_KEEP)
      emit(op === O.JMPT_KEEP ? 'TRUE' : 'FALSE', t(h), a);
    else if (op === O.FORPREP) emit('FOR', a, b, t(h - 2), c);
    else if (op === O.FORLOOP) emit('NEXTFOR', a, b, c);
    else if (op === O.TFORPREP) emit('ITERPREP', a);
    else if (op === O.TFORCALL || op === O.TFORCALLC)
      emit(
        'ITER',
        a,
        op === O.TFORCALL ? b : p.consts[b].length,
        op === O.TFORCALL ? 0 : b + 1,
        c,
      );
    else throw new Error('VantLite: unimplemented register operation');
  }
  positions[n] = code.length + 1;

  // Kingmor-style peephole: copy propagation over temp copies. The immediate
  // consumer of `MOVE temp, src` reads src instead, and the copy itself is
  // dropped when that consumer overwrites the register anyway. Lexical local
  // writes (dst <= maxRegs) are real assignments and never touched, and
  // nothing is rewritten across a branch target, where the register may hold
  // a different merged value.
  const PEEP_READS = {
    MOVE: [2], CELLGET: [2], INDEX: [2, 3], STORE: [1, 2, 3], CELLSET: [2],
    SETUP: [2], SETGLOBAL: [2], NEG: [2], NOT: [2], LEN: [2],
    FALSE: [1], TRUE: [1], RETURN1: [1], RETURN2: [1, 2],
  };
  for (const name of ['ADD', 'SUB', 'MUL', 'DIV', 'MOD', 'POW', 'IDIV', 'CONCAT', 'EQ', 'LT', 'LE', 'GT', 'GE'])
    PEEP_READS[name] = [2, 3];
  const PEEP_WRITES = {
    MOVE: [1], K: [1], NIL: [1], BOOL: [1], NEW: [1], CLOSURE: [1],
    GLOBAL: [1], UP: [1], VALUEUP: [1], BOX: [1], CELLGET: [1], INDEX: [1],
    NEG: [1], NOT: [1], LEN: [1],
  };
  for (const name of ['ADD', 'SUB', 'MUL', 'DIV', 'MOD', 'POW', 'IDIV', 'CONCAT', 'EQ', 'LT', 'LE', 'GT', 'GE'])
    PEEP_WRITES[name] = [1];
  for (let pass = 0; pass < 3; pass++) {
    // Output position of each IR pc with the current code layout.
    const outPos = new Int32Array(n + 1);
    let np = code.length + 1;
    for (let i = n - 1; i >= 0; i--) {
      const e = emittedCodeAt.indexOf(i);
      if (e >= 0) np = e + 1;
      outPos[i] = np;
    }
    outPos[n] = code.length + 1;
    const outTargets = new Set([...targets].map((pc) => outPos[pc - 1]));
    let changed = false;
    for (let j = 0; j < code.length - 1; j++) {
      const mv = code[j];
      if (mv[0] !== 'MOVE' || mv[1] <= p.maxRegs) continue;
      if (outTargets.has(j + 1) || outTargets.has(j + 2)) continue;
      const nx = code[j + 1];
      const reads = PEEP_READS[nx[0]], writes = PEEP_WRITES[nx[0]];
      if (reads === undefined) continue;
      const src = mv[2], dst = mv[1];
      if (writes && writes.includes(src)) continue;
      for (const slot of reads) if (nx[slot] === dst) nx[slot] = src;
      if (writes && writes.includes(dst)) {
        code[j] = null;
        removedMoves++;
        changed = true;
      }
    }
    if (!changed) break;
    const kept = [], keptAt = [];
    for (let j = 0; j < code.length; j++)
      if (code[j]) {
        kept.push(code[j]);
        keptAt.push(emittedCodeAt[j]);
      }
    code = kept;
    emittedCodeAt.length = 0;
    emittedCodeAt.push(...keptAt);
  }

  // Final positions from the compacted layout, then jump relocation.
  positions.fill(-1);
  let np = code.length + 1;
  for (let i = n - 1; i >= 0; i--) {
    const e = emittedCodeAt.indexOf(i);
    if (e >= 0) np = e + 1;
    positions[i] = np;
  }
  positions[n] = code.length + 1;
  // The producer/store peephole removes the store itself, not its predecessor;
  // preserve the store PC's successor mapping for forward/backward relocation.
  for (const ins of code)
    if (JUMP[ins[0]]) ins[JUMP[ins[0]]] = positions[ins[JUMP[ins[0]]] - 1];
  return {
    ...p,
    code,
    protos: p.protos.map(lower),
    registers: p.maxRegs + maxStack,
    registerStats: { input: n, output: code.length, removedMoves },
  };
}

export { lower };
export { ARITY };
export { JUMP };
