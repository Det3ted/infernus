// VantLite parser: reuses the battle-tested repo lexer/parser and adapts its
// AST to the shape the VantLite compiler consumes (type-tagged nodes with
// .type fields, explicit Method nodes, table field lists, for-loop field
// names). goto/labels are not supported by this backend and are rejected.
import { parse as vParse, ParseError as VParseError } from '../vantobf/parser.js';

export class ParseError extends Error {
  constructor(msg, line) { super(msg); this.line = line; }
}

function convN(e) {
  switch (e.t) {
    case 'Nil': return { type: 'Nil' };
    case 'True': return { type: 'True' };
    case 'False': return { type: 'False' };
    case 'Num': return { type: 'Num', v: e.v };
    case 'Str': return { type: 'Str', v: e.v };
    case 'Paren': return { type: 'Paren', e: convN(e.e) };
    case 'Vararg': return { type: 'Vararg' };
    case 'Name': return { type: 'Name', name: e.name };
    case 'Index': return { type: 'Index', obj: convN(e.obj), key: convN(e.key) };
    case 'Table':
      return {
        type: 'Table',
        fields: e.entries.map((f) => (f.k ? { k: convN(f.k), v: convN(f.v) } : { v: convN(f.v) })),
      };
    case 'Un': return { type: 'Un', op: e.op, e: convN(e.e) };
    case 'Bin':
      return { type: 'Bin', op: e.op === '!=' ? '~=' : e.op, l: convN(e.l), r: convN(e.r) };
    case 'Func':
      return { type: 'Func', params: e.params.slice(), isVararg: !!e.isVararg, body: convB(e.body) };
    case 'Call':
      if (e.method)
        return { type: 'Method', obj: convN(e.func), name: e.method, args: e.args.map(convN) };
      return { type: 'Call', fn: convN(e.func), args: e.args.map(convN) };
    default:
      throw new ParseError('expresion no soportada: ' + e.t, e.line || 0);
  }
}

function convS(st) {
  switch (st.t) {
    case 'Label':
    case 'Goto':
      throw new ParseError('goto/labels no soportados en este motor', st.line || 0);
    case 'Do': return { type: 'Do', body: convB(st.body) };
    case 'Local': return { type: 'Local', names: st.names.slice(), exprs: st.exprs.map(convN) };
    case 'LocalFunc': return { type: 'LocalFunc', name: st.name, func: convN(st.fn) };
    case 'FuncStat': {
      // function a.b.c(:m)? end -> Assign sobre la cadena de indices
      const { parts, method } = st.target;
      let target = { type: 'Name', name: parts[0] };
      for (let i = 1; i < parts.length; i++)
        target = { type: 'Index', obj: target, key: { type: 'Str', v: parts[i] } };
      if (method)
        target = { type: 'Index', obj: target, key: { type: 'Str', v: method } };
      return { type: 'Assign', targets: [target], exprs: [convN(st.fn)] };
    }
    case 'Assign':
      return { type: 'Assign', targets: st.targets.map(convN), exprs: st.exprs.map(convN) };
    case 'CompAssign':
      return { type: 'CompoundAssign', op: st.op, target: convN(st.target), rhs: convN(st.expr) };
    case 'ExprStat': return { type: 'CallStat', call: convN(st.expr) };
    case 'Return': return { type: 'Return', exprs: st.exprs.map(convN) };
    case 'If':
      return {
        type: 'If',
        clauses: st.clauses.map((c) => ({ cond: convN(c.cond), body: convB(c.body) })),
        orelse: st.orelse ? convB(st.orelse) : null,
      };
    case 'While': return { type: 'While', cond: convN(st.cond), body: convB(st.body) };
    case 'Repeat': return { type: 'Repeat', body: convB(st.body), cond: convN(st.cond) };
    case 'NumFor':
      return {
        type: 'NumFor',
        name: st.name,
        start: convN(st.from),
        stop: convN(st.to),
        step: st.step ? convN(st.step) : null,
        body: convB(st.body),
      };
    case 'GenFor':
      return { type: 'GenFor', names: st.names.slice(), exprs: st.exprs.map(convN), body: convB(st.body) };
    case 'Break': return { type: 'Break' };
    case 'Continue': return { type: 'Continue' };
    default:
      throw new ParseError('declaracion no soportada: ' + st.t, st.line || 0);
  }
}

function convB(stmts) { return stmts.map(convS); }

export function parse(src) {
  const ast = vParse(src);
  return { body: convB(ast) };
}

export { VParseError as ParseErrorAlias };
