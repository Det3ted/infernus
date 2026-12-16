// VantObf - Compilador AST -> VM propia (bytecode + runtime Lua)
// Parte 1: compilador
import { ParseError } from './parser.js';
import { lzEncode } from './lz.js';

import { renameLocals } from './rename.js';
import { maskBytes, ovmIifeLua } from './ovm.js';

// Sonda math.floor endurecida (floor_v6): la floor nativa se valida en el motor contra una
// implementacion independiente (15 rutas, consensus y firma de entorno). La plantilla pooled
// lleva sus cadenas como ${B("...")} para que entren al pool cifrado de cada seccion.
import { readFileSync as __floorV6Read } from 'fs';
let __floorV6Tpl = null;
function floorV6Tpl() {
  if (__floorV6Tpl === null) __floorV6Tpl = __floorV6Read(new URL('./floor_v6_pooled.tpl', import.meta.url), 'utf8');
  return __floorV6Tpl;
}

// Fase 17: los marcadores globales del handshake VM-motor/payload ya no usan nombres
// fijos. Cada build deriva los suyos del seed (determinista): un scanner que conozca
// el nombre de un build no sirve para otro. HYPERIUM_ENV queda fijo a proposito: es
// el canal documentado del loader (el loader lo publica en claro por diseno).
function gKeysFor(seed) {
  let s = (Math.abs(Math.floor(seed)) || 1) % 2147483646; if (!s) s = 1;
  const abc = 'abcdefghjkmnpqrstuvwxyz23456789';
  const gen = (n) => { let o = ''; for (let i = 0; i < n; i++) { s = (s * 16807) % 2147483647; o += abc[(s - 1) % abc.length]; } return o; };
  const k = () => 'HYPER' + gen(4) + 'IUM' + gen(4);
  return { vm: k(), ver: k(), blobLen: k(), b64Len: k(), atP: k() };
}

// Mensaje que se muestra cuando falla un chequeo de manipulacion/entorno (bots de deobf,
// emuladores, hooks). Mismo texto que MSG.TAMPERING del loader.
const TAMPER_MSG = "Tampering detected. Hyperium is protected, don't try to bypass it.";
const LT = !!process.env.VANTOBF_LOCALTEST; if (typeof console !== "undefined" && process.env.VANTOBF_DBG) console.error("[dbg vm.js LT] " + LT);

const noFuse = () => process.env.VANT_NO_FUSE === '1';

export const OP_NAMES = ['MOVE','LOADK','LOADBOOL','LOADNIL','GETGLOBAL','SETGLOBAL','GETUPVAL','SETUPVAL',
  'ADD','SUB','MUL','DIV','MOD','POW','UNM','NOT','LEN','CONCAT','EQ','LT','LE','JMP','TEST',
  'CALL','RETURN','CLOSURE','NEWTABLE','GETTABLE','SETTABLE','SELF','VARARG','SETLIST',
  'FORPREP','FORLOOP','TFORCALL','TFORLOOP','BAND','BOR','BXOR','SHL','SHR','BOXNEW','BOXGET','BOXSET',
  'GETTABLEK','SETTABLEK','ADDK','SUBK','MULK','DIVK','MODK','POWK','EQK','LTK','LEK'];
// OP0_COUNT: los ops originales se barajan entre 0..OP0_COUNT-1. Las superinstrucciones
// (dos instrucciones seguidas fundidas en una) van SIEMPRE al final: sus valores de opcode
// son >= OP0_COUNT y el runtime lee su cuarto operando solo cuando ve un valor de ese rango.
export const OP0_COUNT = OP_NAMES.length;
for (const n of ['MULK_ADDK','MULK_SUBK','MULK_MULK','MULK_DIVK','ADDK_ADDK','ADDK_SUBK','ADDK_MULK','ADDK_DIVK',
  'SUBK_ADDK','SUBK_SUBK','SUBK_MULK','SUBK_DIVK','DIVK_ADDK','DIVK_SUBK','DIVK_MULK','DIVK_DIVK',
  'GETTABLEK2','GETTABLEK_CALL','SELF_CALL','GETGLOBAL_CALL']) OP_NAMES.push(n);
// basura estilo Luraph: opcodes muertos (nunca salen del compilador), el despacho
// los ejecuta con aritmetica opaca y el esparcido los mete entre instrucciones reales
for (const n of ['JUNK1','JUNK2','JUNK3']) OP_NAMES.push(n);
export const OP = {};
OP_NAMES.forEach((n, i) => { OP[n] = i; });

export class VantError extends Error {}

class FnCtx {
  constructor(parent, isVararg) {
    this.parent = parent;
    this.isVararg = !!isVararg;
    this.locals = []; // {name, reg, box (index|-1), from}
    this.scopes = [];
    this.freeReg = 0;
    this.code = [];
    this.k = [];
    this.kMap = new Map();
    this.protos = [];
    this.upvals = new Map(); // name -> upval index
    this.upvalList = [];
    this.captured = new Set(); // nombres de locales capturados por funciones hijas
    this.nboxes = 0;
    this.breaks = [];
    this.continues = [];
    this.loopEnd = null;
    this.loopContinue = null;
    this.labels = new Map(); // nombre -> pc destino
    this.gotos = []; // {pc, label} pendientes de resolver
  }
  newReg() { const r = this.freeReg; this.freeReg++; if (this.freeReg > (this.maxReg || 0)) this.maxReg = this.freeReg; return r; }
  bump(to) { if (to > this.freeReg) this.freeReg = to; if (this.freeReg > (this.maxReg || 0)) this.maxReg = this.freeReg; }
  addK(v) {
    if (typeof v === 'number' && Number.isInteger(v) && Math.abs(v) < 100000) {
      // normalizar enteros para reutilizar constantes
    }
    const key = typeof v === 'string' ? 's:' + v : 'n:' + v;
    if (this.kMap.has(key)) return this.kMap.get(key);
    const idx = this.k.length;
    this.k.push(v); this.kMap.set(key, idx);
    return idx;
  }
  findLocal(name) {
    for (let i = this.locals.length - 1; i >= 0; i--) if (this.locals[i].name === name) return this.locals[i];
    return null;
  }
  declareLocal(name) {
    const reg = this.newReg();
    const loc = { name, reg, box: -1, from: 'decl' };
    this.locals.push(loc);
    return loc;
  }
  declareLocalBoxed(name) {
    const reg = this.newReg();
    const box = this.nboxes++;
    const loc = { name, reg, box, from: 'decl' };
    this.locals.push(loc);
    return loc;
  }
}

function tryUpval(ctx, name) {
  try { upvalIndex(ctx, name); return true; }
  catch (err) { return false; }
}

function upvalIndex(ctx, name) {
  if (ctx.upvals.has(name)) return ctx.upvals.get(name);
  const parent = ctx.parent;
  if (!parent) throw new VantError('upvalue no resoluble: ' + name);
  const pLocal = parent.findLocal(name);
  let entry;
  if (pLocal) {
    if (pLocal.box < 0) throw new VantError('captura no soportada: ' + name + ' (local sin caja en la funcion padre)');
    entry = { kind: 1, idx: pLocal.box };
    parent.captured.add(name);
  } else {
    const pIdx = upvalIndex(parent, name);
    entry = { kind: 0, idx: pIdx };
  }
  const idx = ctx.upvalList.length;
  ctx.upvalList.push(entry);
  ctx.upvals.set(name, idx);
  return idx;
}

export function compile(ast, rootCaps) {
  const root = new FnCtx(null, true);
  root.capturedNames = rootCaps || new Set();
  compileBlock(root, ast, null);
  resolveGotos(root);
  emit(root, OP.RETURN, 0, 1, 0);
  finishFrame(root);
  const _res = { root, protos: collectProtos(root) };
  if (globalThis.__NF_DUMP_BC) {
    const out = [];
    for (const fn of _res.protos) {
      const hits = [];
      fn.code.forEach((ins, i) => {
        const nm = OP_NAMES[ins.o];
        if ((nm === 'GETTABLEK' || nm === 'GETTABLEK2' || nm === 'GETTABLE') && typeof fn.k[ins.c] === 'string' && fn.k[ins.c].includes('background')) hits.push({ i, nm, key: fn.k[ins.c] });
      });
      if (hits.length) {
        out.push({ pid: fn.pid, np: fn.np, nv: fn.nv, nr: fn.nr, nc: fn.code.length, nk: fn.k.length,
          hits,
          k: fn.k,
          code: fn.code.map(ins => [OP_NAMES[ins.o] || ('S' + ins.o), ins.a, ins.b, ins.c]) });
      }
    }
    globalThis.__NF_DUMP_RESULT = JSON.stringify(out);
  }
  return _res;
}

function collectProtos(root, count) {
  const list = [];
  function walk(fn) {
    fn.pid = list.length + 1;
    list.push(fn);
    for (const c of fn.protos) walk(c);
  }
  walk(root);
  function resolve(fn) {
    for (const ins of fn.code) {
      if (ins.o === OP.CLOSURE && ins.pRef) { ins.b = ins.pRef.pid; delete ins.pRef; }
    }
    for (const c of fn.protos) resolve(c);
  }
  resolve(root);
  return list;
}

function resolveGotos(ctx) {
  for (const g of ctx.gotos) {
    const t = ctx.labels.get(g.label);
    if (t === undefined) throw new VantError('goto a etiqueta inexistente: ' + g.label);
    patchJump(ctx, g.pc, t);
  }
  ctx.gotos = [];
}

function finishFrame(fn) {
  fn.nr = Math.max(fn.maxReg || 0, fn.freeReg) + 1;
}

function emit(ctx, o, a, b, c, d) {
  ctx.code.push({ o, a, b, c, d });
  return ctx.code.length; // 1-indexado conceptualmente: pc de la siguiente
}

function emitJump(ctx) {
  const idx = ctx.code.length;
  ctx.code.push({ o: OP.JMP, a: 0, b: 0, c: 0, _jump: true });
  return idx;
}
function patchJump(ctx, idx, target) {
  // b = target - (idx+1) relativo a la siguiente instruccion (idx es 0-based; pcs 1-based)
  ctx.code[idx].b = target - (idx + 1);
}
function patchList(ctx, list, target) { for (const i of list) patchJump(ctx, i, target); }

function beginScope(ctx) { ctx.scopes.push({ base: ctx.locals.length, regBase: ctx.freeReg }); }
function endScope(ctx) {
  const sc = ctx.scopes.pop();
  ctx.locals.length = sc.base;
  ctx.freeReg = sc.regBase;
}

function isTruthCheckNeeded() { return true; }

const K_OPS = { '+': 'ADDK', '-': 'SUBK', '*': 'MULK', '/': 'DIVK', '%': 'MODK', '^': 'POWK' };

// Superinstruccion aritmetica: funde (src op1 K1) op2 K2 en una sola instruccion cuando
// el operando que iria en registro es a su vez aritmetica con constante. Se decide aqui,
// en el compilador: no hay instruccion intermedia ni salto posible entre ambas, asi que
// la fusion es segura por construccion y el registro intermedio nunca llega a existir.
function tryFuseArith(ctx, l, op2, k2v, dst) {
  if (!l || l.t !== 'Bin') return false;
  const op1name = K_OPS[l.op];
  if (!op1name) return false;
  let src, k1v;
  if (l.r.t === 'Num') { src = l.l; k1v = l.r.v; }
  else if (l.l.t === 'Num' && (l.op === '+' || l.op === '*')) { src = l.r; k1v = l.l.v; }
  else return false;
  const op2name = op2 === OP.ADDK ? 'ADDK' : op2 === OP.SUBK ? 'SUBK' : op2 === OP.MULK ? 'MULK' : op2 === OP.DIVK ? 'DIVK' : null;
  if (!op2name) return false;
  const name = op1name + '_' + op2name;
  if (!OP[name]) return false;
  const srcReg = exprReg(ctx, src);
  emit(ctx, OP[name], dst, srcReg, ctx.addK(k1v), ctx.addK(k2v));
  return true;
}

// compila una expresion en el registro dst
function compileExpr(ctx, e, dst) {
  switch (e.t) {
    case 'Num': emit(ctx, OP.LOADK, dst, ctx.addK(e.v), 0); return;
    case 'Str': emit(ctx, OP.LOADK, dst, ctx.addK(e.v), 0); return;
    case 'Nil': emit(ctx, OP.LOADNIL, dst, 0, 0); return;
    case 'True': emit(ctx, OP.LOADBOOL, dst, 1, 0); return;
    case 'False': emit(ctx, OP.LOADBOOL, dst, 0, 0); return;
    case 'Vararg': {
      emit(ctx, OP.VARARG, dst, 1, 0);
      return;
    }
    case 'Name': {
      const loc = ctx.findLocal(e.name);
      if (loc) {
        if (loc.box >= 0) emit(ctx, OP.BOXGET, dst, loc.box, 0);
        else emit(ctx, OP.MOVE, dst, loc.reg, 0);
      } else if (ctx.parent && tryUpval(ctx, e.name)) {
        emit(ctx, OP.GETUPVAL, dst, ctx.upvals.get(e.name), 0);
      } else {
        emit(ctx, OP.GETGLOBAL, dst, ctx.addK(e.name), 0);
      }
      return;
    }
    case 'Paren': {
      compileExprTrunc(ctx, e.e, dst);
      return;
    }
    case 'Index': {
      // Superinstruccion: t.a.b en una sola instruccion (el resultado intermedio nunca existe)
      if (e.key.t === 'Str' && e.obj.t === 'Index' && e.obj.key.t === 'Str') {
        const baseR = exprReg(ctx, e.obj.obj);
        emit(ctx, OP.GETTABLEK2, dst, baseR, ctx.addK(e.obj.key.v), ctx.addK(e.key.v));
        return;
      }
      const objR = exprReg(ctx, e.obj);
      if (e.key.t === 'Str') {
        emit(ctx, OP.GETTABLEK, dst, objR, ctx.addK(e.key.v), 0);
      } else {
        const kr = exprReg(ctx, e.key);
        emit(ctx, OP.GETTABLE, dst, objR, kr);
      }
      return;
    }
    case 'Call': return compileCallExpr(ctx, e, dst, 1);
    case 'Func': {
      const child = new FnCtx(ctx, e.isVararg);
      if (e._macroLevel) child._macroLevel = e._macroLevel;
      compileFuncBody(child, e);
      resolveGotos(child);
      ctx.protos.push(child);
      emit(ctx, OP.CLOSURE, dst, 0, 0);
      ctx.code[ctx.code.length - 1].pRef = child;
      return;
    }
    case 'Table': return compileTable(ctx, e, dst);
    case 'Un': {
      if (e.op === '-') {
        // constante negativa
        if (e.e.t === 'Num') { emit(ctx, OP.LOADK, dst, ctx.addK(-e.e.v), 0); return; }
      }
      const opn = e.op === 'not' ? OP.NOT : e.op === '-' ? OP.UNM : OP.LEN;
      emit(ctx, opn, dst, exprReg(ctx, e.e), 0);
      return;
    }
    case 'Bin': return compileBin(ctx, e, dst);
    default: throw new VantError('expresion no soportada: ' + e.t);
  }
}

// compila y trunca a un solo valor (para (f()) y posiciones de un valor)
function compileExprTrunc(ctx, e, dst) {
  if (e.t === 'Call') { compileCallExpr(ctx, e, dst, 1); return; }
  if (e.t === 'Vararg') { emit(ctx, OP.VARARG, dst, 1, 0); return; }
  compileExpr(ctx, e, dst);
}

// expresion en contexto que produce exactamente un valor
function compileExprSimple(ctx, e, dst) {
  compileExprTrunc(ctx, e, dst);
}

// registro que ya contiene el valor (local no encajonado) o un temp fresco
function exprReg(ctx, e) {
  if (e.t === 'Name') {
    const loc = ctx.findLocal(e.name);
    if (loc && loc.box < 0) return loc.reg;
  }
  const r = ctx.newReg();
  compileExprSimple(ctx, e, r);
  return r;
}

function compileBin(ctx, e, dst) {
  const op = e.op;
  if (op === 'and' || op === 'or') {
    // BUGFIX: si el operando derecho lee un local que vive en dst (no encajonado),
    // evaluar el izquierdo en un temporal. Si no, la evaluacion de e.l sobre dst
    // destruye el local que e.r necesita despues (ej: name = t[name] and name or k).
    let conflict = false;
    if (e.r.t === 'Name') {
      const rloc = ctx.findLocal(e.r.name);
      conflict = !!(rloc && rloc.box < 0 && rloc.reg === dst);
    }
    if (!conflict) {
      compileExprSimple(ctx, e.l, dst);
      // and: truthy -> evaluar dst ; or: falsy -> evaluar dst
      // TEST a c: skip next si truthy(R[a]) ~= (c==1)  => c=0 salta si truthy, c=1 salta si falsy
      emit(ctx, OP.TEST, dst, 0, op === 'and' ? 0 : 1);
      const jOver = emitJump(ctx);
      compileExprSimple(ctx, e.r, dst);
      patchJump(ctx, jOver, ctx.code.length);
      return;
    }
    const t = ctx.newReg();
    compileExprSimple(ctx, e.l, t);
    emit(ctx, OP.TEST, t, 0, op === 'and' ? 0 : 1);
    const jA = emitJump(ctx);
    compileExprSimple(ctx, e.r, dst);
    const jEnd = emitJump(ctx);
    patchJump(ctx, jA, ctx.code.length);
    emit(ctx, OP.MOVE, dst, t, 0);
    patchJump(ctx, jEnd, ctx.code.length);
    return;
  }
  if (['==','~=','<','>','<=','>=','!='].includes(op)) {
    const kcmp = { '==': OP.EQK, '~=': OP.EQK, '<': OP.LTK, '<=': OP.LEK };
    if (e.r.t === 'Num' && op in kcmp) {
      emit(ctx, kcmp[op], exprReg(ctx, e.l), ctx.addK(e.r.v), op === '~=' ? 0 : 1);
      const jEnd = emitJump(ctx);
      emit(ctx, OP.LOADBOOL, dst, 0, 0);
      const jTrue = emitJump(ctx);
      patchJump(ctx, jEnd, ctx.code.length);
      emit(ctx, OP.LOADBOOL, dst, 1, 0);
      patchJump(ctx, jTrue, ctx.code.length);
      return;
    }
    const l = exprReg(ctx, e.l);
    const r = exprReg(ctx, e.r);
    const cmpOp = op === '!=' ? OP.EQ : op === '~=' ? OP.EQ : op === '==' ? OP.EQ : op === '<' ? OP.LT : op === '>' ? OP.LT : op === '<=' ? OP.LE : OP.LE;
    // para > y >= invertimos operandos
    const A = (op === '>' || op === '>=') ? r : l;
    const B = (op === '>' || op === '>=') ? l : r;
    // EQ/LT/LE a b c: skip next si (R[a] op R[b]) ~= (c==1); para ~= invertimos c
    let wantTrue = 1;
    if (op === '~=') wantTrue = 0;
    emit(ctx, cmpOp, A, B, wantTrue);
    const jEnd = emitJump(ctx);
    // falso: llega aqui cuando la comparacion NO se cumple (c=1) o SI (c=0 para ~=)
    emit(ctx, OP.LOADBOOL, dst, 0, 0);
    const jTrue = emitJump(ctx);
    patchJump(ctx, jEnd, ctx.code.length);
    emit(ctx, OP.LOADBOOL, dst, 1, 0);
    patchJump(ctx, jTrue, ctx.code.length);
    return;
  }
  if (op === '..') {
    // concatenacion: bloque contiguo para los operandos (los temps van arriba)
    const flat = flattenConcat(e);
    const base = ctx.freeReg;
    ctx.bump(base + flat.length);
    for (let i = 0; i < flat.length; i++) compileExprSimple(ctx, flat[i], base + i);
    emit(ctx, OP.CONCAT, dst, base, base + flat.length - 1);
    return;
  }
    if (op === '//') {
    // division entera: floor(a/b) = (a - (a % b)) / b (el MOD del runtime es flooreado).
    // Antes se compilaba como division normal: 7//2 daba 3.5 (bug).
    const fl = exprReg(ctx, e.l);
    const fr = exprReg(ctx, e.r);
    const ft = ctx.newReg();
    emit(ctx, OP.MOD, ft, fl, fr);
    emit(ctx, OP.SUB, ft, fl, ft);
    emit(ctx, OP.DIV, dst, ft, fr);
    return;
  }
  const arithMap = { '+': OP.ADD, '-': OP.SUB, '*': OP.MUL, '/': OP.DIV, '%': OP.MOD, '^': OP.POW, '&': OP.BAND, '|': OP.BOR, '~': OP.BXOR, '<<': OP.SHL, '>>': OP.SHR };
  if (arithMap[op]) {
    const kmap = { '+': OP.ADDK, '-': OP.SUBK, '*': OP.MULK, '/': OP.DIVK, '%': OP.MODK, '^': OP.POWK };
    if (e.r.t === 'Num' && kmap[op]) {
      if (!noFuse() && tryFuseArith(ctx, e.l, kmap[op], e.r.v, dst)) return;
      emit(ctx, kmap[op], dst, exprReg(ctx, e.l), ctx.addK(e.r.v));
      return;
    }
    if (e.l.t === 'Num' && (op === '+' || op === '*')) {
      if (!noFuse() && tryFuseArith(ctx, e.r, kmap[op], e.l.v, dst)) return;
      emit(ctx, kmap[op], dst, exprReg(ctx, e.r), ctx.addK(e.l.v));
      return;
    }
    const l = exprReg(ctx, e.l);
    const r = exprReg(ctx, e.r);
    emit(ctx, arithMap[op], dst, l, r);
    return;
  }
  throw new VantError('operador no soportado: ' + op);
}

function flattenConcat(e) {
  if (e.t === 'Bin' && e.op === '..') return [...flattenConcat(e.l), ...flattenConcat(e.r)];
  return [e];
}

// ===================== llamadas, tablas y sentencias =====================

function compileCallExpr(ctx, e, dst, nres) {
  // los args DEBEN quedar contiguos despues del registro de la funcion:
  // se fuerza el bloque argBase..argBase+n-1 y los temporales van arriba
  let multi = false;
  if (e.method) {
    compileExprSimple(ctx, e.func, dst);
    const kidx = ctx.addK(e.method);
    const argBase = dst + 2;
    ctx.bump(argBase + e.args.length);
    for (let i = 0; i < e.args.length; i++) {
      const a = e.args[i];
      const r = argBase + i;
      const last = i === e.args.length - 1;
      if (last && (a.t === 'Call' || a.t === 'Vararg')) { compileExprMulti(ctx, a, r); multi = true; }
      else compileExprSimple(ctx, a, r);
    }
    // Superinstruccion obj:metodo(args...): SELF + CALL fundidos (solo resultado unico)
    if (!noFuse() && nres === 1 && !multi) {
      emit(ctx, OP.SELF_CALL, dst, dst, kidx, e.args.length + 2);
      return;
    }
    emit(ctx, OP.SELF, dst, dst, kidx);
    emit(ctx, OP.CALL, dst, multi ? 0 : e.args.length + 2, nres === 0 ? 0 : nres + 1);
    return;
  }
  // Superinstrucciones de llamada directa: GETGLOBAL + CALL y GETTABLEK + CALL () fundidas
  if (!noFuse() && nres === 1 && e.func.t === 'Name' && !ctx.findLocal(e.func.name) && !(ctx.parent && tryUpval(ctx, e.func.name))) {
    const kname = ctx.addK(e.func.name);
    const argBase = dst + 1;
    ctx.bump(argBase + e.args.length);
    for (let i = 0; i < e.args.length; i++) {
      const a = e.args[i];
      const r = argBase + i;
      const last = i === e.args.length - 1;
      if (last && (a.t === 'Call' || a.t === 'Vararg')) { compileExprMulti(ctx, a, r); multi = true; }
      else compileExprSimple(ctx, a, r);
    }
    if (!multi) {
      emit(ctx, OP.GETGLOBAL_CALL, dst, kname, 0, e.args.length + 1);
      return;
    }
    emit(ctx, OP.GETGLOBAL, dst, kname, 0);
    emit(ctx, OP.CALL, dst, 0, 2);
    return;
  }
  if (!noFuse() && nres === 1 && e.args.length === 0 && e.func.t === 'Index' && e.func.key.t === 'Str') {
    const objR = exprReg(ctx, e.func.obj);
    emit(ctx, OP.GETTABLEK_CALL, dst, objR, ctx.addK(e.func.key.v), 1);
    return;
  }
  compileExprSimple(ctx, e.func, dst);
  const argBase = dst + 1;
  ctx.bump(argBase + e.args.length);
  for (let i = 0; i < e.args.length; i++) {
    const a = e.args[i];
    const r = argBase + i;
    const last = i === e.args.length - 1;
    if (last && (a.t === 'Call' || a.t === 'Vararg')) { compileExprMulti(ctx, a, r); multi = true; }
    else compileExprSimple(ctx, a, r);
  }
  emit(ctx, OP.CALL, dst, multi ? 0 : e.args.length + 1, nres === 0 ? 0 : nres + 1);
}

// compila la lista de argumentos en regs consecutivos desde base; deja freeReg al final
function compileArgs(ctx, args, base) {
  ctx.freeReg = Math.max(ctx.freeReg, base);
  let multi = false;
  for (let i = 0; i < args.length; i++) {
    const a = args[i];
    const last = i === args.length - 1;
    const r = ctx.newReg();
    if (last && (a.t === 'Call' || a.t === 'Vararg')) {
      compileExprMulti(ctx, a, r);
      multi = true;
    } else {
      compileExprSimple(ctx, a, r);
    }
  }
  return { multi };
}

// expresion que puede devolver multiples valores, colocada a partir de r
function compileExprMulti(ctx, e, r) {
  if (e.t === 'Call') { compileCallExpr(ctx, e, r, 0); return; }
  if (e.t === 'Vararg') { emit(ctx, OP.VARARG, r, 0, 0); return; }
  compileExpr(ctx, e, r);
}

function compileTable(ctx, e, dst) {
  emit(ctx, OP.NEWTABLE, dst, 0, 0);
  const arr = [];
  const keyed = [];
  for (const en of e.entries) {
    if (!en.k) arr.push(en.v);
    else keyed.push(en);
  }
  // SETLIST por tandas de 50
  const B = 50;
  let idx = 0;
  while (idx < arr.length) {
    const batch = Math.min(B, arr.length - idx);
    const lastBatch = idx + batch >= arr.length;
    let multiLast = false;
    const base = dst + 1;
    ctx.bump(base + batch);
    for (let j = 0; j < batch; j++) {
      const item = arr[idx + j];
      if (lastBatch && j === batch - 1 && (item.t === 'Call' || item.t === 'Vararg')) { compileExprMulti(ctx, item, base + j); multiLast = true; }
      else compileExprSimple(ctx, item, base + j);
    }
    emit(ctx, OP.SETLIST, dst, multiLast ? 0 : batch, idx + 1);
    idx += batch;
  }
  ctx.bump(dst + 1);
  for (const en of keyed) {
    const kr = ctx.newReg();
    compileExprSimple(ctx, en.k, kr);
    const vr = ctx.newReg();
    compileExprSimple(ctx, en.v, vr);
    emit(ctx, OP.SETTABLE, dst, kr, vr);
  }
}

// ---------- referencias de asignacion ----------
// devuelve {kind:'local', loc} | {kind:'global', name} | {kind:'index', objReg, keyReg|kidx, isK}
function compileRef(ctx, e) {
  if (e.t === 'Name') {
    const loc = ctx.findLocal(e.name);
    if (loc) return { kind: 'local', loc };
    if (ctx.parent && tryUpval(ctx, e.name)) return { kind: 'upval', u: ctx.upvals.get(e.name) };
    return { kind: 'global', name: e.name };
  }
  if (e.t === 'Index') {
    const objR = ctx.newReg();
    compileExprSimple(ctx, e.obj, objR);
    if (e.key.t === 'Str') return { kind: 'index', objR, kidx: ctx.addK(e.key.v), isK: true };
    const keyR = ctx.newReg();
    compileExprSimple(ctx, e.key, keyR);
    return { kind: 'index', objR, keyR, isK: false };
  }
  throw new VantError('referencia invalida: ' + e.t);
}

function readRef(ctx, ref, dst) {
  if (ref.kind === 'local') {
    if (ref.loc.box >= 0) emit(ctx, OP.BOXGET, dst, ref.loc.box, 0);
    else emit(ctx, OP.MOVE, dst, ref.loc.reg, 0);
  } else if (ref.kind === 'upval') emit(ctx, OP.GETUPVAL, dst, ref.u, 0);
  else if (ref.kind === 'global') emit(ctx, OP.GETGLOBAL, dst, ctx.addK(ref.name), 0);
  else if (ref.kind === 'index') {
    if (ref.isK) emit(ctx, OP.GETTABLEK, dst, ref.objR, ref.kidx, 0);
    else emit(ctx, OP.GETTABLE, dst, ref.objR, ref.keyR, 0);
  }
}

function writeRef(ctx, ref, srcReg) {
  if (ref.kind === 'local') {
    if (ref.loc.box >= 0) emit(ctx, OP.BOXSET, ref.loc.box, srcReg, 0);
    else emit(ctx, OP.MOVE, ref.loc.reg, srcReg, 0);
  } else if (ref.kind === 'upval') emit(ctx, OP.SETUPVAL, srcReg, ref.u, 0);
  else if (ref.kind === 'global') emit(ctx, OP.SETGLOBAL, srcReg, ctx.addK(ref.name), 0);
  else if (ref.kind === 'index') {
    if (ref.isK) emit(ctx, OP.SETTABLEK, ref.objR, ref.kidx, srcReg);
    else emit(ctx, OP.SETTABLE, ref.objR, ref.keyR, srcReg);
  }
}

// compiles a block; endTargetInfo: {loopCtx} para break/continue
function compileBlock(ctx, stats, loop) {
  beginScope(ctx);
  for (const st of stats) compileStat(ctx, st, loop);
  endScope(ctx);
}

function compileFuncBody(child, e) {
  const cap = e._capNames || new Set();
  child.capturedNames = cap;
  child.params = e.params.slice();
  for (const p of e.params) {
    if (cap.has(p)) child.declareLocalBoxed(p);
    else child.declareLocal(p);
  }
  // prologo: si un param va en caja, BOXNEW lo saca de su reg (R[pi] ya trae el arg)
  for (const loc of child.locals) {
    if (loc.box >= 0) emit(child, OP.BOXNEW, loc.box, loc.reg, 0);
  }
  compileBlock(child, e.body, null);
  emit(child, OP.RETURN, 0, 1, 0);
  finishFrame(child);
}

function compileStat(ctx, st, loop) {
  const sc0 = ctx.scopes[ctx.scopes.length - 1];
  const floor = sc0 ? sc0.regBase : 0;
  compileStatInner(ctx, st, loop);
  let hi = floor;
  for (const l of ctx.locals) if (l.reg + 1 > hi) hi = l.reg + 1;
  ctx.freeReg = Math.max(ctx.freeReg, hi);
  if (ctx.freeReg > (ctx.maxReg || 0)) ctx.maxReg = ctx.freeReg;
}

function compileStatInner(ctx, st, loop) {
  switch (st.t) {
    case 'Local': {
      const n = st.names.length;
      const decls = [];
      for (const nm of st.names) {
        const d = (ctx.capturedNames && ctx.capturedNames.has(nm)) ? ctx.declareLocalBoxed(nm) : ctx.declareLocal(nm);
        decls.push(d);
      }
      // pre-nil de todos los targets (evita valores viejos cuando sobran)
      emit(ctx, OP.LOADNIL, decls[0].reg, n - 1, 0);
      for (const d of decls) if (d.box >= 0) emit(ctx, OP.BOXNEW, d.box, d.reg, 0);
      if (st.exprs.length === 0) {
        // nada mas
      } else {
        for (let i = 0; i < st.exprs.length; i++) {
          const ex = st.exprs[i];
          const target = i < n ? decls[i].reg : ctx.newReg();
          const last = i === st.exprs.length - 1;
          if (last && (ex.t === 'Call' || ex.t === 'Vararg')) {
            // pedir exactamente los resultados que faltan: con multiret los args
            // pisan los registros de los targets sobrantes y quedan con basura
            if (ex.t === 'Call') compileCallExpr(ctx, ex, target, i < n ? n - i : 1);
            else emit(ctx, OP.VARARG, target, i < n ? n - i : 1, 0);
          } else {
            compileExprSimple(ctx, ex, target);
          }
        }
        for (const d of decls) {
          if (d.box >= 0) emit(ctx, OP.BOXSET, d.box, d.reg, 0);
        }
      }
      break;
    }
    case 'LocalFunc': {
      const d = (ctx.capturedNames && ctx.capturedNames.has(st.name)) ? ctx.declareLocalBoxed(st.name) : ctx.declareLocal(st.name);
      if (d.box >= 0) {
        emit(ctx, OP.LOADNIL, d.reg, 0, 0);
        emit(ctx, OP.BOXNEW, d.box, d.reg, 0);
        compileExprSimple(ctx, st.fn, d.reg);
        emit(ctx, OP.BOXSET, d.box, d.reg, 0);
      } else {
        compileExprSimple(ctx, st.fn, d.reg);
      }
      break;
    }
    case 'ExprStat': {
      compileCallExpr(ctx, st.expr, ctx.newReg(), 0);
      break;
    }
    case 'Assign': {
      // 1) referencias
      const refs = st.targets.map(tg => compileRef(ctx, tg));
      // 1b) en sitio: un destino local simple y una expresion aritmetica/unaria
      //     se computan directo en el registro del destino (sin temp ni MOVE final)
      if (st.targets.length === 1 && st.exprs.length === 1 &&
          refs[0].kind === 'local' && refs[0].loc.box < 0 &&
          (st.exprs[0].t === 'Bin' || st.exprs[0].t === 'Un')) {
        compileExprSimple(ctx, st.exprs[0], refs[0].loc.reg);
        break;
      }
      // 2) RHS en regs frescos consecutivos
      const rhsBase = ctx.freeReg;
      const nT = st.targets.length;
      for (let i = 0; i < st.exprs.length; i++) {
        const ex = st.exprs[i];
        const r = rhsBase + i;
        ctx.bump(rhsBase + i + 1);
        const last = i === st.exprs.length - 1;
        if (last && (ex.t === 'Call' || ex.t === 'Vararg')) {
          if (ex.t === 'Call') compileCallExpr(ctx, ex, r, i < nT ? nT - i : 1);
          else emit(ctx, OP.VARARG, r, i < nT ? nT - i : 1, 0);
        } else compileExprSimple(ctx, ex, r);
      }
      // 3) asignar; sobrantes a nil
      for (let i = 0; i < nT; i++) {
        const src = rhsBase + i;
        if (i >= st.exprs.length) {
          const t = ctx.newReg(); emit(ctx, OP.LOADNIL, t, 0, 0);
          writeRef(ctx, refs[i], t);
        } else writeRef(ctx, refs[i], src);
      }
      break;
    }
    case 'CompAssign': {
      const ref = compileRef(ctx, st.target);
      // valor actual
      const cur = ctx.newReg();
      readRef(ctx, ref, cur);
      // valor nuevo
      const val = ctx.newReg();
      compileExprSimple(ctx, st.expr, val);
      const map = { '+': OP.ADD, '-': OP.SUB, '*': OP.MUL, '/': OP.DIV, '%': OP.MOD, '^': OP.POW, '..': OP.CONCAT };
      if (st.op === '..') {
        emit(ctx, OP.CONCAT, cur, cur, val);
      } else if (st.op === '//') {
        const ft = ctx.newReg();
        emit(ctx, OP.MOD, ft, cur, val);
        emit(ctx, OP.SUB, ft, cur, ft);
        emit(ctx, OP.DIV, cur, ft, val);
      } else if (st.op in map) {
        emit(ctx, map[st.op], cur, cur, val);
      } else throw new VantError('operador compuesto no soportado: ' + st.op);
      writeRef(ctx, ref, cur);
      break;
    }
    case 'If': {
      const endJumps = [];
      for (let i = 0; i < st.clauses.length; i++) {
        const cl = st.clauses[i];
        const t = ctx.newReg();
        compileExprSimple(ctx, cl.cond, t);
        emit(ctx, OP.TEST, t, 0, 0); // truthy: salta el JMP siguiente
        const jElse = emitJump(ctx);
        compileBlock(ctx, cl.body, loop);
        if (i < st.clauses.length - 1 || st.orelse) endJumps.push(emitJump(ctx));
        patchJump(ctx, jElse, ctx.code.length);
      }
      if (st.orelse) compileBlock(ctx, st.orelse, loop);
      patchList(ctx, endJumps, ctx.code.length);
      break;
    }
    case 'While': {
      const condPc = ctx.code.length;
      const t = ctx.newReg();
      compileExprSimple(ctx, st.cond, t);
      emit(ctx, OP.TEST, t, 0, 0);
      const jEnd = emitJump(ctx);
      const sub = { breaks: [], continues: [], loopContinue: condPc };
      compileBlock(ctx, st.body, sub);
      const jBack = emitJump(ctx);
      patchJump(ctx, jBack, condPc);
      const endPc = ctx.code.length;
      patchJump(ctx, jEnd, endPc);
      patchList(ctx, sub.breaks, endPc);
      break;
    }
    case 'Repeat': {
      // cuerpo y cond comparten ambito de locales (semantica Lua)
      beginScope(ctx);
      const bodyPc = ctx.code.length;
      const sub = { breaks: [], continues: [], deferredContinue: true };
      for (const s2 of st.body) compileStat(ctx, s2, sub);
      // cond ve los locales del cuerpo
      const condPc = ctx.code.length;
      const t = ctx.newReg();
      compileExprSimple(ctx, st.cond, t);
      emit(ctx, OP.TEST, t, 0, 0); // truthy: salta el JMP (sale del bucle)
      const jLoop = emitJump(ctx);
      patchJump(ctx, jLoop, bodyPc);
      patchList(ctx, sub.continues, condPc);
      const endPc = ctx.code.length;
      patchList(ctx, sub.breaks, endPc);
      ctx.locals.length = ctx.scopes[ctx.scopes.length - 1].base;
      ctx.freeReg = ctx.scopes[ctx.scopes.length - 1].regBase;
      ctx.scopes.pop();
      break;
    }
    case 'NumFor': {
      // Los slots del header de un for numerico DEBEN ser consecutivos: el handler VM
      // lee R[a]=inicio, R[a+1]=limite, R[a+2]=paso y escribe la variable en R[a+3].
      // compileExprSimple deja temporales por encima del destino; liberarlos aqui
      // (si no, el paso cae en a+3 y la variable en a+4 y el cuerpo lee nil).
      const rFrom = ctx.newReg();
      compileExprSimple(ctx, st.from, rFrom);
      ctx.freeReg = rFrom + 1;
      const rTo = ctx.newReg();
      compileExprSimple(ctx, st.to, rTo);
      ctx.freeReg = rTo + 1;
      const rStep = ctx.newReg();
      if (st.step) compileExprSimple(ctx, st.step, rStep);
      else emit(ctx, OP.LOADK, rStep, ctx.addK(1), 0);
      ctx.freeReg = rStep + 1;
      const rVar = ctx.newReg();
      beginScope(ctx);
      emit(ctx, OP.FORPREP, rFrom, 0, 0);
      const prepIdx = ctx.code.length - 1;
      const bodyPc = ctx.code.length;
      const cap = ctx.capturedNames && ctx.capturedNames.has(st.name);
      if (cap) {
        const box = ctx.nboxes++;
        emit(ctx, OP.BOXNEW, box, rVar, 0);
        ctx.locals.push({ name: st.name, reg: rVar, box, from: 'for' });
      } else {
        ctx.locals.push({ name: st.name, reg: rVar, box: -1, from: 'for' });
      }
      const sub = { breaks: [], continues: [], deferredContinue: true };
      for (const s2 of st.body) compileStat(ctx, s2, sub);
      ctx.locals.length = ctx.locals.length - 1;
      const flPc = ctx.code.length;
      emit(ctx, OP.FORLOOP, rFrom, bodyPc - (flPc + 1), 0);
      patchJump(ctx, prepIdx, flPc);
      patchList(ctx, sub.continues, flPc);
      const endPc = ctx.code.length;
      patchList(ctx, sub.breaks, endPc);
      endScope(ctx);
      break;
    }
    case 'GenFor': {
      const n = st.names.length;
      const rF = ctx.newReg();
      ctx.bump(rF + 3);
      // f, s, ctrl: ajustar explist a exactamente 3 valores
      const ne = st.exprs.length;
      for (let i = 0; i < ne && i < 3; i++) {
        const ex = st.exprs[i];
        const last = i === ne - 1;
        if (last && ex.t === 'Call') {
          compileCallExpr(ctx, ex, rF + i, Math.max(1, 3 - i));
        } else if (last && ex.t === 'Vararg') {
          emit(ctx, OP.VARARG, rF + i, Math.max(1, 3 - i), 0);
        } else {
          compileExprSimple(ctx, ex, rF + i);
        }
      }
      // rellenar huecos de f/s/ctrl (solo si el ultimo no es multi)
      const lastE = ne > 0 ? st.exprs[ne - 1] : null;
      const lastMulti = lastE && (lastE.t === 'Call' || lastE.t === 'Vararg');
      if (ne === 0) emit(ctx, OP.LOADNIL, rF, 2, 0);
      else if (!lastMulti && ne < 3) emit(ctx, OP.LOADNIL, rF + ne, 2 - ne, 0);
      // vars visibles
      beginScope(ctx);
      emit(ctx, OP.LOADNIL, rF + 3, n - 1, 0);
      const decls = [];
      for (const nm of st.names) {
        if (ctx.capturedNames && ctx.capturedNames.has(nm)) {
          const box = ctx.nboxes++;
          decls.push({ name: nm, reg: rF + 2 + decls.length, box, from: 'genfor' });
        } else {
          decls.push({ name: nm, reg: rF + 2 + decls.length, box: -1, from: 'genfor' });
        }
      }
      for (const d of decls) ctx.locals.push(d);
      // las variables del for viven en rF+2..rF+1+n: los temporales del cuerpo
      // deben empezar ENCIMA de ellas o las pisan (ej: print pisaba la 2a var)
      ctx.bump(rF + 2 + n);
      const tcallPc = ctx.code.length;
      emit(ctx, OP.TFORCALL, rF, n, 0);
      const tloopIdx = ctx.code.length;
      emit(ctx, OP.TFORLOOP, rF, 0, 0);
      const jEnd = emitJump(ctx); // cae aqui cuando el iterador se agota
      const bodyPc = ctx.code.length;
      ctx.code[tloopIdx].b = bodyPc - (tloopIdx + 1);
      for (const d of decls) if (d.box >= 0) emit(ctx, OP.BOXNEW, d.box, d.reg, 0);
      const sub = { breaks: [], continues: [], deferredContinue: true };
      for (const s2 of st.body) compileStat(ctx, s2, sub);
      ctx.locals.length = ctx.locals.length - n;
      const jBack = emitJump(ctx);
      patchJump(ctx, jBack, tcallPc);
      const endPc = ctx.code.length;
      patchJump(ctx, jEnd, endPc);
      patchList(ctx, sub.continues, tcallPc);
      patchList(ctx, sub.breaks, endPc);
      endScope(ctx);
      break;
    }
    case 'Do': {
      compileBlock(ctx, st.body, loop);
      break;
    }
    case 'Label': {
      if (!ctx.labels.has(st.name)) ctx.labels.set(st.name, ctx.code.length);
      break;
    }
    case 'Goto': {
      ctx.gotos.push({ pc: emitJump(ctx), label: st.label });
      break;
    }
    case 'Break': {
      if (!loop) throw new VantError('break fuera de bucle');
      loop.breaks.push(emitJump(ctx));
      break;
    }
    case 'Continue': {
      if (!loop) throw new VantError('continue fuera de bucle');
      if (loop.deferredContinue) loop.continues.push(emitJump(ctx));
      else emit(ctx, OP.JMP, 0, loop.loopContinue - (ctx.code.length + 1), 0);
      break;
    }
    case 'Return': {
      const n = st.exprs.length;
      if (n === 0) { emit(ctx, OP.RETURN, 0, 1, 0); break; }
      const base = ctx.newReg();
      for (let i = 0; i < n; i++) {
        const ex = st.exprs[i];
        const r = base + i;
        ctx.bump(base + i + 1);
        const last = i === n - 1;
        if (last && (ex.t === 'Call' || ex.t === 'Vararg')) {
          if (ex.t === 'Call') compileCallExpr(ctx, ex, r, 0);
          else emit(ctx, OP.VARARG, r, 0, 0);
          emit(ctx, OP.RETURN, base, 0, 0);
        } else {
          compileExprSimple(ctx, ex, r);
          if (last) emit(ctx, OP.RETURN, base, n + 1, 0);
        }
      }
      break;
    }
    case 'FuncStat': {
      const { parts, method } = st.target;
      const key = method || parts[parts.length - 1];
      const chain = method ? parts : parts.slice(0, -1);
      const r = ctx.newReg();
      if (chain.length === 0) {
        const loc = ctx.findLocal(key);
        compileExprSimple(ctx, st.fn, r);
        if (loc) {
          if (loc.box >= 0) emit(ctx, OP.BOXSET, loc.box, r, 0);
          else emit(ctx, OP.MOVE, loc.reg, r, 0);
        } else {
          emit(ctx, OP.SETGLOBAL, r, ctx.addK(key), 0);
        }
      } else {
        const first = chain[0];
        const loc = ctx.findLocal(first);
        let objReg = ctx.newReg();
        if (loc) {
          if (loc.box >= 0) emit(ctx, OP.BOXGET, objReg, loc.box, 0);
          else emit(ctx, OP.MOVE, objReg, loc.reg, 0);
        } else {
          emit(ctx, OP.GETGLOBAL, objReg, ctx.addK(first), 0);
        }
        for (let i = 1; i < chain.length; i++) {
          const nr = ctx.newReg();
          emit(ctx, OP.GETTABLEK, nr, objReg, ctx.addK(chain[i]), 0);
          objReg = nr;
        }
        compileExprSimple(ctx, st.fn, r);
        emit(ctx, OP.SETTABLEK, objReg, ctx.addK(key), r);
      }
      break;
    }
    default:
      throw new VantError('sentencia no soportada: ' + st.t);
  }
}

// ===================== serializacion del bytecode =====================
// Formato: bytes con varints LEB128. Numeros constantes como cadenas decimales (exactos en doubles).
class ByteWriter {
  constructor() { this.bytes = []; }
  u8(v) { this.bytes.push(v & 255); }
  uv(v) {
    v = Math.floor(v);
    if (v < 0) throw new VantError('varint negativo');
    while (true) {
      if (v < 128) { this.bytes.push(v); return; }
      this.bytes.push((v % 128) + 128);
      v = Math.floor(v / 128);
    }
  }
  sv(v) { // zigzag
    if (v >= 0) this.uv(v * 2);
    else this.uv(-v * 2 - 1);
  }
  str(s) {
    const b = utf8Bytes(s);
    const len = b.length;
    this.uv(len);
    for (let i = 0; i < len; i++) this.bytes.push(b.charCodeAt(i) & 255);
  }
  toStr() { return this.bytes.map(b => String.fromCharCode(b)).join(''); }
}

// Un string de JS (UTF-16, con pares sustitutos para emoji) se guarda como bytes
// UTF-8: Lua trata las cadenas como bytes y el runtime las reconstruye byte a byte.
function utf8Bytes(s) {
  let out = '';
  for (let i = 0; i < s.length; i++) {
    const c = s.charCodeAt(i);
    if (c >= 0xD800 && c <= 0xDBFF && i + 1 < s.length) {
      const c2 = s.charCodeAt(i + 1);
      if (c2 >= 0xDC00 && c2 <= 0xDFFF) {
        const cp = 0x10000 + ((c - 0xD800) << 10) + (c2 - 0xDC00);
        out += String.fromCharCode(0xF0 | (cp >> 18), 0x80 | ((cp >> 12) & 63), 0x80 | ((cp >> 6) & 63), 0x80 | (cp & 63));
        i++;
        continue;
      }
    }
    if (c < 0x100) { out += s[i]; continue; } // ya es byte (escapes \x, \ddd, \u y tokens ya en bytes)
    if (c < 0x800) out += String.fromCharCode(0xC0 | (c >> 6), 0x80 | (c & 63));
    else if (c < 0x10000) out += String.fromCharCode(0xE0 | (c >> 12), 0x80 | ((c >> 6) & 63), 0x80 | (c & 63));
    else out += String.fromCharCode(0xF0 | (c >> 18), 0x80 | ((c >> 12) & 63), 0x80 | ((c >> 6) & 63), 0x80 | (c & 63));
  }
  return out;
}

// v5: ops cuyo operando c/b/d es indice de constante (para la permutacion por proto)
const K_OPS_C = new Set([OP.ADDK, OP.SUBK, OP.MULK, OP.DIVK, OP.MODK, OP.POWK, OP.GETTABLEK, OP.SELF,
  OP.GETTABLEK2, OP.GETTABLEK_CALL, OP.SELF_CALL,
  OP.MULK_ADDK, OP.MULK_SUBK, OP.MULK_MULK, OP.MULK_DIVK,
  OP.ADDK_ADDK, OP.ADDK_SUBK, OP.ADDK_MULK, OP.ADDK_DIVK,
  OP.SUBK_ADDK, OP.SUBK_SUBK, OP.SUBK_MULK, OP.SUBK_DIVK,
  OP.DIVK_ADDK, OP.DIVK_SUBK, OP.DIVK_MULK, OP.DIVK_DIVK]);
const K_OPS_B = new Set([OP.LOADK, OP.GETGLOBAL, OP.SETGLOBAL, OP.SETTABLEK, OP.EQK, OP.LTK, OP.LEK, OP.GETGLOBAL_CALL]);
const K_OPS_D = new Set([OP.GETTABLEK2,
  OP.MULK_ADDK, OP.MULK_SUBK, OP.MULK_MULK, OP.MULK_DIVK,
  OP.ADDK_ADDK, OP.ADDK_SUBK, OP.ADDK_MULK, OP.ADDK_DIVK,
  OP.SUBK_ADDK, OP.SUBK_SUBK, OP.SUBK_MULK, OP.SUBK_DIVK,
  OP.DIVK_ADDK, OP.DIVK_SUBK, OP.DIVK_MULK, OP.DIVK_DIVK]);
const JUMP_OPS = new Set([OP.JMP, OP.FORPREP, OP.FORLOOP, OP.TFORLOOP]);
// v5: clave de saltos computados (suma modular global por build) y clave de orden de segmentos
export function jumpKey(seed) {
  let s = seed % 2147483647;
  if (s <= 0) s += 2147483646;
  s = s * 16807 % 2147483647;
  return s % 16777213 + 1;
}
function segKey(sr, pid, s) {
  let s0 = (sr + pid * 1000003 + s * 7919 + 7 * 104729) % 2147483647;
  if (s0 <= 0) s0 += 2147483646;
  return s0 * 16807 % 2147483647;
}
const SEG_MIN = 100;
function serializeProto(w, fn, ops, opts = {}) {
  w.u8(fn.isVararg ? 1 : 0);
  w.uv(fn.params ? fn.params.length : 0);
  w.uv(fn.nr);
  w.uv(fn.nboxes);
  w.uv(fn.upvalList.length);
  for (const u of fn.upvalList) { w.u8(u.kind); w.uv(u.idx); }
  const cf = constFlag(fn, opts);
  w.u8(cf);
  w.uv(fn.k.length);
  for (let ki = 0; ki < fn.k.length; ki++) {
    const kv = fn.k[ki];
    if (typeof kv === 'number') { w.u8(1); w.str(cf & 2 ? encConst(fmtNum(kv), opts.seed, fn.pid, ki + 1) : fmtNum(kv)); }
    else if (typeof kv === 'string') { w.u8(2); w.str(cf & 1 ? encConst(kv, opts.seed, fn.pid, ki + 1) : kv); }
    else if (typeof kv === 'boolean') { w.u8(3); w.u8(kv ? 1 : 0); }
    else { w.u8(0); }
  }
  const JUMPS = new Set([OP.JMP, OP.FORPREP, OP.FORLOOP, OP.TFORLOOP]);
  const v4 = !!opts.phases;
  const v5 = !!opts.v5 && v4;
  const opMaskOn = !!opts.opMask;
  const PH = opts.PH || 0;
  const sr = opts.sr || 0;
  // CBC del stream (v8): cada opcode serializado se encadena con el estado acumulado
  // h = h*31 + vs. Un byte alterado ya no corrompe solo su instruccion: corrompe TODA la
  // cola del stream del proto, y el chequeo de fases (segHashes sobre vo) cae en cadena.
  // El runtime invierte la cadena en orden de almacenamiento con el mismo estado.
  const cbcOn = !!opts.cbc && v4;
  const NSUP = ops.length - OP0_COUNT;
  if (cbcOn && OP0_COUNT + NSUP > 127) throw new Error('cbc: rango de opcodes excede u8');
  let chain = 0;
  if (cbcOn) {
    chain = (sr + (fn.pid || 1) * 1000003) % 2147483647;
    if (chain <= 0) chain += 2147483646;
    chain = chain * 16807 % 2147483647;
  }
  const jx = opts.jx || 0;
  const nk = fn.k.length;
  const npr = fn.protos.length;
  let kcA = 0, kcB = 0;
  if (v5 && nk > 1) { const kk = phaseKeys(sr, fn.pid, 0, 3, nk); kcA = kk[0]; kcB = kk[1]; }
  let kpA = 0, kpB = 0;
  if (v5 && npr > 1) { const kp = phaseKeys(sr, fn.pid, 0, 5, npr); kpA = kp[0]; kpB = kp[1]; }
  let childIdx = null;
  if (v5 && npr > 1) { childIdx = new Map(); fn.protos.forEach((c, i) => childIdx.set(c.pid, i)); }
  // v5: saltos computados (pc guardado con suma modular por build), indireccion total
  // (indices de constantes y de protos permutados con afin por proto) y troceo en protos
  // (codigo partido en segmentos guardados como protos falsos, reensamblado al cargar).
  const segHashes = v4 ? new Array(Math.max(1, Math.ceil(fn.code.length / PH))).fill(0) : null;
  const wIns = (ins, ii) => {
    if (opts._freq) opts._freq[ins.o] = (opts._freq[ins.o] || 0) + 1;
    if (v4) {
      const ph = Math.floor(ii / PH) + 1;
      if (ph !== curP) { curP = ph; const kk = phaseKeys((sr + (phc[ph] || 0)) % 2147483647, fn.pid, ph, 1, OP0_COUNT); pA = kk[0]; pB = kk[1]; const kk2 = process.env.VANTOBF_KRPH1 === '1' ? phaseKeys(sr, fn.pid, 1, 21, nk) : phaseKeys((sr + (phc[ph] || 0)) % 2147483647, fn.pid, ph, 21, nk); rA = kk2[0]; rB = kk2[1]; }
      const ro = ops[ins.o];
      const vo = ro >= OP0_COUNT ? ro : ((ro * pA + pB) % OP0_COUNT + OP0_COUNT) % OP0_COUNT;
      if (cbcOn) {
        const vs = ro >= OP0_COUNT ? OP0_COUNT + ((ro - OP0_COUNT + chain) % NSUP) : (vo + chain) % OP0_COUNT;
        chain = (chain * 31 + vs) % 2147483647;
        w.uv(vs);
      } else {
        w.uv(vo);
      }
    } else {
      w.uv(ops[ins.o]);
    }
    const mk = (v) => (v <= 256 ? (v * pA + ((pB + 111) % 257)) % 257 : v);
    const wA = () => w.uv(opMaskOn ? mk(ins.a || 0) : (ins.a || 0));
    let b = ins.b === undefined ? 0 : ins.b;
    if (v5) {
      if (ins.o === OP.CLOSURE && npr > 1) { const ci = childIdx.get(b); b = (ci * kpA + kpB) % npr + 1; }
      else if (K_OPS_B.has(ins.o) && nk > 1) { b = (b * kcA + kcB) % nk; if (process.env.VANTOBF_NOKR !== '1') b = (b * rA + rB) % nk; }
    }
    const wB = () => {
      if (opMaskOn && !JUMPS.has(ins.o) && !K_OPS_B.has(ins.o)) b = mk(b);
      if (v5) {
        if (JUMPS.has(ins.o)) w.sv((((ii + 1) + 1 + b) + jx) % 16777216);
        else w.sv(b);
      } else if (v4) {
        // v4: b siempre en zigzag; los saltos van ya resueltos a pc absoluto
        if (JUMPS.has(ins.o)) w.sv((ii + 1) + 1 + b);
        else w.sv(b);
      } else if (JUMPS.has(ins.o)) w.sv(b);
      else w.uv(b);
    };
    let c = ins.c === undefined ? 0 : ins.c;
    if (v5 && K_OPS_C.has(ins.o) && nk > 1) { c = (c * kcA + kcB) % nk; if (process.env.VANTOBF_NOKR !== '1') c = (c * rA + rB) % nk; }
    const wC = () => { if (opMaskOn && !K_OPS_C.has(ins.o)) c = mk(c); w.uv(c); };
    // v6: cada build escribe los operandos en SU orden (el runtime lee en el mismo)
    const WF = [wA, wB, wC];
    if (opts.fieldPerm) { for (const fi of opts.fieldPerm) WF[fi](); }
    else { wA(); wB(); wC(); }
    if (ins.o >= OP0_COUNT) {
      let d = ins.d === undefined ? 0 : ins.d;
      if (v5 && K_OPS_D.has(ins.o) && nk > 1) { d = (d * kcA + kcB) % nk; if (process.env.VANTOBF_NOKR !== '1') d = (d * rA + rB) % nk; }
      w.uv(opMaskOn && !K_OPS_D.has(ins.o) ? mk(d) : d);
    }
  };
  let curP = -1, pA = 0, pB = 0, rA = 1, rB = 0;
  const ncTotal = fn.code.length;
  // claves en cadena: la clave de la fase p se deriva del checksum del texto plano de las fases 1..p-1,
  // igual que _mkph en el runtime (sin ejecutar las fases anteriores no hay clave para la siguiente)
  const phc = [0];
  if (v4) {
    const nphW = Math.max(1, Math.ceil(ncTotal / PH));
    let csum = 0;
    for (let p = 1; p <= nphW; p++) {
      phc[p] = csum;
      const lo = (p - 1) * PH, hi = Math.min(p * PH, ncTotal);
      for (let ii = lo; ii < hi; ii++) csum = (csum * 31 + ops[fn.code[ii].o]) % 2147483647;
    }
  }
  w.uv(ncTotal);
  if (v4) w.uv(Math.max(1, Math.ceil(ncTotal / PH)));
  if (v5) w.u8(ncTotal >= SEG_MIN && process.env.VANTOBF_NOSEG !== '1' ? 1 : 0);
  if (v5 && ncTotal >= SEG_MIN && process.env.VANTOBF_NOSEG !== '1') {
    const SEG = 60 + (sr % 121);
    const nseg = Math.ceil(ncTotal / SEG);
    const order = [];
    for (let s = 1; s <= nseg; s++) order.push({ s, k: segKey(sr, fn.pid, s) });
    order.sort((x, y) => x.k - y.k || x.s - y.s);
    w.uv(nseg);
    for (const it of order) {
      const from = (it.s - 1) * SEG, to = Math.min(ncTotal, it.s * SEG);
      // cabecera falsa de proto del segmento: nv=0, np=indice original del segmento, resto cero
      w.u8(0); w.uv(it.s); w.uv(0); w.uv(0); w.uv(0); w.u8(0); w.uv(0);
      w.uv(to - from);
      for (let ii = from; ii < to; ii++) wIns(fn.code[ii], ii);
      w.uv(0);
    }
  } else {
    for (let ii = 0; ii < ncTotal; ii++) wIns(fn.code[ii], ii);
  }
  // saltos: b puede ser negativo -> usar sv en ops de salto
  // re-escribimos: guardamos con sv para ops de salto
  if (v4 && segHashes) {
    // el hash por fase debe acumular en ORDEN DE PC: con segmentos el orden de escritura
    // va revuelto por segKey, y el runtime compara contra el reensamblado en orden de pc
    for (let ii = 0; ii < ncTotal; ii++) {
      const ph = Math.floor(ii / PH) + 1;
      const kk = phaseKeys((sr + (phc[ph] || 0)) % 2147483647, fn.pid, ph, 1, OP0_COUNT);
      const ro = ops[fn.code[ii].o];
      const vo = ro >= OP0_COUNT ? ro : ((ro * kk[0] + kk[1]) % OP0_COUNT + OP0_COUNT) % OP0_COUNT;
      segHashes[ph - 1] = (segHashes[ph - 1] * 31 + vo) % 2147483647;
    }
  }
  if (v4) for (let q = 0; q < segHashes.length; q++) w.uv(segHashes[q]);
  w.uv(fn.protos.length);
  for (const c of fn.protos) serializeProto(w, c, ops, opts);
}

// Nivel de cifrado de constantes por proto (version 2 del formato):
//   bit 1 = strings cifradas, bit 2 = numeros cifrados. 0 = plain (macros de rendimiento)
const LEVEL_FLAG = { bajo: 3, medio: 2, alto: 0, extremo: 0 };

function constFlag(fn, opts) {
  if (fn._macroLevel && LEVEL_FLAG[fn._macroLevel] !== undefined) return LEVEL_FLAG[fn._macroLevel];
  const cf = (opts.constFlag || 0) | (opts.lazyStrings ? 4 : 0);
  return (cf & 4) ? (cf | 1) : cf;
}

// Misma aritmetica que _de en el runtime: keystream por (seed, pid, idx)
function encConst(str, seed, pid, idx) {
  str = utf8Bytes(str); // cifra sobre los bytes UTF-8 reales, no sobre UTF-16
  let k0 = (seed + pid * 1000003 + idx * 31) % 2147483647;
  if (k0 <= 0) k0 += 2147483646;
  // entrada enmarcada: [F][len1..lenF en 2B (solo si F>1)][fragmentos cifrados];
  // cada fragmento usa su propio sub-stream (k0 + f * 7919), asi recuperar la clave de
  // un fragmento no da el resto y el volcado estatico no revela el texto completo
  const stream = (off, len, kf0) => {
    let kk = kf0, out = '';
    for (let j = 0; j < len; j++) {
      kk = (kk * 16807) % 2147483647;
      out += String.fromCharCode((str.charCodeAt(off + j) & 255) ^ (kk % 256));
    }
    return out;
  };
  const tgt = 24 + ((seed + pid * 131 + idx * 7) >>> 2) % 40;
  if (str.length <= tgt) return String.fromCharCode(1) + stream(0, str.length, k0);
  const F = Math.min(255, Math.max(2, Math.ceil(str.length / tgt)));
  const frag = Math.ceil(str.length / F);
  let fr = [], off = 0;
  for (let f = 1; f <= F; f++) {
    const lf = Math.min(frag, str.length - off);
    if (lf <= 0) break;
    let kf = (k0 + f * 7919) % 2147483647;
    if (kf <= 0) kf += 2147483646;
    fr.push({ f, lf, bytes: stream(off, lf, kf) });
    off += lf;
  }
  if (off < str.length) return String.fromCharCode(1) + stream(0, str.length, k0);
  // dispersa: los fragmentos van desordenados en el cuerpo, cada uno lleva su etiqueta;
  // un volcado no reconstruye el texto ni adivinando el orden
  let sh = (k0 * 2654435761) >>> 0;
  const rnd = () => { sh = (Math.imul(sh, 1103515245) + 12345) & 0x7fffffff; return sh; };
  const body = fr.map(x => String.fromCharCode(x.f) + x.bytes);
  for (let i = body.length - 1; i > 0; i--) { const j = rnd() % (i + 1); const t = body[i]; body[i] = body[j]; body[j] = t; }
  let head = '';
  for (const x of fr) head += String.fromCharCode(x.lf & 255, (x.lf >> 8) & 255);
  return String.fromCharCode(F) + head + body.join('');
}

// esparcido de instrucciones de basura: se insertan entre instrucciones reales ANTES de
// serializar y se corrige cada salto relativo (b = destino - (idx+1)) con la tabla de
// corrimientos. Nunca se inserta detras de un op que salta condicionalmente la siguiente.
const JUNK_SKIP_AFTER = new Set([OP.TEST, OP.EQ, OP.LT, OP.LE, OP.EQK, OP.LTK, OP.LEK, OP.TFORCALL]);
function sprinkleJunk(fn, opts) {
  let s = (opts.seed ^ 0x4a554e4b) >>> 0;
  const rnd = () => { s = (s * 1664525 + 1013904223) >>> 0; return s; };
  const walk = (f) => {
    const code = f.code;
    if (code.length > 2) {
      const at = [];
      for (let i = 0; i < code.length - 1; i++) {
        if (code[i].o === OP.RETURN || JUNK_SKIP_AFTER.has(code[i].o)) continue;
        if (rnd() % 1000 < opts.junkP * 1000) at.push(i);
      }
      if (at.length) {
        const shift = new Array(code.length + 1).fill(0);
        for (const k of at) for (let q = k + 1; q <= code.length; q++) shift[q]++;
        for (let i = 0; i < code.length; i++) {
          const ins = code[i];
          if (ins.o === OP.JMP || ins.o === OP.FORPREP || ins.o === OP.FORLOOP || ins.o === OP.TFORLOOP) {
            const t = Math.min(code.length, Math.max(0, i + 1 + ins.b));
            ins.b = ins.b + shift[t] - shift[i];
          }
        }
        const nc = [];
        let ai = 0;
        for (let i = 0; i < code.length; i++) {
          nc.push(code[i]);
          if (ai < at.length && at[ai] === i) {
            ai++;
            nc.push({ o: OP['JUNK' + (1 + (rnd() % 3))], a: rnd() % 256, b: rnd() % 65536, c: rnd() % 256, d: rnd() % 256 });
          }
        }
        f.code = nc;
        globalThis.__JUNK_N = (globalThis.__JUNK_N || 0) + at.length;
      }
    }
    for (const c of f.protos) walk(c);
  };
  walk(fn);
}

// aplanado del CFG: los bloques que empiezan detras de un JMP/RETURN y terminan en
// JMP/RETURN se recortan del stream y se re-pegan barajados al final del proto,
// re-enlazados por saltos con el mapa de indices. El orden de almacenamiento deja de ser
// el orden de ejecucion: sin recorrer los saltos no se reconstruye el flujo.
function reorderBlocks(fn, opts) {
  let s = (opts.seed ^ 0x464c5454) >>> 0;
  const rnd = () => { s = (Math.imul(s, 1664525) + 1013904223) >>> 0; return s; };
  const JOPS = new Set([OP.JMP, OP.FORPREP, OP.FORLOOP, OP.TFORLOOP]);
  // comparison ops that conditionally skip the NEXT instruction (pc = pc + 1 when the
  // comparison outcome matches c): the skipped instruction (c+1) and the landing (c+2)
  // must stay consecutive with the comparison after any block reorder
  const SKIP_AFTER = new Set([OP.TEST, OP.EQ, OP.LT, OP.LE, OP.EQK, OP.LTK, OP.LEK]);
  const walk = (f) => {
    const code = f.code;
    const n = code.length;
    if (n >= 24 && code[n - 1].o === OP.RETURN) {
      const NOFALL = (o) => o === OP.JMP || o === OP.RETURN;
      const tgt = new Set();
      for (let i = 0; i < n; i++) {
        if (JOPS.has(code[i].o)) tgt.add(Math.min(n, Math.max(0, i + 1 + code[i].b)));
      }
      const blocks = [];
      let i = 0;
      while (i < n) {
        let j = i;
        while (j + 1 < n && !NOFALL(code[j].o) && !tgt.has(j + 1)) j++;
        blocks.push([i, j]);
        i = j + 1;
      }
      const mov = [];
      // comparison ops conditionally skip the next instruction and land on the one after
      // it; that trio (cmp, skipped, landing) must stay consecutive after the reorder
      const trioClean = (b0, e) => {
        for (let c = Math.max(0, b0 - 2); c <= Math.min(n - 3, e); c++) {
          if (!SKIP_AFTER.has(code[c].o)) continue;
          const inside = c >= b0 && c + 2 <= e;
          const outside = c + 2 < b0 || c > e;
          if (!inside && !outside) return false;
        }
        return true;
      };
      for (const [b0, b1] of blocks) {
        if (b0 === 0 || !NOFALL(code[b0 - 1].o)) continue;
        // try the block as-is; if a comparison trio straddles its end, extend through the
        // following blocks (up to two merges) until the trio is fully covered
        let e = b1, merges = 0;
        for (;;) {
          if (NOFALL(code[e].o) && e < n - 1) {
            let inner = false;
            for (let t = b0 + 1; t <= e; t++) if (tgt.has(t)) { inner = true; break; }
            if (!inner && trioClean(b0, e)) { mov.push([b0, e]); break; }
          }
          if (e >= n - 1 || merges >= 2) break;
          let j = e + 1;
          while (j + 1 < n && !NOFALL(code[j].o) && !tgt.has(j + 1)) j++;
          if (j <= e) break;
          e = j; merges++;
        }
      }
      const picked = [];
      const PFLAT = Number(process.env.VANTOBF_FLATP || 35);
      for (const b of mov) if (rnd() % 100 < PFLAT && picked.length < 40) picked.push(b);
      if (picked.length) {
        const moved = new Set();
        for (const [b0, b1] of picked) for (let t = b0; t <= b1; t++) moved.add(t);
        for (let a = picked.length - 1; a > 0; a--) { const b = rnd() % (a + 1); const tmp = picked[a]; picked[a] = picked[b]; picked[b] = tmp; }
        const map = new Array(n), oi = new Array(n);
        let ni = 0;
        for (let t = 0; t < n; t++) if (!moved.has(t)) { map[t] = ni; oi[ni] = t; ni++; }
        const nc = [];
        for (let t = 0; t < ni; t++) nc.push(code[oi[t]]);
        for (const [b0, b1] of picked) {
          for (let t = b0; t <= b1; t++) { map[t] = nc.length; oi[nc.length] = t; nc.push(code[t]); }
        }
        const bOld = nc.map((ins) => (JOPS.has(ins.o) ? ins.b : null));
        let dbgUndef = 0, dbgJ = 0;
        for (let q = 0; q < nc.length; q++) {
          const ins = nc[q];
          if (JOPS.has(ins.o)) {
            dbgJ++;
            const t0 = Math.min(n, Math.max(0, oi[q] + 1 + ins.b));
            if (map[t0] === undefined) { dbgUndef++; process.stderr.write('FLAT undef t0=' + t0 + ' old=' + oi[q] + ' b=' + ins.b + ' n=' + n + '\n'); continue; }
            ins.b = map[t0] - (q + 1);
          }
        }
        if (dbgUndef || process.env.VANTOBF_FLATDBG) process.stderr.write('FLAT n=' + n + ' blocks=' + blocks.length + ' mov=' + mov.length + ' picked=' + picked.length + ' jumps=' + dbgJ + ' undef=' + dbgUndef + '\n');
        if (process.env.VANTOBF_FLATCHK) {
          for (let q = 0; q < nc.length; q++) {
            const ins = nc[q];
            const FALLNEXT = ins.o !== OP.JMP && ins.o !== OP.RETURN && ins.o !== OP.FORPREP;
            if (FALLNEXT && q + 1 < nc.length && oi[q + 1] !== oi[q] + 1) process.stderr.write('FLAT FALLBREAK q=' + q + ' old=' + oi[q] + ' nextOld=' + oi[q + 1] + '\n');
            if (SKIP_AFTER.has(ins.o) && q + 2 < nc.length && (oi[q + 1] !== oi[q] + 1 || oi[q + 2] !== oi[q] + 2)) process.stderr.write('FLAT SKIPBREAK q=' + q + ' old=' + oi[q] + ' n1=' + oi[q + 1] + ' n2=' + oi[q + 2] + '\n');
            if (bOld[q] !== null) {
              const t0 = Math.min(n, Math.max(0, oi[q] + 1 + bOld[q]));
              if (map[t0] !== q + 1 + ins.b) process.stderr.write('FLAT JUMPBREAK q=' + q + ' old=' + oi[q] + ' t0=' + t0 + ' map=' + map[t0] + ' newT=' + (q + 1 + ins.b) + '\n');
            }
          }
        }
        f.code = nc;
        if (process.env.VANTOBF_FLATDUMP) { (globalThis.__FLATDUMPS = globalThis.__FLATDUMPS || []).push({ pid: f.pid, n, oi: oi.slice(), old: code.map(x => [OP_NAMES[x.o], x.a, x.b, x.c, x.d]), neu: nc.map(x => [OP_NAMES[x.o], x.a, x.b, x.c, x.d]) }); }
      }
    }
    for (const c of f.protos) walk(c);
  };
  walk(fn);
}
export function serializeRoot(fn, ops, opts = {}) {
  opts._freq = opts._freq || {};
  const w = new ByteWriter();
  opts.phases = opts.phases !== false;
  // version 5: saltos computados + indireccion total + troceo en protos (VANTOBF_V4=1 para probar blobs viejos)
  opts.v5 = process.env.VANTOBF_V4 !== '1';
  opts.sr = opts.seed % 2147483647;
  // v6: orden de operandos a/b/c permutado por build (d queda siempre al final). Rompe los
  // parsers estaticos que asumen el layout fijo op,a,b,c,d del perfil publico de Luraph:
  // sin el orden de esta build no hay decodificacion del blob. VANTOBF_NOFP=1 lo apaga.
  opts.fieldPerm = opts.v5 && process.env.VANTOBF_NOFP !== '1'
    ? [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]][opts.sr % 6]
    : null;
  // v7: operandos enmascarados con la clave de fase (misma aritmetica del opcode, mod 257,
  // offset +111). Los registros dejan de viajar en claro en el stream y en memoria entre
  // fases: sin ejecutar el descifrado de fase no hay operandos. VANTOBF_OPMASK=0 lo apaga.
  opts.opMask = opts.opMask !== false && !!opts.fieldPerm;
  // v8 CBC: cadena del stream sobre el cifrado de fases. Solo payload completo (split
  // mantiene v6 para loaders viejos) y con opMask activo (el byte 8 implica opMask).
  opts.cbc = !opts.split && !!opts.opMask && process.env.VANTOBF_CBC !== '0';
  w.u8(opts.cbc ? 8 : (opts.opMask ? 7 : (opts.fieldPerm ? 6 : (opts.v5 ? 5 : (opts.phases ? 4 : 3)))));
  opts.PH = phaseSpan(opts.seed);
  opts.jx = jumpKey(opts.seed);
  if (opts.junkP > 0) sprinkleJunk(fn, opts);
  // aplanado de bloques (reorderBlocks): activo por defecto (PFLAT 35, densidad ajustable
  // con VANTOBF_FLATP; el invariante de aterrizaje de comparaciones lo hace seguro).
  // VANTOBF_NOFLAT=1 lo apaga.
  if (process.env.VANTOBF_NOFLAT !== '1') reorderBlocks(fn, opts);
  serializeProto(w, fn, ops, opts);
  return w.toStr();
}

function fmtNum(v) {
  if (Number.isInteger(v) && Math.abs(v) < 2 ** 53) return String(v);
  if (v === Infinity) return '1e999';
  if (v === -Infinity) return '-1e999';
  if (Number.isNaN(v)) return '(0/0)';
  return String(v);
}

// ===================== orden de opcodes aleatorio por semilla =====================
export function shuffledOps(seed, shuffle = true) {
  let s = seed % 2147483647;
  if (s <= 0) s += 2147483646;
  const rnd = () => { s = s * 16807 % 2147483647; return s / 2147483647; };
  const arr = OP_NAMES.map((_, i) => i);
  if (!shuffle) return arr;
  const n0 = OP0_COUNT; // solo se barajan los ops originales; las superinstrucciones quedan arriba
  for (let i = n0 - 1; i > 0; i--) {
    const j = Math.floor(rnd() * (i + 1));
    [arr[i], arr[j]] = [arr[j], arr[i]];
  }
  return arr; // arr[nombreIdx] = opcode real
}

// ===================== fases auto-modificables (v4) =====================
// Cada fase de instrucciones lleva su propia permutacion afin del opcode:
// serializado = (real * A + B) mod N0 (superinstrucciones pasan igual). El runtime
// invierte el mapeo de la fase al entrar y vuelve a cifrar la fase que queda atras,
// asi el stream estatico nunca coincide con lo que corre y un dump de CO a mitad de
// ejecucion ve la fase ya salida re-cifrada con otra clave.
const _coprimeCache = new Map();
function coprimes(N) {
  let c = _coprimeCache.get(N);
  if (c) return c;
  c = [];
  for (let a = 1; a < N; a++) { let u = N, v = a; while (v) { const t = u % v; u = v; v = t; } if (u === 1) c.push(a); }
  _coprimeCache.set(N, c);
  return c;
}
// Misma aritmetica exacta que _pk en el runtime (doubles, sin bitops)
function phaseKeys(sr, pid, p, salt, N) {
  if (N <= 1) return [1, 0];
  let s = (sr + pid * 1000003 + p * 7919 + salt * 104729) % 2147483647;
  if (s <= 0) s += 2147483646;
  s = s * 16807 % 2147483647;
  const i1 = s;
  s = s * 16807 % 2147483647;
  const cs = coprimes(N);
  return [cs[i1 % cs.length], s % N];
}
export function phaseSpan(seed) { const sr = seed % 2147483647; return 128 + (sr % 257); }

// ===================== runtime Lua =====================
function nibbleTableLiteral() {
  const t = [];
  for (let i = 0; i < 256; i++) t.push((i >> 4) ^ (i & 15));
  return t.join(',');
}

// Blob del VM en base64 (antes: un numero decimal por byte, ~3.6 caracteres por byte).
// Se rellena con ceros a multiplo de 3 para no tener '=', y el decodificador recorta al largo real.
const B64STD = 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/';

// Alfabeto base64 propio de cada build: el literal estandar era una firma fija de
// Hyperium en todos los scripts; mezclado por semilla desaparece entre builds.
function shuffledB64(seed) {
  const a = B64STD.split('');
  let th = (seed ^ 0x5eedb64) >>> 0;
  const rnd = () => { th = (th * 1664525 + 1013904223) >>> 0; return th; };
  for (let i = 63; i > 0; i--) { const j = rnd() % (i + 1); const t = a[i]; a[i] = a[j]; a[j] = t; }
  return a.join('');
}

// Caja-S por build: permutacion aleatoria de 256 bytes aplicada despues del XOR de
// cada capa de cifrado. Rompe el ataque de texto conocido contra el keystream lineal
// (XOR solo) y aplana la frecuencia de bytes del blob. El runtime lleva la inversa
// como tabla literal indexada por valor de byte ([0]=.. para alinear indices).
function sboxFor(seedBase) {
  const sb = [];
  for (let i = 0; i < 256; i++) sb.push(i);
  let t = (seedBase ^ 0x53424f58) >>> 0;
  const rnd = () => { t = (t * 1664525 + 1013904223) >>> 0; return t; };
  for (let i = 255; i > 0; i--) { const j = rnd() % (i + 1); const tmp = sb[i]; sb[i] = sb[j]; sb[j] = tmp; }
  return sb;
}
function sboxInvLiteral(S) {
  const inv = new Array(256);
  for (let v = 0; v < 256; v++) inv[S[v]] = v;
  return '[0]=' + inv.join(',');
}

function b64Of(data, alpha) {
  const pad = (3 - (data.length % 3)) % 3;
  const std = Buffer.from(data + '\0'.repeat(pad), 'latin1').toString('base64');
  if (!alpha) return std;
  let out = '';
  for (const ch of std) { const i = B64STD.indexOf(ch); out += i >= 0 ? alpha[i] : ch; }
  return out;
}

function b64TableLiteral(alpha) {
  return [...alpha].map((ch, i) => `[${ch.charCodeAt(0)}]=${i}`).join(',') + ',[61]=0'; // [61]='=' padding: 0, los bytes de relleno se cortan con sub
}

// Aegis: el blob viaja como binario crudo dentro del campo G de la tabla de metodos,
// con escapes variados por semilla (\xNN, \ddd, \u{..}) y saltos \z estilo Luraph.
// \ddd siempre con 3 digitos y tras \z nunca va espacio crudo: el parseo recupera
// exactamente los mismos bytes que la via base64.
function buildGStr(data, seed) {
  let t = (seed ^ 0x67a1517e) >>> 0;
  const rnd = () => { t = (t * 1664525 + 1013904223) >>> 0; return t; };
  const hx = (b) => b.toString(16).padStart(2, '0');
  let out = "'";
  let afterZ = false;
  for (let i = 0; i < data.length; i++) {
    const b = data.charCodeAt(i) & 255;
    let zp = '';
    if (i % 30000 === 29999) { zp = '\\z\n  '; afterZ = true; }
    else if ((rnd() & 63) === 0) { zp = '\\z '; afterZ = true; }
    if (b === 32 || b === 9) { out += zp + '\\x' + hx(b); afterZ = false; continue; }
    const printable = b >= 0x20 && b <= 0x7e && b !== 0x27 && b !== 0x5c;
    const roll = rnd() % 100;
    if (printable && roll < 45) { out += zp + String.fromCharCode(b); afterZ = false; }
    else if (b < 0x80 && roll < 60) { out += zp + '\\u{' + b.toString(16) + '}'; afterZ = false; }
    else if (roll < 80) { out += zp + '\\' + String(b).padStart(3, '0'); afterZ = false; }
    else { out += zp + '\\x' + hx(b); afterZ = false; }
  }
  return out + "'";
}

// blob por trozos: se parte en trozos, cada uno cifrado con su propio keystream aditivo
// (misma LCG que el runtime) y se entrega como tabla; el shell lo descifra y libera
// trozo por trozo al cargar, asi el blob completo nunca existe cifrado en una sola pieza
// ni queda el descifrado completo en memoria junto a su version cifrada
function buildGChunks(data, seed) {
  const nch = Math.min(8, Math.max(3, Math.ceil(data.length / 14000)));
  const per = Math.ceil(data.length / nch);
  const parts = [];
  const keys = [];
  for (let i = 0; i < nch; i++) {
    const from = i * per, to = Math.min(data.length, from + per);
    if (to <= from) break;
    let k = (seed + i * 1000003 + (i + 7) * 104729) % 2147483647;
    if (k <= 0) k += 2147483646;
    if (k >= 2147483647) k = 2147483646;
    keys.push(k);
    const ks = keystreamBytes(k, to - from);
    let cs = '';
    for (let j = from; j < to; j++) cs += String.fromCharCode(((data.charCodeAt(j) & 255) + ks[j - from]) % 256);
    parts.push(buildGStr(cs, seed + i));
  }
  return { lua: '{' + parts.join(',') + '}', keys };
}
function blobLua(data, alpha) {
  const b64 = b64Of(data, alpha);
  return "(function() local A='" + alpha + "' local M={} for i=1,64 do M[A:byte(i)]=i-1 end M[61]=0 local o,n={},0 local s=[[" + b64 + "]] for i=1,#s,4 do local a,b,c,d=s:byte(i,i+3) local q=M[a]*262144+M[b]*4096+M[c]*64+M[d] n=n+1 o[n]=string.char(math.floor(q/65536),math.floor(q/256)%256,q%256) end return table.concat(o):sub(1," + data.length + ") end)()";
}

// PM: la misma aritmetica del runtime (exacta en doubles)
function keystreamBytes(seed, n) {
  let s = seed % 2147483647;
  if (s <= 0) s += 2147483646;
  const out = new Uint8Array(n);
  for (let i = 0; i < n; i++) {
    s = (s * 16807) % 2147483647;
    out[i] = s % 256;
  }
  return out;
}

// Motor B: segunda topologia del bucle de ejecucion. Mismo bytecode, misma semantica:
// cambia el bucle (repeat/until en vez de while true) y el despacho se reparte en 4 grupos
// por o % 4 con rotacion por semilla; dentro de cada grupo se conserva el orden por
// frecuencia. Un decompilador entrenado con un build del motor A ya no sirve para el B.
// Capa Luraph sobre el motor (estilo Luraph v14.9): constantes opacas (numeros
// convertidos en restas por semilla) y escapes unicode en los literales de cadena.
// Va DESPUES de la transformacion del despacho y ANTES del enmascarado de numeros,
// que luego revuelve las cifras a hex/bin/guiones bajos al estilo 0x66A0/0B1100_00.
function luraphize(lua, seed) {
  let h = (seed ^ 0x2f1b3c4d) >>> 0;
  const rnd = () => { h = (h * 1664525 + 1013904223) >>> 0; return h; };
  const isId = (c) => /[A-Za-z0-9_]/.test(c);
  let out = '';
  let i = 0;
  const n = lua.length;
  while (i < n) {
    const c = lua[i];
    if (c === '-' && lua[i + 1] === '-') {
      // comentario largo --[[...]] o --[=[...]=]: copiar completo hasta su cierre
      if (lua[i + 2] === '[') {
        let lvl = 0;
        let j = i + 3;
        while (lua[j] === '=') { lvl++; j++; }
        if (lua[j] === '[') {
          const close = ']' + '='.repeat(lvl) + ']';
          const e = lua.indexOf(close, j + 1);
          const stop = e < 0 ? n : e + close.length;
          out += lua.slice(i, stop);
          i = stop;
          continue;
        }
      }
      const e = lua.indexOf('\n', i);
      const stop = e < 0 ? n : e + 1;
      out += lua.slice(i, stop);
      i = stop;
      continue;
    }
    if (c === '[' && (lua[i + 1] === '[' || lua[i + 1] === '=')) {
      let lvl = -1;
      let j = i + 1;
      while (lua[j] === '=') j++;
      if (lua[j] === '[') { lvl = j - i - 1; j++; }
      if (lvl >= 0) {
        const close = ']' + '='.repeat(lvl) + ']';
        const e = lua.indexOf(close, j);
        const stop = e < 0 ? n : e + close.length;
        out += lua.slice(i, stop);
        i = stop;
        continue;
      }
    }
    if (c === '"' || c === "'") {
      const q = c;
      let j = i + 1;
      let hasEscape = false;
      while (j < n && lua[j] !== q) { if (lua[j] === '\\') { hasEscape = true; break; } j++; }
      if (hasEscape) {
        // la cadena ya trae secuencias de escape (\u{...} del estilo LuaOf, etc.):
        // se copia tal cual, revolverlas la rompe
        while (j < n && lua[j] !== q) { if (lua[j] === '\\') j++; j++; }
        out += lua.slice(i, j + 1);
        i = j + 1;
        continue;
      }
      // el mensaje trampa viaja a proposito legible: cualquier deobf debe mostrarlo
      if (lua.slice(i + 1, j).includes('unobfuscate')) { out += lua.slice(i, j + 1); i = j + 1; continue; }
      j = i + 1;
      let str = '';
      while (j < n && lua[j] !== q) {
        const code = lua.charCodeAt(j);
        if (code >= 0x20 && code <= 0x7e && code !== q.charCodeAt(0) && rnd() % 100 < 30) {
          str += '\\u{' + code.toString(16) + '}';
        } else {
          str += lua[j];
        }
        j++;
      }
      out += q + str + q;
      i = j + 1;
      continue;
    }
    if (c >= '0' && c <= '9' && !(i > 0 && isId(lua[i - 1]))) {
      let j = i;
      // consumir tambien guiones bajos (el motor ya trae numeros estilo 1185_536);
      // un numero con _ se deja tal cual, partarlo lo rompe
      while (j < n && (lua[j] >= '0' && lua[j] <= '9' || lua[j] === '_')) j++;
      while (j > i + 1 && lua[j - 1] === '_') j--;
      const tok = lua.slice(i, j);
      const prev = lua[i - 1] || ' ';
      const next = lua[j] || ' ';
      const v = parseInt(tok, 10);
      const isExpMk2_ = (ch) => ch === 'e' || ch === 'E' || ch === 'p' || ch === 'P';
      const prevIsExp2_ = isExpMk2_(prev) || ((prev === '+' || prev === '-') && isExpMk2_(lua[i - 2]));
      if (v >= 10 && !tok.includes('_') && prev !== '.' && !prevIsExp2_ && next !== '.' && next !== 'e' && next !== 'E' && next !== 'x' && next !== 'X' && rnd() % 3 === 0) {
        const k = 0x40 + (rnd() % 0x400);
        out += '(' + (v + k) + '-' + k + ')';
      } else {
        out += tok;
      }
      i = j;
      continue;
    }
    out += c;
    i++;
  }
  return out;
}
// Estilo Luraph: los tokens (ya unificados por renameLocals) pasan a nombres de 1-2
// caracteres y todo el texto se colapsa a una sola linea densa, respetando cadenas,
// long strings y comentarios. Nunca toca identificadores precedidos por . o : (campos
// y metodos) ni _G. Si el pool se agota, los tokens restantes quedan con su nombre largo.
const LURAPH_KWS = new Set(['and','break','do','else','elseif','end','false','for','function','goto','if','in','local','nil','not','or','repeat','return','then','true','until','while']);
function luraphCollapse(lua) {
  let out = '';
  let i = 0;
  const n = lua.length;
  const isWs = (c) => c === ' ' || c === '\t' || c === '\n' || c === '\r';
  while (i < n) {
    const c = lua[i];
    if (isWs(c)) { while (i < n && isWs(lua[i])) i++; out += ' '; continue; }
    if (c === '-' && lua[i + 1] === '-') { const e = lua.indexOf('\n', i); i = e < 0 ? n : e + 1; continue; }
    if (c === '[' && (lua[i + 1] === '[' || lua[i + 1] === '=')) {
      let j = i + 1;
      while (lua[j] === '=') j++;
      if (lua[j] === '[') {
        const close = ']' + '='.repeat(j - i - 1) + ']';
        const e = lua.indexOf(close, j + 1);
        const stop = e < 0 ? n : e + close.length;
        out += lua.slice(i, stop);
        i = stop;
        continue;
      }
    }
    if (c === '"' || c === "'") {
      const q = c;
      let j = i + 1;
      while (j < n && lua[j] !== q) { if (lua[j] === '\\') j++; j++; }
      out += lua.slice(i, j + 1);
      i = j + 1;
      continue;
    }
    out += c;
    i++;
  }
  return out.trim();
}
function luraphShorten(lua, seed) {
  const taken = new Set();
  const toks = [];
  for (const t of (lua.match(/[A-Za-z_][A-Za-z0-9_]*/g) || [])) {
    if (/^_[0-9a-z]{1,7}$/.test(t)) { if (!toks.includes(t)) toks.push(t); }
    else if (t.length <= 2 && !LURAPH_KWS.has(t)) taken.add(t);
  }
  const base = [];
  for (const c of 'abcdefghijklmnopqrstuvwxyz') base.push(c);
  for (const c of 'ABCDEFGHIJKLMNOPQRSTUVWXYZ') base.push(c);
  for (const a of 'abcdefghijklmnopqrstuvwxyz') for (let d = 0; d <= 9; d++) base.push(a + d);
  const off = seed % base.length;
  const pool = base.slice(off).concat(base.slice(0, off));
  // Mezcla de longitudes: la mayoria de nombres queda de 1-2 chars, pero una fraccion
  // toma nombres de 3-5 con silabas plausibles. Una distribucion de tokens estrictamente
  // uniforme es la firma estadistica mas facil de detectar en el output.
  const SYL = ['cr','vl','om','nk','ts','qr','xu','df','ph','zg','bl','mv','sk','tw','jn','rd','lz','cf','gv','pk'];
  const END = ['a','e','ix','on','us','en','ar','yk','os','ul'];
  const BADN = new Set([...LURAPH_KWS, 'self','game','script','string','table','math','pcall','error','print','type','next','pairs','rawget','rawequal','setmetatable','getmetatable','tostring','tonumber','select','unpack','coroutine','loadstring','require','assert','ipairs','getfenv','setfenv','getgenv','iscclosure','islclosure','typeof']);
  let _ss = (seed ^ 0x6c6f6e67) >>> 0;
  const _lr = () => { _ss = (_ss * 1664525 + 1013904223) >>> 0; return _ss; };
  const longNames = [];
  for (let k = 0; k < 60; k++) {
    const nm = SYL[_lr() % SYL.length] + SYL[_lr() % SYL.length] + END[_lr() % END.length];
    if (!BADN.has(nm) && !longNames.includes(nm)) longNames.push(nm);
  }
  const map = new Map();
  let pi = 0;
  for (const t of toks) {
    let pick = null;
    if (longNames.length && _lr() % 7 === 0) {
      const li = _lr() % longNames.length;
      const cand = longNames[li];
      if (!taken.has(cand)) { pick = cand; longNames.splice(li, 1); }
    }
    if (!pick) {
      while (pi < pool.length && taken.has(pool[pi])) pi++;
      if (pi >= pool.length) break;
      pick = pool[pi];
      pi++;
    }
    map.set(t, pick);
    taken.add(pick);
  }
  let out = '';
  let i = 0;
  const n = lua.length;
  const isId = (c) => /[A-Za-z0-9_]/.test(c);
  while (i < n) {
    const c = lua[i];
    if (c === '-' && lua[i + 1] === '-') { const e = lua.indexOf('\n', i); i = e < 0 ? n : e + 1; continue; }
    if (c === '[' && (lua[i + 1] === '[' || lua[i + 1] === '=')) {
      let j = i + 1;
      while (lua[j] === '=') j++;
      if (lua[j] === '[') {
        const close = ']' + '='.repeat(j - i - 1) + ']';
        const e = lua.indexOf(close, j + 1);
        const stop = e < 0 ? n : e + close.length;
        out += lua.slice(i, stop);
        i = stop;
        continue;
      }
    }
    if (c === '"' || c === "'") {
      const q = c;
      let j = i + 1;
      while (j < n && lua[j] !== q) { if (lua[j] === '\\') j++; j++; }
      out += lua.slice(i, j + 1);
      i = j + 1;
      continue;
    }
    if (/[A-Za-z_]/.test(c) && !(i > 0 && isId(lua[i - 1]))) {
      let j = i;
      while (j < n && isId(lua[j])) j++;
      const tok = lua.slice(i, j);
      let p = out.length - 1;
      while (p >= 0 && (out[p] === ' ' || out[p] === '\n' || out[p] === '\t' || out[p] === '\r')) p--;
      const prev = p >= 0 ? out[p] : '';
      // Campo (t.x, t:x) se conserva; '..' es concatenacion y el token SI se renombra
      // (antes '.. x' quedaba sin renombrar y el Motor 1 daba nil en ejecucion)
      const isField = prev === ':' || (prev === '.' && !(p >= 1 && out[p - 1] === '.'));
      out += isField ? tok : (map.get(tok) || tok);
      i = j;
      continue;
    }
    out += c;
    i++;
  }
  return luraphCollapse(out);
}
// Motor 1: el hibrido Luraph + LuaUObfuscator. Base = motor VM (el estilo
// LuaUObfuscator, con su anti env logger y anti dump por rawget) + capa Luraph.
// Motor D: despacho fragmentado (control flow flattening). La cadena if/elseif
// del despacho se parte en nf fragmentos (funciones cerradas) y el bucle elige
// fragmento con ((o * _imq + _KO) % _nfq) + 1, funcion afin del opcode con la
// clave en vivo _KO. La asignacion opcode->fragmento la fija el build con el
// valor que _KO tendra en runtime (_koV): sin ejecutar la cadena de claves ni
// la tabla ni los cuerpos revelan que opcode vive en cada fragmento. Cada
// fragmento conserva sus comparaciones enmascaradas o + _KO == C.
function buildEngineD(lua, seed, koV, valFreq) {
  const DBGD = process.env.VANTOBF_DBGD_PARSE;
  const why = (m) => { if (DBGD) console.error('D-PARSE-FAIL:', m); return lua; };
  const H = '  while true do\n    _dtC = _dtC + 1\n    if _dtZ then _dtZ = _dtZ - 1; if _dtZ <= 0 then return end end\n    if _dtC >= _dtN then\n      _dtC = 0\n      if _dtChk() and not _dtZ then _dtZ = 7 + (_dtN % 3071) end\n    end\n    if pc > phEnd or pc < phLo then\n      local _q = ((pc - 1) - (pc - 1) % _PHS) / _PHS + 1\n      if P.phdec then P.phdec(_q) end\n      phLo = (_q - 1) * _PHS + 1\n      phEnd = _q * _PHS\n      if phEnd > P.nc then phEnd = P.nc end\n    end\n    local o = CO[pc]\n    local a = CA[pc]\n    local b = CB[pc]\n    local c = CC[pc]\n    local d = CD and CD[pc] or 0\n    local _tpc = pc\n    pc = pc + 1\n    if _TRC then print("T", _tpc, o) end\n';
  const hIdx = lua.indexOf(H);
  if (hIdx < 0) return why('H no encontrado');
  const after = hIdx + H.length;
  const tailMark = '\n    else\n      error(';
  const tIdx = lua.indexOf(tailMark, after);
  if (tIdx < 0) return why('tail no encontrado');
  const endMark = '    end  end\nend';
  const chainEnd = lua.indexOf(endMark, tIdx);
  if (chainEnd < 0) return why('endMark no encontrado');
  const chain = lua.slice(after, tIdx);
  const tail = lua.slice(tIdx + 1, chainEnd);
  const errBody = lua.slice(tIdx + tailMark.length, chainEnd);
  const parts = chain.split('\n    elseif o == ');
  if (!/^    if o == \d+ then$/.test(parts[0].split('\n')[0])) return why('primera rama no coincide');
  const branches = [parts[0]];
  for (let k = 1; k < parts.length; k++) branches.push('    elseif o == ' + parts[k]);
  // normalizo a elseif: el orden dentro del fragmento es libre, el 'if' lo pone
  // la emision en la primera posicion de cada fragmento
  branches[0] = branches[0].replace(/^    if /, '    elseif ');
  // Cualquier return a nivel de VM (fuera de funciones anidadas) dentro de
  // una rama sale del bucle principal. En un fragmento eso romperia el pc,
  // asi que todos se reescriben al centinela _RT; el bucle principal lo
  // propaga como el retorno real del VM. Los return dentro de funciones
  // anidadas (closures del VM) se quedan intactos.
  const vmReturnIdx = (body) => {
    const stack = []; let headerOpen = false; const hits = [];
    let i = 0; const n = body.length;
    while (i < n) {
      const c = body[i];
      if (c === '-' && body[i + 1] === '-') {
        i += 2;
        if (body[i] === '[' && body[i + 1] === '[') { const e = body.indexOf(']]', i + 2); i = e < 0 ? n : e + 2; }
        else { const e = body.indexOf('\n', i); i = e < 0 ? n : e; }
        continue;
      }
      if (c === '"' || c === "'" || (c === '[' && body[i + 1] === '[')) {
        if (c === '[') { const e = body.indexOf(']]', i + 2); i = e < 0 ? n : e + 2; }
        else { i++; while (i < n && body[i] !== c) { if (body[i] === '\\') i++; i++; } i++; }
        continue;
      }
      if (/[A-Za-z_]/.test(c)) {
        let j = i; while (j < n && /[A-Za-z0-9_]/.test(body[j])) j++;
        const w = body.slice(i, j);
        if (w === 'function') { stack.push('f'); headerOpen = false; }
        else if (w === 'if') { stack.push('i'); }
        else if (w === 'for' || w === 'while') { stack.push('b'); headerOpen = true; }
        else if (w === 'do') { if (headerOpen) headerOpen = false; else stack.push('d'); }
        else if (w === 'repeat') { stack.push('r'); }
        else if (w === 'end' || w === 'until') { stack.pop(); if (!stack.length) headerOpen = false; }
        else if (w === 'return' && !stack.includes('f')) hits.push(i);
        i = j; continue;
      }
      i++;
    }
    return hits;
  };
  let vmRetCount = 0;
  for (let k = 0; k < branches.length; k++) {
    const hits = vmReturnIdx(branches[k]);
    if (!hits.length) continue;
    for (let h = hits.length - 1; h >= 0; h--) {
      const p = hits[h];
      let q = p + 6; while (q < branches[k].length && /\s/.test(branches[k][q])) q++;
      const bare = q >= branches[k].length || branches[k][q] === '\n' || branches[k][q] === 'e';
      const _ctx = branches[k].slice(Math.max(0, p - 60), p + 40).replace(/\n/g, '|');
      branches[k] = branches[k].slice(0, p) + (bare ? 'return _RT' : 'return _RT, ') + branches[k].slice(p + 6);
      if (DBGD) console.error('D-RE k=' + k + ' bare=' + bare + ' ctx=' + _ctx);
      vmRetCount++;
    }
  }
  if (DBGD) console.error('D-DBG returns reescritos:', vmRetCount);
  // nf primo: con _imq co-primo el reparto afin cubre los nf fragmentos
  const nf = (seed % 2) ? 11 : 7;
  const im = 1 + (seed % (nf - 1));
  const frag = [];
  for (let g = 0; g < nf; g++) frag.push([]);
  for (let k = 0; k < branches.length; k++) {
    const mm = /(?:if|elseif) o == (\d+) then/.exec(branches[k]);
    if (!mm) return why('rama sin opcode: ' + k);
    frag[(Number(mm[1]) * im + koV) % nf].push(branches[k]);
  }
  // En el VM solo el handler de RETURN hace return del bucle principal. Los
  // fragmentos son funciones: un return ahi regresaria del fragmento y el bucle
  // seguiria con pc corrupto. El RETURN devuelve el centinela _RT y el bucle
  // principal lo propaga como el retorno real del VM.

  if (valFreq && Object.keys(valFreq).length) {
    const bf = (b) => { const m = /(?:if|elseif) o == (\d+) then/.exec(b); return valFreq[Number(m[1])] || 0; };
    for (const f of frag) f.sort((x, y) => bf(y) - bf(x));
  }
  let out = '';
  const dfdbg = process.env.VANTOBF_DBGD;
  out += `  local _nfq = ${nf}\n  local _imq = ${im}\n  local _RT = {}\n  local _hlq = {}\n`;
  for (let g = 0; g < nf; g++) {
    if (!frag[g].length) continue;
    const f0 = frag[g][0].replace(/^    (?:if|elseif) /, '    if ');
    out += `  local function _fq${g}(a, b, c, d, o)\n` + (dfdbg ? `    if _KO0 then print('F', ${g}, o, P.nc, a, b, c, d) end\n` : '') + f0 + '\n' + frag[g].slice(1).join('\n') + '\n' + tail + '\n    end\n  end\n';
    out += `  _hlq[${g + 1}] = _fq${g}\n`;
  }
  out += H;
  out += `  local _DBGV = ${process.env.VANTOBF_DBGD ? 'true' : 'nil'}\n`;
  out += `  local _TRC = ${process.env.VANTOBF_TRACE2 ? 'true' : 'nil'}\n`;
  out += `    local _hq = _hlq[((o * _imq + _KO) % _nfq) + 1]\n    if _DBGV then if not _KO0 then _KO0 = _KO end print('KO', _KO0, 'O', o, 'PC', pc, type(_hq), P.nc) end\n    if _hq then\n      local _rvp = table.pack(_hq(a, b, c, d, o))\n      if _DBGV then local _s = {} for i = 1, math.min(_rvp.n, 3) do _s[i] = tostring(_rvp[i]) end print('RV n=' .. _rvp.n, table.concat(_s, ',')) end\n      if _rvp.n > 0 and _rvp[1] == _RT then\n        if _rvp.n == 1 then return end\n        return _unpack(_rvp, 2, _rvp.n)\n      end\n    else\n      error(` + errBody + `\n    end\n  end\nend`;
  const _raw = lua.slice(0, hIdx) + out + lua.slice(chainEnd + endMark.length);
  if (process.env.VANTOBF_DUMP_RAW) globalThis.__RAW_D = _raw;
  return _raw;
}

function buildEngineA(lua, seed, valFreq) {
  return luraphize(buildEngineB(lua, seed, valFreq), seed ^ 0x1a2b3c4d);
}
function buildEngineB(lua, seed, valFreq) {
  const H = '  while true do\n    _dtC = _dtC + 1\n    if _dtZ then _dtZ = _dtZ - 1; if _dtZ <= 0 then return end end\n    if _dtC >= _dtN then\n      _dtC = 0\n      if _dtChk() and not _dtZ then _dtZ = 7 + (_dtN % 3071) end\n    end\n    if pc > phEnd or pc < phLo then\n      local _q = ((pc - 1) - (pc - 1) % _PHS) / _PHS + 1\n      if P.phdec then P.phdec(_q) end\n      phLo = (_q - 1) * _PHS + 1\n      phEnd = _q * _PHS\n      if phEnd > P.nc then phEnd = P.nc end\n    end\n    local o = CO[pc]\n    local a = CA[pc]\n    local b = CB[pc]\n    local c = CC[pc]\n    local d = CD and CD[pc] or 0\n    local _tpc = pc\n    pc = pc + 1\n    if _TRC then print("T", _tpc, o) end\n';
  const hIdx = lua.indexOf(H);
  if (hIdx < 0) return lua;
  const after = hIdx + H.length;
  const tailMark = '\n    else\n      error(';
  const tIdx = lua.indexOf(tailMark, after);
  if (tIdx < 0) return lua;
  const endMark = '    end  end\nend';
  const chainEnd = lua.indexOf(endMark, tIdx);
  if (chainEnd < 0) return lua;
  const chain = lua.slice(after, tIdx);
  const tail = lua.slice(tIdx + 1, chainEnd);
  const parts = chain.split('\n    elseif o == ');
  if (!/^    if o == \d+ then$/.test(parts[0].split('\n')[0])) return lua;
  const branches = [parts[0]];
  for (let k = 1; k < parts.length; k++) branches.push('    elseif o == ' + parts[k]);
  // la primera rama llega como 'if'; se normaliza a 'elseif' para que el orden
  // dentro del grupo sea libre (gt() vuelve a poner 'if' en la primera posicion)
  branches[0] = branches[0].replace(/^    if /, '    elseif ');
  // reparto por el VALOR del opcode (el despacho compara o % 4, no el orden de la rama),
  // con rotacion por semilla para que los grupos cambien entre builds
  const rot = seed % 4;
  const idxs = [[], [], [], []];
  for (let k = 0; k < branches.length; k++) {
    const m = /(?:if|elseif) o == (\d+) then/.exec(branches[k]);
    if (!m) return lua;
    idxs[(Number(m[1]) + rot) % 4].push(k);
  }
  // orden dentro de cada grupo: primero los opcodes mas frecuentes de ESTE build
  // (el grupo se elige por o % 4 y luego se recorre lineal; los calientes arriba
  // recortan comparaciones por instruccion). Sin frecuencias queda igual que antes.
  if (valFreq && Object.keys(valFreq).length) {
    const bfreq = (k) => { const m = /(?:if|elseif) o == (\d+) then/.exec(branches[k]); return valFreq[Number(m[1])] || 0; };
    for (let k = 0; k < 4; k++) idxs[k].sort((x, y) => bfreq(y) - bfreq(x));
  }
  // La ultima rama del template no lleva end (la cerraba la cola else error end).
  // Va forzada al final de SU grupo, y la cola la cierra. Los demas grupos cierran
  // su ultima rama con un end propio. Asi el reparto nunca deja una cadena abierta.
  const endless = branches.length - 1;
  const gt = (k) => {
    let arr = idxs[k].slice();
    const e = arr.indexOf(endless);
    if (e >= 0) { arr.splice(e, 1); arr.push(endless); }
    let out = arr.map((i, j) => (j === 0 ? branches[i].replace(/^    elseif /, '    if ') : branches[i])).join('\n');
    if (e >= 0) out += '\n' + tail + '    end';
    else out += '\n    end';
    return out;
  };
  const body =
    '  repeat\n' +
    '    _dtC = _dtC + 1\n' +
    '    if _dtZ then _dtZ = _dtZ - 1; if _dtZ <= 0 then return end end\n' +
    '    if _dtC >= _dtN then\n' +
    '      _dtC = 0\n' +
    '      if _dtChk() and not _dtZ then _dtZ = 7 + (_dtN % 3071) end\n' +
    '    end\n' +
    '    if pc > phEnd or pc < phLo then\n' +

    '      local _q = ((pc - 1) - (pc - 1) % _PHS) / _PHS + 1\n' +
    '      if P.phdec then P.phdec(_q) end\n' +
    '      phLo = (_q - 1) * _PHS + 1\n' +
    '      phEnd = _q * _PHS\n' +
    '      if phEnd > P.nc then phEnd = P.nc end\n' +
    '    end\n' +
    '    local o = CO[pc]\n' +
    '    local a = CA[pc]\n' +
    '    local b = CB[pc]\n' +
    '    local c = CC[pc]\n' +
    '    local d = CD and CD[pc] or 0\n' +
    '    local _tpc = pc\n' +
    '    pc = pc + 1\n' +
    '    if _TRC then print("T", _tpc, o) end\n' +
    '    local g = (o + ' + rot + ') % 4\n' +
    '    if g == 0 then\n' + gt(0) + '\n' +
    '    else\n' +
    '    if g == 1 then\n' + gt(1) + '\n' +
    '    else\n' +
    '    if g == 2 then\n' + gt(2) + '\n' +
    '    else\n' + gt(3) + '\n' +
    '    end\n' +
    '    end\n' +
    '    end\n' +
    '  until false\nend';
  return lua.slice(0, hIdx) + body + lua.slice(chainEnd + endMark.length);
}


// Motor C: tercera topologia del bucle de ejecucion (inspirada en el despacho de
// Luaprotect). El if/elseif lineal del template se convierte en un ARBOL de busqueda
// binaria sobre el valor del opcode: cada nodo compara y enruta, y la hoja ejecuta el
// cuerpo sin comparar (los opcodes son contiguos 0..n-1). Con ~7 comparaciones por
// instruccion en vez de ~45 del template, y la forma de cada comparacion se elige por
// semilla (o < M, M > o, not(o >= M), hijos intercambiados). Un decompilador que
// reconozca la cadena del motor A o los grupos mod-4 del motor B ya no sirve aqui.
function buildEngineC(lua, seed, valFreq) {
  const H = '  while true do\n    _dtC = _dtC + 1\n    if _dtZ then _dtZ = _dtZ - 1; if _dtZ <= 0 then return end end\n    if _dtC >= _dtN then\n      _dtC = 0\n      if _dtChk() and not _dtZ then _dtZ = 7 + (_dtN % 3071) end\n    end\n    if pc > phEnd or pc < phLo then\n      local _q = ((pc - 1) - (pc - 1) % _PHS) / _PHS + 1\n      if P.phdec then P.phdec(_q) end\n      phLo = (_q - 1) * _PHS + 1\n      phEnd = _q * _PHS\n      if phEnd > P.nc then phEnd = P.nc end\n    end\n    local o = CO[pc]\n    local a = CA[pc]\n    local b = CB[pc]\n    local c = CC[pc]\n    local d = CD and CD[pc] or 0\n    local _tpc = pc\n    pc = pc + 1\n    if _TRC then print("T", _tpc, o) end\n';
  const hIdx = lua.indexOf(H);
  if (hIdx < 0) return lua;
  const after = hIdx + H.length;
  const tailMark = '\n    else\n      error(';
  const tIdx = lua.indexOf(tailMark, after);
  if (tIdx < 0) return lua;
  const endMark = '    end  end\nend';
  const chainEnd = lua.indexOf(endMark, tIdx);
  if (chainEnd < 0) return lua;
  const chain = lua.slice(after, tIdx);
  const tail = lua.slice(tIdx + 1, chainEnd);
  const errText = tail.replace(/^ *else\s*\n/, '');
  const parts = chain.split('\n    elseif o == ');
  if (!/^    if o == \d+ then/.test(parts[0].split('\n')[0])) return lua;
  // Cada rama es "if/elseif o == N then" + resto del cuerpo EN LA MISMA linea o en
  // las siguientes (las ramas de una operacion van en una linea).
  const info = [];
  for (let k = 0; k < parts.length; k++) {
    const pre = k === 0 ? '' : '    elseif o == ';
    const m = /^(?:    if|    elseif) o == (\d+) then([\s\S]*)$/.exec(pre + parts[k]);
    if (!m) return lua;
    info.push({ v: Number(m[1]), rest: m[2] });
  }
  info.sort((a, b) => a.v - b.v);
  // Los opcodes del template cubren exactamente 0..n-1 sin huecos; si no fuera asi,
  // el arbol no es valido y nos quedamos con el template tal cual.
  for (let i = 0; i < info.length; i++) if (info[i].v !== i) return lua;
  const n = info.length;
  let th = (seed ^ 0x5e2d1a7) >>> 0;
  const rnd = () => { th = (th * 1664525 + 1013904223) >>> 0; return th; };
  // emit(lo, hi): subarbol para los opcodes info[lo..hi]
  const W = valFreq && Object.keys(valFreq).length ? info.map((it) => Math.max(1, valFreq[it.v] || 0)) : null;
  const emit = (lo, hi) => {
    if (lo === hi) return info[lo].rest.replace(/^\n+/, '').replace(/\s+$/, '');
    let mi = lo + ((hi - lo + 1) >> 1);
    if (W) {
      // arbol ponderado: los opcodes mas frecuentes de ESTE build quedan a poca
      // profundidad (menos comparaciones por instruccion); sin frecuencias, split a la mitad
      let total = 0;
      for (let i = lo; i <= hi; i++) total += W[i];
      let acc = 0;
      for (let i = lo; i < hi; i++) { acc += W[i]; if (acc * 2 >= total) { mi = i + 1; break; } }
      // mi queda en [lo+1, hi]: left = [lo, mi-1] y right = [mi, hi] nunca vacios
    }
    const M = info[mi].v;
    const L = emit(lo, mi - 1);
    const R = emit(mi, hi);
    const f = rnd() % 4;
    if (f === 0) return 'if o < ' + M + ' then\n' + L + '\nelse\n' + R + '\nend';
    if (f === 1) return 'if ' + M + ' > o then\n' + L + '\nelse\n' + R + '\nend';
    if (f === 2) return 'if not(o >= ' + M + ') then\n' + L + '\nelse\n' + R + '\nend';
    return 'if o >= ' + M + ' then\n' + R + '\nelse\n' + L + '\nend';
  };
  const tree = emit(0, n - 1);
  const guard = 'if o == nil or o >= ' + n + ' then\n' + errText + '\nend';
  const body =
    '  while true do\n' +
    '    _dtC = _dtC + 1\n' +
    '    if _dtZ then _dtZ = _dtZ - 1; if _dtZ <= 0 then return end end\n' +
    '    if _dtC >= _dtN then\n' +
    '      _dtC = 0\n' +
    '      if _dtChk() and not _dtZ then _dtZ = 7 + (_dtN % 3071) end\n' +
    '    end\n' +
    '    if pc > phEnd or pc < phLo then\n' +

    '      local _q = ((pc - 1) - (pc - 1) % _PHS) / _PHS + 1\n' +
    '      if P.phdec then P.phdec(_q) end\n' +
    '      phLo = (_q - 1) * _PHS + 1\n' +
    '      phEnd = _q * _PHS\n' +
    '      if phEnd > P.nc then phEnd = P.nc end\n' +
    '    end\n' +
    '    local o = CO[pc]\n' +
    '    local a = CA[pc]\n' +
    '    local b = CB[pc]\n' +
    '    local c = CC[pc]\n' +
    '    local d = CD and CD[pc] or 0\n' +
    '    local _tpc = pc\n' +
    '    pc = pc + 1\n' +
    '    if _TRC then print("T", _tpc, o) end\n' +
    '    ' + guard + '\n' +
    '    ' + tree + '\n' +
    '  end\nend';
  return lua.slice(0, hIdx) + body + lua.slice(chainEnd + endMark.length);
}


// Cola de entrada del loader: Motor 1 usa la forma setmetatable({...}):vp()(...) en una
// sola linea; los demas motores conservan la llamada directa. La tabla lleva un par de
// valores de relleno por semilla y vp se resuelve por el __index, nunca queda en la tabla.
function splitEntryTail(opts, BT, ET) {
  if (opts.engine !== 1) return 'return ' + ET + '(' + BT + ', ...)';
  let s = (opts.seed ^ 0x7f3a91d2) >>> 0;
  const j1 = s % 9973, j2 = (s >>> 7) % 104729;
  return 'return setmetatable({' + BT + ',' + j1 + ',' + j2 + '},{__index={vp=function(_s,...) return ' + ET + '(' + BT + ', ...) end}}):vp(...)';
}

function entryTail(opts) {
  const cx0 = opts.lazyCode ? '0, ' : '';
  if (opts.engine !== 1) return 'return _run(1, {}, ' + cx0 + '...)';
  let s = (opts.seed ^ 0x7f3a91d2) >>> 0;
  const j1 = s % 9973, j2 = (s >>> 7) % 104729;
  return 'return setmetatable({' + j1 + ',' + j2 + '},{__index={vp=function(_s,...) return _run(...) end}}):vp(1, {}, ' + cx0 + '...)';
}


// prechecks de entorno: en sandbox, emulador o dump el payload no ejecuta nada.
// Return silencioso al inicio del chunk, antes de cualquier escritura en _G:
// la salida queda vacia y los valores nil. Orden y sondas barajados por build;
// sondas señuelo que no gobiernan nada para ensuciar el analisis estatico.
function pcBlock(seed, split, B, opts) {
  if (split || opts.precheck === false || process.env.VANTOBF_NOPRECHECK === '1') return '';
  let s = (seed ^ 0x1d3b5f07) >>> 0;
  const rnd = () => { s = (s * 1103515245 + 12345) >>> 0; return s / 4294967296; };
  const shuffle = (arr) => { for (let i = arr.length - 1; i > 0; i--) { const j = Math.floor(rnd() * (i + 1)); const t = arr[i]; arr[i] = arr[j]; arr[j] = t; } return arr; };
  const fatal = shuffle([
    `pcall(function() if typeof(game) ~= ${B('Instance')} or game[${B('ClassName')}] ~= ${B('DataModel')} then return end _pq1 = 1 end)`,
    `pcall(function() if not (typeof(game) == ${B('Instance')}) or not game[${B('IsA')}](game, ${B('DataModel')}) then return end _pq1 = 1 end)`,
    `pcall(function() if type(game[${B('GetService')}]) ~= ${B('function')} then return end _pq2 = 1 end)`,
    `pcall(function() if type(wait) ~= ${B('function')} and type(task) ~= ${B('table')} then return end _pq3 = 1 end)`,
    // debug.info es de Luau: en Lua 5.x el sandbox tipico no la tiene, y un stub
    // estilo debug.getinfo devuelve tabla, no numero, en la lectura de linea.
    `pcall(function() if type(debug) ~= ${B('table')} or type(debug.info) ~= ${B('function')} then return end if type(debug.info(1, ${B('l')})) ~= ${B('number')} then return end _pq4 = 1 end)`,
    // os.clock debe avanzar de verdad: un stub constante queda exactamente igual
    `pcall(function() local _pt = os.clock() local _ps = 0 for _pi = 1, 200000 do _ps = _ps + _pi end local _pu = os.clock() if type(_pt) ~= ${B('number')} or type(_pu) ~= ${B('number')} or _pu <= _pt or _pu - _pt > 1 then return end _pq5 = 1 end)`,
    // buffer es un tipo propio de Luau: ni Lua 5.x ni un stub de tablas lo pasan
    `pcall(function() if typeof(buffer.new(8)) ~= ${B('buffer')} then return end _pq6 = 1 end)`,
  ]);
  const decoys = shuffle([
    `pcall(function() if type(getgenv) == ${B('function')} then _pqd = _pqd + 1 end end)`,
    `pcall(function() if typeof(game) == ${B('Instance')} and type(game[${B('JobId')}]) == ${B('string')} then _pqd = _pqd + 3 end end)`,
    `pcall(function() if type(hookfunction) == ${B('function')} then _pqd = _pqd + 7 end end)`,
    `pcall(function() if type(debug.traceback) == ${B('function')} then _pqd = _pqd + 2 end end)`,
    `pcall(function() if type(debug.info(2, ${B('f')})) == ${B('function')} then _pqd = _pqd + 5 end end)`,
    `pcall(function() if pcall(debug.info, 400, ${B('l')}) then _pqd = _pqd + 11 end end)`,
  ]).slice(0, 3 + (seed % 3));
  const junk1 = 31 + (seed % 89), junk2 = 7 + (seed % 13), junk3 = 3 + (seed % 11);
  return `do
  local _pq1, _pq2, _pq3, _pqd = 0, 0, 0, 0
  local _pqj = (${junk1} * ${junk2}) % ${junk3 + 97}
  ${fatal.join('\n  ')}
  ${decoys.join('\n  ')}
  if _pq1 ~= 1 or _pq2 ~= 1 or _pq3 ~= 1 or _pq4 ~= 1 or _pq5 ~= 1 or _pq6 ~= 1 then return end
  if _pqd > 1048576 then return end
  if _pqj < 0 then return end
end
`;
}

// Chequeos de entorno como parte del payload: se compilan a bytecode VM y viajan
// dentro del dato cifrado. El runtime ya no los lleva en texto, asi un analizador
// del fuente del runtime no tiene ninguna llamada de Roblox que reconstruir.
export function checkPayload(seed, mode) {
  const VX = 2 + (seed % 5), VY = -3 - (seed % 7), VZ = 4 + (seed % 3);
  const WX = -1 - (seed % 4), WY = 5, WZ = 2 + (seed % 5);
  const SX = VX + WX, DZ = VZ - WZ, DOT = VX * WX + VY * WY + VZ * WZ;
  const TWDUR = (0.1 + (seed % 40) / 100).toFixed(2);
  const CHN = 'ae' + (seed % 46657).toString(36) + 'z';
  const msg = JSON.stringify(TAMPER_MSG);
  return `do
local _bad = false
pcall(function()
  if typeof(game) ~= "Instance" then return end
  if game.ClassName ~= "DataModel" then return end
  local _pc
  local function gp()
    if _pc == nil then
      local o, v = pcall(Instance.new, "Part")
      _pc = (o and v) or false
    end
    if _pc then return _pc end
  end
  local function c1()
    local o, s = pcall(game.GetService, game, "Players")
    if o and s and s:GetPlayerFromCharacter(workspace) ~= nil then _bad = true end
  end
  local function c2()
    local o, s = pcall(game.GetService, game, "GuiService")
    if not (o and s) then return end
    local p = gp()
    if not p then return end
    local pr = s.SelectedObject
    local a = pcall(function() s.SelectedObject = p end)
    if a then
      _bad = true
      pcall(function() s.SelectedObject = pr end)
    end
  end
  local function c3()
    local o, s = pcall(game.GetService, game, "TweenService")
    if not (o and s) then return end
    local p = gp()
    if not p then return end
    local o2, i = pcall(TweenInfo.new, ${TWDUR})
    if not (o2 and i) then return end
    local o3, g = pcall(function() return s:Create(p, i, { Transparency = 1 }) end)
    if not (o3 and g) then return end
    pcall(function() g:Destroy() end)
    local bl = { Position = "not a Vector3", CFrame = true, Transparency = "not a number" }
    for k, v in pairs(bl) do
      local o4, bt = pcall(function() return s:Create(p, i, { [k] = v }) end)
      if o4 then
        _bad = true
        if bt then pcall(function() bt:Destroy() end) end
      end
    end
  end
  local function c4()
    local o, f = pcall(Instance.new, "Folder")
    if not (o and f) then return end
    local o2, c = pcall(Instance.new, "Folder")
    if not (o2 and c) then return end
    local nm = "${CHN}"
    c.Name = nm
    c.Parent = f
    if f:FindFirstChild(nm) ~= c or c.Parent ~= f or c:IsA("Folder") ~= true then _bad = true end
    local o3, cl = pcall(function() return f:Clone() end)
    if o3 then
      if not cl then _bad = true else
        local cc = cl:FindFirstChild(nm)
        if cl == f or not cc or cc == c or cc.Parent ~= cl then _bad = true end
      end
      pcall(function() cl:Destroy() end)
    end
    pcall(function() c:Destroy() end)
    pcall(function() f:Destroy() end)
  end
  local function c5()
    local a = Vector3.new(${VX}, ${VY}, ${VZ})
    local b = Vector3.new(${WX}, ${WY}, ${WZ})
    if (a + b).X ~= ${SX} or (a - b).Z ~= ${DZ} or a:Dot(b) ~= ${DOT} then _bad = true end
  end
  local function c6()
    if typeof(Vector3.new(1, 1, 1)) ~= "Vector3" then _bad = true end
    local p = gp()
    if p and (p.ClassName ~= "Part" or p:IsA("BasePart") ~= true) then _bad = true end
  end
  pcall(c1) pcall(c2) pcall(c3) pcall(c4) pcall(c5) pcall(c6)
end)
if _bad then error(${msg}, 0) end
end
`;
}

export function emitRuntime(data, seed, ops, opts = {}) {
  // v7: la version del stream manda (runtime y datos no pueden discrepar). Con opMask,
  // los operandos se desenmascaran en el mismo descifrado de fase del opcode (_umop) y
  // se vuelven a cifrar al salir de fase (_rmop), igual que el opcode en v4.
  const opMaskOn = data.charCodeAt(0) >= 7;
  const shufV = (o) => (o < OP0_COUNT ? ops[o] : o);
  const setLua = (s) => [...s].map((o) => '[' + shufV(o) + ']=1').join(',');
  const GK = gKeysFor(seed);
  // constantes de los opcodes basura, derivadas de la semilla (por build): los handlers
  // consumen ademas estado runtime del loop (pc, _dtC, phLo/phEnd) para que el plegado
  // estatico no pueda evaluarlos sin ejecutar el script
  const JQ = (() => {
    let s = (Math.abs(Math.floor(seed)) ^ 0x4a554e4b) % 2147483646; if (!s) s = 1;
    const nx = () => { s = (s * 16807) % 2147483647; return s; };
    const m = () => (nx() % 1500000000) + 1000003;
    return { mod: nx() % 2 === 0 ? 2147483647 : 4294967291, m1: m(), m2: m(), m3: m(), m4: m(), m5: m(), m6: m(), g1: (nx() % 1000003) + 100, g2: (nx() % 1000003) + 100 };
  })();
  // v6: el burn puro corre aqui antes de descifrar nada; su valor mezcla la semilla
  // de claves. El build replica el mismo calculo (burnValue) para cifrar constantes.
  const HAS_BURN = !!opts.burnA;
  // v10: la clave de cifrado ya no viaja como literal en el output. Se emite como una
  // cadena de cierres con upvalues que nacen nil: el valor solo existe cuando el entry
  // corre, y un plegador estatico tiene que cruzar cierres y upvalues para hallarla.
  const KBASE = seed % 2147483647;
  let _cs = (seed ^ 0x6b657973) >>> 0;
  const _crnd = () => { _cs = (_cs * 1664525 + 1013904223) >>> 0; return _cs; };
  const M1C = 2147483629;
  const m1c = 101 + 2 * (_crnd() % 23118);
  const m2c = 101 + 2 * (_crnd() % 23118);
  const p1c = _crnd() % 2147483628;
  const p2c = _crnd() % 2147483628;
  const t1c = (p1c * m1c + p2c) % M1C;
  const p3c = (((KBASE - t1c * m2c) % 2147483647) + 2147483647) % 2147483647;
  const CHAIN_BLOCK = 'local _Kr, _K, _ka, _kb, _ki, _KO\n'
    + '_ka = function(v) return (v * ' + m1c + ' + ' + p2c + ') % ' + M1C + ' end\n'
    + '_kb = function(v) return (v * ' + m2c + ' + ' + p3c + ') % 2147483647 end\n'
    + '_ki = function() _Kr = _kb(_ka(' + p1c + ')); _K = _Kr; if _K <= 0 then _K = _K + 2147483646 end end\n'
    + '_ki()\n'
    + '_KO = _Kr % 251 + 7\n';
  // Valor de _KO que vera el runtime, con la misma aritmetica exacta (doubles):
  // las constantes de las ramas del despacho se enmascaran con el.
  const _koV = ((((p1c * m1c + p2c) % 2147483629) * m2c + p3c) % 2147483647) % 251 + 7;
  if (process.env.VANTOBF_DBGD) console.error('koV-build', _koV, 'seed', seed);
  const KEXPR = HAS_BURN ? '_BS' : '_K';
  const BURN_BLOCK = HAS_BURN ? 'local _BS\n'
    + 'do\n'
    + '  local _n = ' + opts.burnA + '\n'
    + '  local _x = 0\n'
    + '  while _n > 0 do\n'
    + '    _n = _n - 1\n'
    + '    _x = (_x + _n) % 2147483629\n'
    + '    _x = _x * 3 % 100003\n'
    + '  end\n'
    + '  _BS = (_Kr + _x) % 2147483647\n'
    + '  if _BS <= 0 then _BS = _BS + 2147483646 end\n'
    + 'end\n' : '';
  // ops: array nombreIdx -> opcode real
  const O = {};
  OP_NAMES.forEach((n, i) => { O[n] = ops[i]; });
  const PHS = phaseSpan(opts.keySeed || seed);
  const layers = opts.layers === 2 ? 2 : 1;
  if (process.env.NF_DEBUG) globalThis.__NF_RAW = data;
  // Compresion LZSS del blob (antes del cifrado, que mata la compresibilidad):
  // menos bytes de descarga y menos constante gigante para el compilador del executor.
  if (opts.compress !== false && data.length >= 2048) {
    const packed = lzEncode(data); // cabecera 'VLZ1' + largo original + stream
    if (packed.length < data.length - 8) data = packed;
  }
  // Sello de integridad del blob: magic 'V3NT' + checksum del blob comprimido.
  // El runtime lo verifica tras descifrar y antes de descomprimir; datos viejos
  // (sin sello) pasan igual para no romper scripts ya generados.
  const KS = opts.keySeed || seed;
  const cks0 = KS % 2147483647 <= 0 ? KS % 2147483647 + 2147483646 : KS % 2147483647;
  {
    let cs = cks0;
    for (let i = 0; i < data.length; i++) cs = (cs * 31 + (data.charCodeAt(i) & 255)) % 2147483647;
    data = String.fromCharCode(86, 51, 78, 84, (cs >>> 24) & 255, (cs >>> 16) & 255, (cs >>> 8) & 255, cs & 255) + data;
  }
  const seed2 = (KS * 7919) % 2147483647 || 1;
  const sbox1 = sboxFor(KS);
  const sbox2 = layers === 2 ? sboxFor(seed2) : null;
  // v7: keystream encadenado estilo CBC: cada byte en claro se mezcla en el estado del
  // LCG, asi el descifrado es estrictamente secuencial, no se puede saltar a un bloque
  // y un byte alterado corrompe todo lo que sigue. El runtime replica la misma aritmetica.
  const encLayer = (plain, sd, box) => {
    let s = sd % 2147483647; if (s <= 0) s += 2147483646;
    let t = '';
    for (let i = 0; i < plain.length; i++) {
      const q = plain.charCodeAt(i) & 255;
      s = (s * 16807) % 2147483647;
      t += String.fromCharCode(box[(q ^ (s % 256)) & 255]);
      s = (s + q) % 2147483647;
    }
    return t;
  };
  // Las capas se aplican en orden inverso al descifrado: la runtime aplica la
  // inversa de la caja-S de su pase y luego el XOR de ese mismo pase.
  let enc = data;
  if (layers === 2) enc = encLayer(enc, seed2, sbox2);
  enc = encLayer(enc, KS, sbox1);
  if (process.env.NF_DEBUG) {
    globalThis.__NF_DEBUG = { seed, layers, KS, seed2, enc, post: data, sbox1: sbox1.join(','), sbox2: sbox2 ? sbox2.join(',') : null, alpha: shuffledB64(seed), encLen: enc.length, postLen: data.length, raw0Len: globalThis.__NF_RAW ? globalThis.__NF_RAW.length : -1 };
  }
  const sinv1 = sboxInvLiteral(sbox1);
  const sinv2 = layers === 2 ? sboxInvLiteral(sbox2) : '';
  // ---- prologo anti-env + guardia: generado por semilla, sin texto legible ----
  const AEOFF = 37 + (seed % 71);
  let eh = (seed ^ 0x51ed270b) >>> 0;
  const E = (s) => {
    const parts = [];
    for (let i = 0; i < s.length; i++) {
      eh = (eh * 1664525 + 1013904223) >>> 0;
      const off = AEOFF + (eh % 13);
      parts.push((s.charCodeAt(i) - off) + '+' + off);
    }
    return 'string.char(' + parts.join(',') + ')';
  };
  // El mensaje de tampering es largo: un string.char() unico de ~460 argumentos
  // supera el limite de 255 registros al compilar el wrapper. Se parte y concatena.
  const TAMEXP = TAMPER_MSG.match(/[\s\S]{1,60}/g).map((p) => E(p)).join(' .. ');
  // Piscinas de los bloques senuelo: cada bloque construye SU tabla de cadenas en
  // ejecucion, desde una sola cadena cifrada troceada. Asi el deobf estatico ya no ve
  // game:GetService("Players") plegado: ve indices de tabla y una cadena de numeros.
  let BP = [], BPT = '_bt';
  const B = (s) => {
    const i = BP.indexOf(s);
    if (i >= 0) return BPT + '[' + (i + 1) + ']';
    BP.push(s);
    return BPT + '[' + BP.length + ']';
  };
  const withPool = (body) => {
    const joined = BP.join('\u0001');
    if (!joined) return 'do\n' + body + 'end';
    // El pool viaja XOR-cifrado con una cadena LCG que solo existe al ejecutar el
    // bucle: el deobf estatico ve numeros y una cadena, nunca las cadenas plegadas.
    let k0 = (seed ^ 1541761333) >>> 0;
    const enc = [];
    for (let i = 0; i < joined.length; i++) {
      k0 = (k0 * 48271 + 11) % 2147483647;
      enc.push(joined.charCodeAt(i) ^ (k0 % 256));
    }
    const exp = [];
    for (let i = 0; i < enc.length; i += 60) exp.push('string.char(' + enc.slice(i, i + 60).join(',') + ')');
    return ('do\n  local ' + BPT + ' = {}\n  do\n'
      + '    local _bk = bit32.bxor(' + (seed >>> 0) + ', 1541761333)\n'
      + '    local _enc = ' + exp.join(' .. ') + '\n'
      + '    local _bs = {}\n'
      + '    for _bi2 = 1, #_enc do _bk = (_bk * 48271 + 11) % 2147483647; _bs[_bi2] = string.char(bit32.bxor(string.byte(_enc, _bi2), _bk % 256)) end\n'
      + '    local _bp = table.concat(_bs)\n'
      + '    local _bi = 0\n'
      + '    for _bw in string.gmatch(_bp, "([^" .. string.char(1) .. "]+)") do _bi = _bi + 1; ' + BPT + '[_bi] = _bw end\n'
      + '  end\n' + body + 'end');
  };
  // E2: igual que E pero determinista por (seed, string, posicion): el mismo
  // string codifica igual en el engine y en el data aunque se llene en otro orden.
  const E2 = (s) => {
    const parts = [];
    for (let i = 0; i < s.length; i++) {
      const h = ((seed ^ ((i + 1) * 2654435761)) ^ (s.length * 40503)) >>> 0;
      const off = AEOFF + (h % 13);
      parts.push((s.charCodeAt(i) - off) + '+' + off);
    }
    return 'string.char(' + parts.join(',') + ')';
  };
  let th = (seed ^ 0x9e3779b9) >>> 0;
  const trnd = () => { th = (th * 1664525 + 1013904223) >>> 0; return th; };
  const usedToks = new Set(['_NX','_x','_S0','_S','_blob','_pos','_u8','_uv','_sv','_str','_de','_k','_P','_proto','_pack','_unpack','_band','_bor','_bxor','_shl','_shr','_run','_cf','_ver','_pass','_j1','_j2','_i','_exp','_v','b32']);
  const newTok = () => { let t; do { t = '_' + (trnd() % 2176782336).toString(36); } while (usedToks.has(t)); usedToks.add(t); return t; };
  const T = {};
  for (const b of ['st','mk','pc','gp','ck','ex','gv','en','at','atm','atc','atk','atrot','ael','aelm','msg','j1','j2','j3','j4','j5','j6','j7','tz','c1','c2','c3','c4','c5','c6','fp','dc','jx']) T[b] = newTok();
  const LZT = newTok();
  const KICKS = ['Obfuscated, please do not unobfuscate it', "Obfuscated script, don't deobfuscate", 'Nice try lol', 'Not for you', 'Stay out'];
  const KICK = KICKS[seed % KICKS.length];
  BP = []; BPT = '_bta';
  // ---- capa anti-deobf: despacho con claves computadas en runtime + basura adaptada ----
  // nivel de basura: script pesado (muchas callbacks, ejecucion lenta) = menos; liviano = mas
  const JL = opts.junkLevel || 1;
  const SEEDN = seed % 999983;
  const MT = newTok();
  const MKSPAN = 199, MKBASE = 2;
  const NCHAIN = JL >= 3 ? 5 : JL === 2 ? 3 : 2;
  // la trayectoria de _q se simula aqui: cada paso del laberinto se coloca en la clave
  // que el runtime alcanza tras su aritmetica; un analizador estatico tiene que
  // ejecutar la cadena completa para saber que entrada de la tabla es real
  const STEPS = [];
  const realKeys = [];
  let simQ = SEEDN;
  for (let si = 0; si < NCHAIN; si++) {
    realKeys.push((simQ % MKSPAN) + MKBASE);
    const m = si % 2 === 0 ? 48271 : 16807;
    const c = 11 + ((seed + si * 7919) % 89);
    const iters = si % 2 === 0 ? 2 : 3;
    for (let k = 0; k < iters; k++) simQ = (simQ * m + c) % 2147483647;
    STEPS.push({ m, c, iters });
  }
  const usedK = new Set(realKeys);
  const trapKeys = [];
  for (let tk = MKBASE; tk < MKBASE + MKSPAN && trapKeys.length < NCHAIN + 2; tk++) {
    if (!usedK.has(tk)) { usedK.add(tk); trapKeys.push(tk); }
  }
  const mazeLines = [];
  mazeLines.push(`  local ${T.msg} = "Obfuscated, please do not unobfuscate it"`);
  // trampa de timing: 200k sumas tardan ~1-3ms en cualquier dispositivo real;
  // umbral 0.5s solo lo pisa un sandbox instrumentado. Responde con error, nunca cuelga.
  mazeLines.push(`  do`);
  mazeLines.push(`    local _t0 = (os and os.clock) and os.clock() or 0`);
  mazeLines.push(`    local _cal = 0`);
  mazeLines.push(`    for _i = 1, 200000 do _cal = _cal + _i end`);
  mazeLines.push(`    if (((os and os.clock) and os.clock() or 0) - _t0) > 0.5 then error(${T.msg}, 0) end`);
  mazeLines.push(`  end`);
  mazeLines.push(`  local function ${T.tz}() while true do if ${T.msg}:find('unobfuscate', 1, true) then break end ${T.msg} = ${T.msg} .. '!' end error(${T.msg}, 0) end`);
  // basura semantica: nombres creibles, logica plausible, nunca se llama
  const SEMNAMES = ['_verifySession', '_loadConfig', '_initRenderer', '_syncProfile', '_checkEntitlements'];
  const semA = SEMNAMES[seed % SEMNAMES.length];
  let semB = SEMNAMES[(seed >>> 5) % SEMNAMES.length];
  if (semB === semA) semB = SEMNAMES[((seed >>> 5) + 1) % SEMNAMES.length];
  mazeLines.push(`  local function ${semA}(id, salt)`);
  mazeLines.push(`    local h = 0`);
  mazeLines.push(`    for i = 1, #id do h = (h * 31 + id:byte(i)) % 4294967296 end`);
  mazeLines.push(`    return bit32.bxor(h, salt % 4294967295) == 3735928559`);
  mazeLines.push(`  end`);
  if (JL >= 2) {
    mazeLines.push(`  local function ${semB}(key, iv)`);
    mazeLines.push(`    local st = {}`);
    mazeLines.push(`    for i = 1, 16 do st[i] = bit32.bxor(key:byte(i) or 0, iv:byte(i % #iv + 1) or 0) end`);
    mazeLines.push(`    for r = 1, 4 do for i = 1, 16 do st[i] = (st[i] * 7 + r * 131) % 251 end end`);
    mazeLines.push(`    return table.concat(st)`);
    mazeLines.push(`  end`);
  }
  // huella del entorno: en un sandbox _G difiere y la "clave" decodifica basura distinta
  mazeLines.push(`  local ${T.fp} = 0`);
  mazeLines.push(`  pcall(function() for _k, _ in pairs(_G or {}) do ${T.fp} = (${T.fp} + #tostring(_k)) % 65521 end end)`);
  mazeLines.push(`  local function ${T.dc}(_s)`);
  mazeLines.push(`    local _o = {}`);
  mazeLines.push(`    for _i = 1, #_s do _o[_i] = string.char(bit32.bxor(_s:byte(_i), (${T.fp} + _i) % 128)) end`);
  mazeLines.push(`    return table.concat(_o)`);
  mazeLines.push(`  end`);
  // trampa quine: un string cifrado que al decodificar referencia otro load()
  const QSRC = `local _g = type(load) == 'function' and load("local _h = 0 while _h < 2 do _h = _h + 1 end return _h") or nil if _g then pcall(_g) end`;
  mazeLines.push(`  pcall(function()`);
  mazeLines.push(`    local _q2 = type(load) == 'function' and load(${E2(QSRC)}) or nil`);
  mazeLines.push(`    if _q2 then pcall(_q2) end`);
  mazeLines.push(`  end)`);
  // despacho del laberinto: entradas reales en claves que solo el runtime conoce,
  // trampas rellenan el resto de la tabla
  mazeLines.push(`  local ${MT} = {}`);
  for (let si = 0; si < NCHAIN; si++) {
    const st = STEPS[si];
    const isLast = si === NCHAIN - 1;
    mazeLines.push(`  ${MT}[${realKeys[si]}] = function(_q)`);
    mazeLines.push(`    local _n = 0`);
    mazeLines.push(`    while true do`);
    mazeLines.push(`      _n = _n + 1`);
    mazeLines.push(`      _q = (_q * ${st.m} + ${st.c}) % 2147483647`);
    mazeLines.push(`      if _n >= ${st.iters} then ${isLast ? 'return _q' : `return ${MT}[_q % ${MKSPAN} + ${MKBASE}](_q)`} end`);
    mazeLines.push(`    end`);
    mazeLines.push(`  end`);
  }
  for (const tk of trapKeys) {
    mazeLines.push(`  ${MT}[${tk}] = function(_q)`);
    mazeLines.push(`    local _n = 0`);
    mazeLines.push(`    while _n < 3 do`);
    mazeLines.push(`      _n = _n + 1`);
    mazeLines.push(`      _q = (_q * 31 + _n * 17) % 100003`);
    mazeLines.push(`    end`);
    mazeLines.push(`    return _q`);
    mazeLines.push(`  end`);
  }
  if (JL >= 2) {
    mazeLines.push(`  local function ${T.j6}(_s)`);
    mazeLines.push(`    while true do`);
    mazeLines.push(`      local _h = 0`);
    mazeLines.push(`      for _i = 1, #_s do _h = (_h * 131 + _s:byte(_i)) % 4294967291 end`);
    mazeLines.push(`      if _h == 4294967290 then break end`);
    mazeLines.push(`      _s = _s:sub(2) .. _s:sub(1, 1)`);
    mazeLines.push(`      if #_s > 64 then break end`);
    mazeLines.push(`    end`);
    mazeLines.push(`  end`);
  }
  if (JL >= 3) {
    mazeLines.push(`  local function ${T.j7}(_z)`);
    mazeLines.push(`    while true do`);
    mazeLines.push(`      _z = (_z * 65539) % 2147483648`);
    mazeLines.push(`      if _z < 0 then break end`);
    mazeLines.push(`    end`);
    mazeLines.push(`  end`);
  }
  mazeLines.push(`  local ${T.jx} = ${T.dc}(${E2('hyperium-9187')})`);
  mazeLines.push(`  pcall(${semA}, ${T.jx}, ${SEEDN % 251})`);
  const JUNK_BLOCK = mazeLines.join('\n');
  const JUNK_CALL = `  pcall(${MT}[${realKeys[0]}], ${SEEDN})`;
  const AE_IN = `
${JUNK_BLOCK}
${JUNK_CALL}
`;
  const AE = withPool(AE_IN);
  BP = []; BPT = '_btb';
  const GD_IN = `
  local ${T.ex} = ${B(opts.guard || '')}
  local ${T.gv}
  pcall(function() if type(getgenv) == ${B('function')} then ${T.gv} = rawget(getgenv(), ${B('HYPER')} .. ${B('IUM_RUN')}) end end)
  if ${T.gv} ~= ${T.ex} then pcall(function() ${T.gv} = rawget(_G, ${B('HYPER')} .. ${B('IUM_RUN')}) end) end
  if ${T.gv} ~= ${T.ex} then
    pcall(function()
      if typeof(game) ~= ${B('Instance')} or game[${B('ClassName')}] ~= ${B('DataModel')} then return end
      local s = game[${B('GetService')}](game, ${B('Players')})
      local lp = s[${B('LocalPlayer')}]
      if not lp and s[${B('GetPlayers')}] then local l = s[${B('GetPlayers')}](s); lp = l[1] end
      if lp and lp[${B('Kick')}] then lp[${B('Kick')}](lp, ${B(KICK)}) end
    end)
    pcall(function() warn(${B(KICK)}) end)
    ${LT ? "print('[GATE-1]');" : ""}error(${TAMEXP}, 0)
  end
`;
  const GD = withPool(GD_IN);
  // ---- anti-tamper: ganchos de depuracion, canarios de funciones nucleo y globals reemplazadas, ANTES de descifrar ----
  BP = []; BPT = '_btc';
  // ---- floor_v6: init en el motor + verificaciones contra la floor nativa ----
  const V6_PFX = 'v6' + ((trnd() % 1679616).toString(36)) + ((trnd() % 1679616).toString(36));
  const V6_REN = floorV6Tpl().replace(/\b_[A-Za-z][A-Za-z0-9_]*\b/g, (m) => (m === '_G' || m === '_ENV' || m === '_VERSION') ? m : '_' + V6_PFX + m.slice(1));
  const V6_LUA = V6_REN.replace(/\$\{B\("((?:[^"\\]|\\.)*)"\)\}/g, (m, s) => B(JSON.parse('"' + s + '"')));
  const V6_FNAME = '_' + V6_PFX + 'floor';
  const V6_MNAME = '_' + V6_PFX + 'floorMeta';
  const tokV6ok = newTok();
  const tokV6c = newTok();
  const V6_SEC =
    '  local ' + tokV6ok + ', ' + V6_FNAME + ', ' + V6_MNAME + ' = pcall(function()\n' +
    V6_LUA + '\n' +
    '  return ' + V6_FNAME + ', ' + V6_MNAME + '\n' +
    '  end)\n' +
    '  pcall(function()\n' +
    '    if not ' + tokV6ok + ' or type(' + V6_FNAME + ') ~= ' + B('function') + ' or type(' + V6_MNAME + ') ~= ' + B('table') + ' then return end\n' +
    '    local ' + tokV6c + ' = { 7.9, -2.5, 0.1 + 0.2, -100.5, -0.5, 4503599627370496.5 }\n' +
    '    for _ = 1, #' + tokV6c + ' do\n' +
    '      if math.floor(' + tokV6c + '[_]) ~= ' + V6_FNAME + '(' + tokV6c + '[_]) then ' + T.atm + '() end\n' +
    '    end\n' +
    '    if type(' + V6_MNAME + '.checkEnvSig) == ' + B('function') + ' and not ' + V6_MNAME + '.checkEnvSig() then ' + T.atm + '() end\n' +
    '  end)\n';
  // canarios: el orden y el paso de rotacion varian por build
  const CANARIES = [
    `function() return string.rep('ab', 3) == 'ababab' end`,
    `function() return string.byte('B', 1) == 66 and string.char(86) == 'V' end`,
    `function() return string.sub(${B('VLZ1')}, 1, 4) == ${B('VLZ1')} end`,
    `function() return table.concat({ 'a', 'b' }, '-') == 'a-b' end`,
    `function() return math.floor(1501/190) == 7 end`,
    `function() return ${B('hyperium')}:upper() == ${B('HYPERIUM')} and ${B('hyperium')}:sub(2, 3) == ${B('yp')} end`,
    `function() return type(type) == 'function' and type(pairs) == 'function' and type(select) == 'function' end`,
    `function() return tostring(1) == '1' and tonumber('42') == 42 end`,
    `function() local ok, r = pcall(function(a, b) return a + b end, 2, 3) return ok and r == 5 end`,
    `function() local ok, e = pcall(function() error({ m = 'Xq7' }) end) return ok == false and e.m == 'Xq7' end`,
    `function() local c = 0 for k in pairs({ a = 1, b = 2 }) do c = c + 1 end return c == 2 end`,
    `function() local c = 0 for i, v in ipairs({ 10, 20, 30 }) do c = c + 1 end return c == 3 end`,
    `function() local t = { 1, 3 } table.insert(t, 2, 2) table.remove(t, 1) return t[1] == 2 and t[2] == 3 end`,
    `function() local t = {} rawset(t, 'k', 5) return rawget(t, 'k') == 5 end`,
    `function() local mt = {} local t = setmetatable({}, mt) return getmetatable(t) == mt and getmetatable(setmetatable({}, nil)) == nil end`,
    `function() return string.format('%d', 7) == '7' and string.find('hello', 'l') == 3 and string.gsub('aaa', 'a', 'b') == 'bbb' end`,
    `function() local it = string.gmatch('a1b2', '%d') return it() == '1' and it() == '2' end`,
    `function() return select('#', 1, 2) == 2 and math.random(1, 1) == 1 end`,
    `function() return bit32 and bit32.bxor(12, 10) == 6 and bit32.bnot(0) == 4294967295 end`,
    `function() return string.reverse('abc') == 'cba' and string.len('abcd') == 4 end`,
    `function() return math.max(3, 9) == 9 and math.min(3, 9) == 3 and math.abs(-7) == 7 end`,
    `function() return math.floor(-25/10) == -3 and math.huge > 1e308 end`,
    `function() return string.format('%s,%d', 'ab', 5) == 'ab,5' end`,
    `function() local t = { 3, 1, 2 } table.sort(t) return t[1] == 1 and t[3] == 3 end`,
    `function() return tostring(nil) == 'nil' and tonumber('0x10') == 16 end`,
    `function() return type(rawequal) == 'function' and rawequal(1, 1) == true end`,
    `function() if type(debug) ~= 'table' or type(debug.getinfo) ~= 'function' then return true end for _, f in ipairs({ string.char, string.byte, string.format, table.concat }) do local d = debug.getinfo(f) if type(d) == 'table' and d.what == ${B('Lua')} then return false end end return true end`,
    `function() local mt = getmetatable('') if type(mt) ~= 'table' or type(mt.__index) ~= 'table' then return true end return mt.__index == string end`,
    `function() if type(table.pack) ~= 'function' or type(table.unpack) ~= 'function' then return true end local p = table.pack(7, 8, 9) return p.n == 3 and select('#', table.unpack(p)) == 3 end`
  ];
  const CSTRIDE = 2 + (trnd() % 3);
  for (let ci2 = CANARIES.length - 1; ci2 > 0; ci2--) { const cj2 = trnd() % (ci2 + 1); const ct2 = CANARIES[ci2]; CANARIES[ci2] = CANARIES[cj2]; CANARIES[cj2] = ct2; }

  const AT_IN = `
  local ${T.at} = false
  local function ${T.atm}() ${LT ? "" : `${T.at} = true pcall(function() rawset(_G, ${E2(GK.atP)}, (math.floor(os.clock() * 1e6) % 2147483646) + 1) end)`} end
  pcall(function()
    if type(debug) == ${B('table')} and type(debug.gethook) == ${B('function')} then
      local h = debug.gethook()
      local th = type(h)
      if th == ${B('function')} or th == ${B('thread')} then ${T.atm}() end
    end
  end)
  local ${T.atc} = {
    ${CANARIES.join(',\n    ')}
  }
${V6_SEC}  local ${T.atrot} = 0
  local function ${T.atk}()
    ${T.atrot} = ${T.atrot} + 1
    if ${T.atrot} % ${CSTRIDE} ~= 0 then return end
    local ok, res = pcall(${T.atc}[(${T.atrot} / ${CSTRIDE} - 1) % #${T.atc} + 1])
    if not ok or res ~= true then ${T.atm}() end
  end
  for i = 1, math.ceil(#${T.atc} / ${CSTRIDE}) do ${T.atk}() end
`;
  const AT = withPool(AT_IN);
  // ---- anti env logger (estilo LuaUObfuscator/Luraph): canario de errores y _G sin ganchos ----
  BP = []; BPT = '_btd';
  const AEL_IN = `
  local ${T.ael} = false
  pcall(function()
    local ${T.aelm} = function() ${T.ael} = true end
    local _nv
    local okc = pcall(function() return _nv + 1 end)
    if okc then ${T.aelm}() end
    if type(_G) == 'table' and type(rawget) == 'function' then
      for _gn = 1, 5 do
        local _gname = ({ ${B('print')}, ${B('warn')}, ${B('game')}, ${B('workspace')}, ${B('task')} })[_gn]
        local _rv = rawget(_G, _gname)
        if _rv ~= nil and _rv ~= _G[_gname] then ${T.aelm}() end
      end
    end
    if type(_G) == 'table' and type(getmetatable) == 'function' then
      local mtg = getmetatable(_G)
      if type(mtg) == 'table' and type(mtg.__index) == 'function' and type(mtg.__newindex) == 'function' then ${T.aelm}() end
    end
    if type(_G) == 'table' and type(rawget) == 'function' then
      local _mks = { ${B('__httplog')}, ${B('_HTTPLOG')}, ${B('__http_spy')}, ${B('__httpspy')}, ${B('__spy_active')}, ${B('_SPY_HOOK')}, ${B('__sandbox_hook')}, ${B('_SANDBOX_HOOK')} }
      for _mi = 1, #_mks do
${LT ? '        print("[DBG-PR] probe " .. tostring(_mks[_mi]))\n' : ''}        if rawget(_G, _mks[_mi]) ~= nil then ${T.aelm}() end
      end
    end
  end)
${LT ? `  print("[DBG-PR] guard-done ael=" .. tostring(${T.ael}))\n` : ''}  if ${T.ael} then
    ${LT ? "print('[GATE-2]');" : ""}error(${TAMEXP}, 0)
  end
`;
  const AEL = withPool(AEL_IN);
  const ATX = AT + '\n' + AEL;
  const SPLIT = !!opts.split;
  // v6: el runtime de esta build lee a/b/c en el mismo orden que la serializacion escribio
  const FPN = ['a', 'b', 'c'];
  const FPR = ['_uv()', '_sv()', '_uv()'];
  const fp = opts.fieldPerm || [0, 1, 2];
  const fpNames = fp.map(f => FPN[f]).join(', ');
  const fpReads = fp.map(f => FPR[f]).join(', ');
  const STD_LOOP = `
  local _n = #_blob
  local _full = _n - _n % 8
  local _cnt = 0
  for _i = 1, _full, 8 do
    local b1, b2, b3, b4, b5, b6, b7, b8 = string.byte(_blob, _i, _i + 7)
    _S = _S * 16807 % 2147483647; local p1 = _bx(_SI[b1], _S % 256); _S = (_S + p1) % 2147483647
    _S = _S * 16807 % 2147483647; local p2 = _bx(_SI[b2], _S % 256); _S = (_S + p2) % 2147483647
    _S = _S * 16807 % 2147483647; local p3 = _bx(_SI[b3], _S % 256); _S = (_S + p3) % 2147483647
    _S = _S * 16807 % 2147483647; local p4 = _bx(_SI[b4], _S % 256); _S = (_S + p4) % 2147483647
    _S = _S * 16807 % 2147483647; local p5 = _bx(_SI[b5], _S % 256); _S = (_S + p5) % 2147483647
    _S = _S * 16807 % 2147483647; local p6 = _bx(_SI[b6], _S % 256); _S = (_S + p6) % 2147483647
    _S = _S * 16807 % 2147483647; local p7 = _bx(_SI[b7], _S % 256); _S = (_S + p7) % 2147483647
    _S = _S * 16807 % 2147483647; local p8 = _bx(_SI[b8], _S % 256); _S = (_S + p8) % 2147483647
    _cnt = _cnt + 1
    parts[_cnt] = string.char(p1, p2, p3, p4, p5, p6, p7, p8)
    if _YLD and _cnt % 32768 == 0 then _YLD() end
  end
  for _i = _full + 1, _n do
    _S = _S * 16807 % 2147483647
    local p9 = _bx(_SI[string.byte(_blob, _i)], _S % 256)
    _S = (_S + p9) % 2147483647
    _cnt = _cnt + 1
    parts[_cnt] = string.char(p9)
  end
  _blob = table.concat(parts)`;
  const G16 = `
    local c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16 = string.byte(_s, _i, _i + 15)
    local q1 = _NB[c1] * 262144 + _NB[c2] * 4096 + _NB[c3] * 64 + _NB[c4]
    local q2 = _NB[c5] * 262144 + _NB[c6] * 4096 + _NB[c7] * 64 + _NB[c8]
    local q3 = _NB[c9] * 262144 + _NB[c10] * 4096 + _NB[c11] * 64 + _NB[c12]
    local q4 = _NB[c13] * 262144 + _NB[c14] * 4096 + _NB[c15] * 64 + _NB[c16]
    local o1 = math.floor(q1 / 65536); local o2 = math.floor(q1 / 256) % 256; local o3 = q1 % 256
    local o4 = math.floor(q2 / 65536); local o5 = math.floor(q2 / 256) % 256; local o6 = q2 % 256
    local o7 = math.floor(q3 / 65536); local o8 = math.floor(q3 / 256) % 256; local o9 = q3 % 256
    local o10 = math.floor(q4 / 65536); local o11 = math.floor(q4 / 256) % 256; local o12 = q4 % 256
    _S = _S * 16807 % 2147483647; local p1 = _bx(_SI[o1], _S % 256); _S = (_S + p1) % 2147483647
    _S = _S * 16807 % 2147483647; local p2 = _bx(_SI[o2], _S % 256); _S = (_S + p2) % 2147483647
    _S = _S * 16807 % 2147483647; local p3 = _bx(_SI[o3], _S % 256); _S = (_S + p3) % 2147483647
    _S = _S * 16807 % 2147483647; local p4 = _bx(_SI[o4], _S % 256); _S = (_S + p4) % 2147483647
    _S = _S * 16807 % 2147483647; local p5 = _bx(_SI[o5], _S % 256); _S = (_S + p5) % 2147483647
    _S = _S * 16807 % 2147483647; local p6 = _bx(_SI[o6], _S % 256); _S = (_S + p6) % 2147483647
    _S = _S * 16807 % 2147483647; local p7 = _bx(_SI[o7], _S % 256); _S = (_S + p7) % 2147483647
    _S = _S * 16807 % 2147483647; local p8 = _bx(_SI[o8], _S % 256); _S = (_S + p8) % 2147483647
    _S = _S * 16807 % 2147483647; local p9 = _bx(_SI[o9], _S % 256); _S = (_S + p9) % 2147483647
    _S = _S * 16807 % 2147483647; local p10 = _bx(_SI[o10], _S % 256); _S = (_S + p10) % 2147483647
    _S = _S * 16807 % 2147483647; local p11 = _bx(_SI[o11], _S % 256); _S = (_S + p11) % 2147483647
    _S = _S * 16807 % 2147483647; local p12 = _bx(_SI[o12], _S % 256); _S = (_S + p12) % 2147483647
    _cnt = _cnt + 1
    parts[_cnt] = string.char(p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12)
    if _YLD and _cnt % 32768 == 0 then _YLD() end`;
  const G4 = `
    local a, b, c, d = string.byte(_s, _i, _i + 3)
    local q = _NB[a] * 262144 + _NB[b] * 4096 + _NB[c] * 64 + _NB[d]
    local o1 = math.floor(q / 65536); local o2 = math.floor(q / 256) % 256; local o3 = q % 256
    _S = _S * 16807 % 2147483647; local p1 = _bx(_SI[o1], _S % 256); _S = (_S + p1) % 2147483647
    _S = _S * 16807 % 2147483647; local p2 = _bx(_SI[o2], _S % 256); _S = (_S + p2) % 2147483647
    _S = _S * 16807 % 2147483647; local p3 = _bx(_SI[o3], _S % 256); _S = (_S + p3) % 2147483647
    _cnt = _cnt + 1
    parts[_cnt] = string.char(p1, p2, p3)`;
  const FUSED_LOOP = `
  local _cnt = 0
  if _bch then
    local function _bdec(_s)
      local _bl = #_s
      local _bg = _bl - _bl % 16
      for _i = 1, _bg, 16 do${G16}
      end
      for _i = _bg + 1, _bl, 4 do${G4}
      end
    end
    for _ci = 1, #_bch do _bdec(_bch[_ci]) end
  else
    local _bln = #_blob
    local _grp = _bln - _bln % 4
    local _b16 = _grp - _grp % 16
    local _s = _blob
    for _i = 1, _b16, 16 do${G16}
    end
    for _i = _b16 + 1, _grp, 4 do${G4}
    end
  end
  _blob = table.concat(parts)
  local _want = tonumber(_G and _G[${E2(GK.blobLen)}] or nil) or (${SPLIT ? 0 : enc.length})
  if _want > 0 then
    _blob = string.sub(_blob, 1, _want)
    if #_blob < _want then error(${E2('[Hyperium] el ejecutor cortó el blob: ')} .. #_blob .. ' de ' .. _want .. ' bytes', 0) end
  elseif _bln > 0 then
    local _est = math.floor(_bln / 4) * 3 - 2
    if #_blob < _est then error(${E2('[Hyperium] el ejecutor cortó el blob: ')} .. #_blob .. ' de ' .. _est .. ' bytes', 0) end
  end`;
  const LZ_MAGIC = E('VLZ1');
const LZD = `local function ${LZT}(_s)
  local _n = #_s
  local _o = {}
  local _p = 0
  local _i = 9
  while _i <= _n do
    local _f = string.byte(_s, _i)
    if not _f then break end
    _i = _i + 1
    local _fb = 8
    while _fb > 0 and _i <= _n do
      if _f % 2 == 1 then
        local _a = string.byte(_s, _i) or 0
        local _c = string.byte(_s, _i + 1) or 0
        _i = _i + 2
        local _off = _a + math.floor(_c / 16) * 256 + 1
        local _ln = _c % 16 + 3
        for _j = 1, _ln do
          _p = _p + 1
          _o[_p] = _o[_p - _off]
        end
      else
        _p = _p + 1
        _o[_p] = string.char(string.byte(_s, _i) or 0)
        _i = _i + 1
      end
      _f = math.floor(_f / 2)
      _fb = _fb - 1
    end
  end
  return table.concat(_o)
end`;
const DECR = `for _pass = 1, ${layers} do
  local parts = {}
  _S = _pass == 1 and _S0 or _S1
  local _SI = ${layers === 2 ? '_pass == 1 and _SI1 or _SI2' : '_SI1'}
${SPLIT ? `  if _pass == 1 then
${FUSED_LOOP}
  else
${STD_LOOP}
  end` : STD_LOOP}
end`;
  const ENTRY = `local function ${T.en}(_bld, ...)
${opts.guard ? GD + '\n' : ''}${ATX + '\n'}local _bln = 0
if type(_bld) == 'table' then
  _bch = _bld
  for _ci = 1, #_bch do _bln = _bln + #_bch[_ci] end
  local _b64want = tonumber(_G and _G[${E2(GK.b64Len)}] or nil) or ${b64Of(enc).length}
  if _bln < _b64want then error(${E2('[Hyperium] el ejecutor cortó el blob: ')} .. _bln .. ' de ' .. _b64want .. ' bytes', 0) end
else
  _blob = _bld
  _bln = #_bld
end
_ARGV = (...)
pcall(function() _EV = getfenv(1) end)
${DECR}
do
  local _m1, _m2, _m3, _m4, _w1, _w2, _w3, _w4 = string.byte(_blob, 1, 8)
  if _m1 == 86 and _m2 == 51 and _m3 == 78 and _m4 == 84 then
    local s = ${KEXPR}
    if s <= 0 then s = s + 2147483646 end
    local n = tonumber(_G and _G[${E2(GK.blobLen)}] or nil) or ${enc.length}
    local i = 9
    while i + 7 <= n do
      local b1, b2, b3, b4, b5, b6, b7, b8 = string.byte(_blob, i, i + 7)
      s = (s * 31 + b1) % 2147483647
      s = (s * 31 + b2) % 2147483647
      s = (s * 31 + b3) % 2147483647
      s = (s * 31 + b4) % 2147483647
      s = (s * 31 + b5) % 2147483647
      s = (s * 31 + b6) % 2147483647
      s = (s * 31 + b7) % 2147483647
      s = (s * 31 + b8) % 2147483647
      i = i + 8
    end
    while i <= n do
${LT ? 'print("[DBG-CK] hash blob len=" .. tostring(#_blob))\n' : ''}      s = (s * 31 + string.byte(_blob, i)) % 2147483647
      i = i + 1
    end
    if s ~= _w1 * 16777216 + _w2 * 65536 + _w3 * 256 + _w4 then
      ${LT ? "print('[GATE-3]');" : ""}error(${TAMEXP}, 0)
    end
    _blob = _blob:sub(9)
  end
end
if string.byte ~= _nSB or string.char ~= _nSC or string.sub ~= _nSS or table.concat ~= _nTC or math.floor ~= _nMF or os.clock ~= _nOC or tostring ~= _nTS or tonumber ~= _nTN or type ~= _nTY or select ~= _nSL or string.rep ~= _nSR or math.fmod ~= _nFM or rawget ~= _nRG or setmetatable ~= _nSM or getmetatable ~= _nGM or next ~= _nNX or (unpack or table.unpack) ~= _nUP then
  ${LT ? "print('[GATE-4]');" : ""}error(${TAMEXP}, 0)
end
${LT ? 'print("[DBG-CK] nat-ok")\n' : ''}do
  local _ahOk, _ahVal = pcall(function()
    if iscclosure and type(iscclosure) == 'function' then
      if iscclosure(string.byte) ~= true or iscclosure(string.char) ~= true or iscclosure(pcall) ~= true then return false end
    end
    local _cn = 0
    for _ in pairs({ xq = 1 }) do _cn = _cn + 1 end
    if _cn ~= 1 then return false end
    local _bq1, _bq2 = string.byte('AZ', 1, 2)
    if _bq1 ~= 65 or _bq2 ~= 90 then return false end
    if next({}, nil) ~= nil or rawequal(pairs, pairs) ~= true then return false end
    return true
  end)
  if not _ahOk or _ahVal == false then
    ${LT ? "print('[GATE-9]');" : ""}error(${TAMEXP}, 0)
  end
end
${LT ? 'print("[DBG-CK] pre-lz len=" .. tostring(#_blob))\n' : ''}if _blob:sub(1, 4) == ${LZ_MAGIC} then
  _blob = ${LZT}(_blob)
end
${LT ? 'print("[DBG-CK] post-lz len=" .. tostring(_blob and #_blob or 0))\n' : ''}_ver = _u8()
_CBC = _ver >= 8
${LT ? 'print("[DBG-CK] ver=" .. tostring(_ver))\n' : ''}_proto()
${LT ? 'print("[DBG-CK] proto-ok")\n' : ''}_blob = nil
${LT ? 'print("[DBG-CK] pre-run")\n' : ''}local _res = table.pack(_run(1, {}, ${opts.lazyCode ? '0, ' : ''}...))
return table.unpack(_res, 1, _res.n)
end
pcall(function() _G[${E2(GK.vm)}] = ${T.en} end)
pcall(function() if type(getgenv) == 'function' then rawset(getgenv(), ${E2(GK.vm)}, ${T.en}) end end)
pcall(function() local fe = getfenv and getfenv(0) if fe then fe[${E2(GK.vm)}] = ${T.en} end end)
pcall(function() _G[${E2(GK.ver)}] = 6 end)
pcall(function() if type(getgenv) == 'function' then rawset(getgenv(), ${E2(GK.ver)}, 6) end end)
pcall(function() local fe = getfenv and getfenv(0) if fe then fe[${E2(GK.ver)}] = 6 end end)`;
  const LZ_BLOCK = `local _kseed = ${KEXPR}
local _CH = {}
for _ci = 0, 255 do _CH[_ci] = string.char(_ci) end
local _LZMAX = 1024
local _o1, _o2 = {}, {}
local function _ks(P, idx)
  local v = P.k[idx]
  if type(v) ~= 'string' then return v end
  local kn = P.kn
  if not (kn and kn[idx]) then return v end
  local m = #v
  local base = (_kseed + P.id * 1000003 + idx * 31) % 2147483647
  if base <= 0 then base = base + 2147483646 end
  if kn[idx] == 1 then
    local s = _de(v, P.id, idx)
    if m > _LZMAX then
      P.k[idx] = s
      if not P.kd then P.kd = {} end
      P.kd[idx] = s
      kn[idx] = nil
      return s
    end
    local k1 = (base + 911) % 2147483647
    if k1 <= 0 then k1 = k1 + 2147483646 end
    local b = { string.byte(s, 1, #s) }
    local kk, o = k1, {}
    for j = 1, #s do
      kk = kk * 16807 % 2147483647
      o[j] = _CH[_bxor(b[j], kk % 256)]
    end
    P.k[idx] = table.concat(o, '', 1, #s)
    kn[idx] = 2
    return s
  end
  local n = kn[idx] - 1
  local k0 = (base + n * 911) % 2147483647
  if k0 <= 0 then k0 = k0 + 2147483646 end
  local k1 = (base + (n + 1) * 911) % 2147483647
  if k1 <= 0 then k1 = k1 + 2147483646 end
  local b1 = { string.byte(v, 1, m) }
  local o1, o2 = _o1, _o2
  local ka, kb2 = k0, k1
  for j = 1, m do
    ka = ka * 16807 % 2147483647
    kb2 = kb2 * 16807 % 2147483647
    local x = _bxor(b1[j], ka % 256)
    o1[j] = _CH[x]
    o2[j] = _CH[_bxor(x, kb2 % 256)]
  end
  local s = table.concat(o1, '', 1, m)
  P.k[idx] = table.concat(o2, '', 1, m)
  kn[idx] = n + 2
  return s
end`;

  let luaBase = `
local _NX = {${nibbleTableLiteral()}}
local _NB = {${b64TableLiteral(shuffledB64(seed))}}
local _bch
local function _x(a, b)
  return _NX[(a - a % 16) / 16 * 16 + (b - b % 16) / 16 + 1] * 16 + _NX[a % 16 * 16 + b % 16 + 1]
end
local _ARGV${SPLIT ? '' : ' = (...)'}
local _EV${SPLIT ? '' : `
pcall(function() _EV = getfenv(1) end)`}
local _GVX
pcall(function() if type(getgenv) == 'function' then _GVX = getgenv() end end)
local _LGN
local _LGF
local b32 = bit32
if b32 then
  local _bok, _br = pcall(b32.bxor, 85, 170)
  if not _bok or _br ~= 255 then b32 = nil end
end
local _bx = (b32 and b32.bxor) or _x
local function _band(x, y)
  if b32 then return b32.band(x, y) end
  local r, bv = 0, 1
  x = x % 4294967296; y = y % 4294967296
  for i = 1, 32 do
    local xb, yb = x % 2, y % 2
    if xb == 1 and yb == 1 then r = r + bv end
    x = (x - xb) / 2; y = (y - yb) / 2; bv = bv * 2
  end
  return r
end
local function _bor(x, y)
  if b32 then return b32.bor(x, y) end
  local r, bv = 0, 1
  x = x % 4294967296; y = y % 4294967296
  for i = 1, 32 do
    local xb, yb = x % 2, y % 2
    if xb == 1 or yb == 1 then r = r + bv end
    x = (x - xb) / 2; y = (y - yb) / 2; bv = bv * 2
  end
  return r
end
local function _bxor(x, y)
  if b32 then return b32.bxor(x, y) end
  local r, bv = 0, 1
  x = x % 4294967296; y = y % 4294967296
  for i = 1, 32 do
    local xb, yb = x % 2, y % 2
    if xb ~= yb then r = r + bv end
    x = (x - xb) / 2; y = (y - yb) / 2; bv = bv * 2
  end
  return r
end
local function _shl(x, n)
  if b32 then return b32.lshift(x, n) end
  if n <= 0 then return x % 4294967296 end
  if n >= 32 then return 0 end
  return (x % 4294967296) * 2 ^ n % 4294967296
end
local function _shr(x, n)
  if b32 then return b32.rshift(x, n) end
  if n <= 0 then return x % 4294967296 end
  if n >= 32 then return 0 end
  return math.floor((x % 4294967296) / 2 ^ n)
end
${CHAIN_BLOCK}${opts.junk ? `local _j1 = 0
do
  local _j2 = 7
  for _i = 1, 6 do _j2 = (_j2 * 31 + _i) % 2147483647 end
  if _j2 == 999999 then _j1 = _j2 end
end
` : ''}${BURN_BLOCK}local _nSB, _nSC, _nSS, _nTC, _nMF, _nOC = string.byte, string.char, string.sub, table.concat, math.floor, os.clock
${LT ? 'print("[DBG-CK] engine-start line=" .. tostring(debug.info(1, "l")))\n' : ''}local _nTS, _nTN, _nTY, _nSL, _nSR, _nFM, _nRG, _nSM, _nGM, _nNX, _nUP = tostring, tonumber, type, select, string.rep, math.fmod, rawget, setmetatable, getmetatable, next, unpack or table.unpack
${opts.lazyCode ? `
local _nPC, _nCR, _nCW, _nGF, _nSF, _nDSH, _nDGH = pcall, coroutine and coroutine.resume, coroutine and coroutine.wrap, getfenv, setfenv, nil, nil
if debug then _nDSH, _nDGH = debug.sethook, debug.gethook end
` : ''}
local _nWT = os.time
local _dOK = _nSB("AB", 1) == 65 and _nSC(86, 65, 78) == "VAN" and _nSS("ABCDEF", 2, 3) == "BC" and _nMF(4.7) == 4 and _nTC({ "1", "2" }, "-") == "1-2"
local _dC0 = _nOC()
local _dW0 = _nWT and _nWT() or 0
local _dAcc = 0
for _dI = 1, 3000 do _dAcc = _dAcc + _dI end
if (not _dOK) or _dAcc ~= 4501500 or (_nOC() - _dC0) > 0.5 or (_nWT and (_nWT() - _dW0) >= 2) then
  ${LT ? "print('[GATE-5]');" : ""}error(${TAMEXP}, 0)
end
local _S0 = (${KEXPR} % 2147483647)
if _S0 <= 0 then _S0 = _S0 + 2147483646 end
local _S1 = ((${KEXPR} * 7919) % 2147483647)
if _S1 == 0 then _S1 = 1 end
if _S1 <= 0 then _S1 = _S1 + 2147483646 end
local _dtC, _dtN = 0, 16384 + (_S0 % 16384)
local function _dtChk() ${LT ? "if true then return false end" : ""}
  if string.byte ~= _nSB or string.char ~= _nSC or string.sub ~= _nSS or table.concat ~= _nTC or math.floor ~= _nMF or os.clock ~= _nOC or tostring ~= _nTS or tonumber ~= _nTN or type ~= _nTY or select ~= _nSL or string.rep ~= _nSR or math.fmod ~= _nFM or rawget ~= _nRG or setmetatable ~= _nSM or getmetatable ~= _nGM or next ~= _nNX or (unpack or table.unpack) ~= _nUP then return true end
${opts.lazyCode ? `  if _nPC and pcall ~= _nPC then return true end
  if _nCR and coroutine.resume ~= _nCR then return true end
  if _nCW and coroutine.wrap ~= _nCW then return true end
  if _nGF and getfenv ~= _nGF then return true end
  if _nSF and setfenv ~= _nSF then return true end
  if debug and _nDSH and debug.sethook ~= _nDSH then return true end
  if debug and _nDGH and debug.gethook == _nDGH then
    local ok, h = pcall(debug.gethook)
    if ok and h ~= nil then return true end
  end
` : ''}
  if bit32 then local _bk, _bv = pcall(bit32.bxor, 12, 10) if not _bk or _bv ~= 6 then return true end end
  if string.format('%s,%d', 'ab', 5) ~= 'ab,5' or math.abs(-7) ~= 7 then return true end
  local _gfOK, _gfV = pcall(getfenv, 0)
  if _gfOK and type(_gfV) ~= 'table' then return true end
  if tonumber('0x10') ~= 16 or rawequal(1, 1) ~= true then return true end
  local c0 = _nOC()
  local acc = 0
  for i = 1, 800 do acc = acc + i end
  if acc ~= 320400 or (_nOC() - c0) > 0.5 then return true end
  return false
end
local function _mksb(sd)
  local sb, inv = {}, {}
  for i = 0, 255 do sb[i] = i end
  local t = _bxor(sd, 1396854616)
  for i = 255, 1, -1 do
    t = (t * 1664525 + 1013904223) % 4294967296
    local j = t % (i + 1)
    local tmp = sb[i]; sb[i] = sb[j]; sb[j] = tmp
  end
  for i = 0, 255 do inv[sb[i]] = i end
  return inv
end
local _sd2 = ((${KEXPR} * 7919) % 2147483647)
if _sd2 == 0 then _sd2 = 1 end
local _SI1 = _mksb(${KEXPR})${layers === 2 ? `
local _SI2 = _mksb(_sd2)` : ''}
local _S = _S0
local _YLD = nil
${ATX}
local _blob${SPLIT ? '' : ` = ${blobLua(enc, shuffledB64(seed))}
${DECR}`}
${LZD}
local _pos = 1
local function _u8() local v = string.byte(_blob, _pos); ${LT ? 'if v == nil then print("[DBG-PV] u8 oob pos=" .. tostring(_pos) .. " len=" .. tostring(#_blob)) end ' : ''}_pos = _pos + 1; return v end
local function _uv()
  local v, m = 0, 1
  while true do
    local b = string.byte(_blob, _pos); ${LT ? 'if b == nil then print("[DBG-PV] uv oob pos=" .. tostring(_pos) .. " len=" .. tostring(#_blob)) end ' : ''}_pos = _pos + 1
    v = v + (b % 128) * m
    if b < 128 then break end
    m = m * 128
  end
  return v
end
local function _sv()
  local v = _uv()
  local neg = v % 2
  v = (v - neg) / 2
  if neg == 1 then return -v - 1 end
  return v
end
local function _str()
  local len = _uv()
  local s = string.sub(_blob, _pos, _pos + len - 1)
  _pos = _pos + len
  return s
end
local _ver, _cf = 0, 0
local function _de(s, pid, idx)
  local n = #s
  if n == 0 then return '' end
  local k0 = (${KEXPR} + pid * 1000003 + idx * 31) % 2147483647
  if k0 <= 0 then k0 = k0 + 2147483646 end
  local F = string.byte(s, 1)
  if F <= 1 then
    local out, kk = {}, k0
    for j = 2, n do
      kk = kk * 16807 % 2147483647
      out[j - 1] = string.char(_bxor(string.byte(s, j), kk % 256))
    end
    return table.concat(out)
  end
  if n < 2 + 2 * F then return '' end
  local slot, off = {}, 2 + 2 * F
  for f = 1, F do
    local tag = string.byte(s, off)
    if tag < 1 or tag > F or off + 1 > n then return '' end
    local lf = string.byte(s, 2 * tag) + string.byte(s, 2 * tag + 1) * 256
    if lf == 0 or off + 1 + lf > n + 1 then return '' end
    local kf = (k0 + tag * 7919) % 2147483647
    if kf <= 0 then kf = kf + 2147483646 end
    local kk, frag = kf, {}
    for j = off + 1, off + lf do
      kk = kk * 16807 % 2147483647
      frag[j - off] = string.char(_bxor(string.byte(s, j), kk % 256))
    end
    slot[tag] = frag
    off = off + 1 + lf
  end
  local seq = {}
  for f = 1, F do
    local frag = slot[f]
    if not frag then return '' end
    for j = 1, #frag do seq[#seq + 1] = frag[j] end
  end
  return table.concat(seq)
end
${opts.lazyStrings ? LZ_BLOCK : ''}
local function _k(pid, idx)
  local tag = _u8()
  if tag == 1 then
    local s = _str()
    if _band(_cf, 2) ~= 0 then s = _de(s, pid, idx) end
    return tonumber(s)
  end
  if tag == 2 then
    local s = _str()
    if _band(_cf, 4) ~= 0 then return s end
    if _band(_cf, 1) ~= 0 then s = _de(s, pid, idx) end
    return s
  end
  if tag == 3 then return _u8() == 1 end
  return nil
end
local _LC = ${opts.lazyCode ? 'true' : 'false'}
local _P = {}${SPLIT ? '' : `
do
  local _m1, _m2, _m3, _m4, _w1, _w2, _w3, _w4 = string.byte(_blob, 1, 8)
  if _m1 == 86 and _m2 == 51 and _m3 == 78 and _m4 == 84 then
    local s = ${KEXPR}
    if s <= 0 then s = s + 2147483646 end
    local n = tonumber(_G and _G[${E2(GK.blobLen)}] or nil) or ${enc.length}
    local i = 9
    while i + 7 <= n do
      local b1, b2, b3, b4, b5, b6, b7, b8 = string.byte(_blob, i, i + 7)
      s = (s * 31 + b1) % 2147483647
      s = (s * 31 + b2) % 2147483647
      s = (s * 31 + b3) % 2147483647
      s = (s * 31 + b4) % 2147483647
      s = (s * 31 + b5) % 2147483647
      s = (s * 31 + b6) % 2147483647
      s = (s * 31 + b7) % 2147483647
      s = (s * 31 + b8) % 2147483647
      i = i + 8
    end
    while i <= n do
      s = (s * 31 + string.byte(_blob, i)) % 2147483647
      i = i + 1
    end
    if s ~= _w1 * 16777216 + _w2 * 65536 + _w3 * 256 + _w4 then
      ${LT ? "print('[GATE-6]');" : ""}error(${TAMEXP}, 0)
    end
    _blob = _blob:sub(9)
  end
end
if string.byte ~= _nSB or string.char ~= _nSC or string.sub ~= _nSS or table.concat ~= _nTC or math.floor ~= _nMF or os.clock ~= _nOC or tostring ~= _nTS or tonumber ~= _nTN or type ~= _nTY or select ~= _nSL or string.rep ~= _nSR or math.fmod ~= _nFM or rawget ~= _nRG or setmetatable ~= _nSM or getmetatable ~= _nGM or next ~= _nNX or (unpack or table.unpack) ~= _nUP then
  ${LT ? "print('[GATE-7]');" : ""}error(${TAMEXP}, 0)
end
local _EF = 0
do
  local _ahOk, _ahVal = pcall(function()
    if iscclosure and type(iscclosure) == 'function' then
      if iscclosure(string.byte) ~= true or iscclosure(string.char) ~= true or iscclosure(pcall) ~= true then return false end
    end
    local _cn = 0
    for _ in pairs({ xq = 1 }) do _cn = _cn + 1 end
    if _cn ~= 1 then return false end
    local _bq1, _bq2 = string.byte('AZ', 1, 2)
    if _bq1 ~= 65 or _bq2 ~= 90 then return false end
    if next({}, nil) ~= nil or rawequal(pairs, pairs) ~= true then return false end
    return true
  end)
  if not _ahOk or _ahVal == false then
    ${LT ? "print('[GATE-9]');" : ""}error(${TAMEXP}, 0)
  end
end
    _EF = (_EF * 31 + (_ahOk and 1 or 2) * 7 + (_ahVal == true and 3 or 5)) % 2147483647
    local _EFs = tostring({}) .. tostring(string.byte) .. tostring(table.concat)
    for _EFi = 1, #_EFs do _EF = (_EF * 31 + string.byte(_EFs, _EFi)) % 2147483647 end
    _EF = (_EF * 31 + math.floor(os.clock() * 7919)) % 2147483647
if _blob:sub(1, 4) == ${LZ_MAGIC} then
  _blob = ${LZT}(_blob)
end
_ver = _u8()
_CBC = _ver >= 8`}
local _PHS = ${PHS}
local _pseed = ${KEXPR}
local _N0 = ${OP0_COUNT}
local _NSUP = ${ops.length - OP0_COUNT}
local _CBC = _ver >= 8
local _chc = 0
local function _ch0(pid)
  local s = (_pseed + pid * 1000003) % 2147483647
  if s <= 0 then s = s + 2147483646 end
  return s * 16807 % 2147483647
end
local _cands = {}
do
  for a = 1, _N0 - 1 do
    local u, v = _N0, a
    while v ~= 0 do local t = u % v; u = v; v = t end
    if u == 1 then _cands[#_cands + 1] = a end
  end
end
local _ncd = #_cands
local function _pk(sr, pid, p, salt)
  local s = (sr + pid * 1000003 + p * 7919 + salt * 104729) % 2147483647
  if s <= 0 then s = s + 2147483646 end
  s = s * 16807 % 2147483647
  local i1 = s
  s = s * 16807 % 2147483647
  return _cands[(i1 % _ncd) + 1], s % _N0
end
local function _ainv(A)
  for x = 1, _N0 - 1 do if A * x % _N0 == 1 then return x end end
  return 1
end
local function _ainvN(x, N)
  for y = 1, N - 1 do if x * y % N == 1 then return y end end
  return 1
end
local _kcands = {}
local function _pkN(sr, pid, p, salt, N)
  local s = (sr + pid * 1000003 + p * 7919 + salt * 104729) % 2147483647
  if s <= 0 then s = s + 2147483646 end
  s = s * 16807 % 2147483647
  local i1 = s
  s = s * 16807 % 2147483647
  if N <= 1 then return 1, 0 end
  local cs = _kcands[N]
  if not cs then
    cs = {}
    for a = 1, N - 1 do
      local u, v = N, a
      while v ~= 0 do local t = u % v; u = v; v = t end
      if u == 1 then cs[#cs + 1] = a end
    end
    _kcands[N] = cs
  end
  return cs[(i1 % #cs) + 1], s % N
end
local function _skey(sr, pid, s)
  local s0 = (sr + pid * 1000003 + s * 7919 + 7 * 104729) % 2147483647
  if s0 <= 0 then s0 = s0 + 2147483646 end
  return s0 * 16807 % 2147483647
end
local _jx = 0
do
  local s = _pseed
  if s <= 0 then s = s + 2147483646 end
  s = s * 16807 % 2147483647
  _jx = s % 16777213 + 1
end
local function _kx(P, c, pc)
  local k2 = P.k2
  if pc and k2 and #P.k > 1 then
    local q = ((pc - 2) - (pc - 2) % _PHS) / _PHS + 1
    local e = k2[q]
    if e then c = ((c - e[2]) * e[3]) % #P.k end
  end
  local ki = P.ki
  local idx = ki and ki[c + 1] or c + 1
  local v = P.k[idx]
  if type(v) ~= 'string' then return v end
  local kn = P.kn
  if not (kn and kn[idx]) then return v end
  local _r = _ks(P, idx)
  return _r
end
local function _pi(P, b)
  local pi = P.pi
  if pi then local r = pi[b]; if r then return r end end
  return b
end
local function _seg()
  local S = {}
  _u8()
  S.si = _uv()
  _uv(); _uv(); _uv(); _u8(); _uv()
${LT ? 'print("[DBG-PK] k-done nk=" .. tostring(nk))\n' : ''}  local nc = _uv()
  S.n = nc
  S.co = {}; S.ca = {}; S.cb = {}; S.cc = {}
  for i = 1, nc do
    local oRaw = _u8()
    local o
    if _CBC then
      if oRaw >= _N0 then
        o = _N0 + (((oRaw - _N0 - _chc) % _NSUP) + _NSUP) % _NSUP
      else
        o = (oRaw - _chc) % _N0
      end
      _chc = (_chc * 31 + oRaw) % 2147483647
    else
      o = oRaw
    end
    local a, b, c, d = 0, 0, 0, 0
    if _ver >= 6 then
      ${fpNames} = ${fpReads}
    else
      a = _uv()
      b = _sv()
      c = _uv()
    end
    if o >= ${OP0_COUNT} then d = _uv() end
    S.co[i] = o; S.ca[i] = a; S.cb[i] = b; S.cc[i] = c
    if d ~= 0 then
      if not S.cd then S.cd = {} end
      S.cd[i] = d
    end
    if _YLD and i % 65536 == 0 then _YLD() end
  end
  _uv()
  return S
end
-- v7: el estado de fases (st/pcur) ya no vive en campos de la tabla del proto:
-- cada proto con fases lleva su decodificador como closure y el estado queda en
-- upvalues, invisible para herramientas estaticas que buscan tablas de estado.
${opMaskOn ? `local _KJ = {${setLua(JUMP_OPS)}} local _KB = {${setLua(K_OPS_B)}} local _KC = {${setLua(K_OPS_C)}} local _KD = {${setLua(K_OPS_D)}}
local function _ai257(A) for x = 1, 256 do if A * x % 257 == 1 then return x end end return 1 end
local function _umop(P, lo, hi, A, B)
  local kb = (B + 111) % 257
  local ki = _ai257(A % 257)
  local co, ca, cb, cc, cd = P.co, P.ca, P.cb, P.cc, P.cd
  for i = lo, hi do
    local o = co[i]
    local va = ca[i]
    if va <= 256 then ca[i] = ((va - kb) * ki) % 257 end
    if not _KJ[o] and not _KB[o] then
      local vb = cb[i]
      if vb <= 256 then cb[i] = ((vb - kb) * ki) % 257 end
    end
    if not _KC[o] then
      local vc = cc[i]
      if vc <= 256 then cc[i] = ((vc - kb) * ki) % 257 end
    end
    if cd then
      local vd = cd[i]
      if vd and vd <= 256 and not _KD[o] then cd[i] = ((vd - kb) * ki) % 257 end
    end
  end
end
local function _rmop(P, lo, hi, A, B)
  local kb = (B + 111) % 257
  local ka = A % 257
  local co, ca, cb, cc, cd = P.co, P.ca, P.cb, P.cc, P.cd
  for i = lo, hi do
    local o = co[i]
    local va = ca[i]
    if va <= 256 then ca[i] = (va * ka + kb) % 257 end
    if not _KJ[o] and not _KB[o] then
      local vb = cb[i]
      if vb <= 256 then cb[i] = (vb * ka + kb) % 257 end
    end
    if not _KC[o] then
      local vc = cc[i]
      if vc <= 256 then cc[i] = (vc * ka + kb) % 257 end
    end
    if cd then
      local vd = cd[i]
      if vd and vd <= 256 and not _KD[o] then cd[i] = (vd * ka + kb) % 257 end
    end
  end
end
` : ''}
local function _mkph(P)
  local _atp = 0
  local nk = #P.k
  local k2 = {}
  P.k2 = k2
  pcall(function() local _av = rawget(_G, ${E2(GK.atP)}) if type(_av) == 'number' then _atp = _av end end)
  local st, cur, csum, rk, dh = {}, nil, 0, {}, {}
  local function dec1(q, A, B)
    local lo = (q - 1) * _PHS + 1
    local hi = q * _PHS
    if hi > P.nc then hi = P.nc end
    local Ai = _ainv(A)
    local co = P.co
    if P.mbh then
      local _mh = 0
      for i = lo, hi do _mh = (_mh * 31 + (co[i] or 0)) % 2147483647 end
      if _mh ~= P.mbh[q] then _dtZ = 7 + (_dtN % 3071) end
    end
    for i = lo, hi do
      local o = co[i]
      if o < _N0 then co[i] = ((o - B) * Ai) % _N0 end
    end
    local _dh = 0
    for i = lo, hi do _dh = (_dh * 31 + (co[i] or 0)) % 2147483647 end
    dh[q] = _dh
    for i = lo, hi do
      csum = (csum * 31 + co[i]) % 2147483647
    end
    ${opMaskOn ? '_umop(P, lo, hi, A, B)' : ''}
    st[q] = 1
  end
  return function(q)
    if ${T.atk} then ${T.atk}() end
    local c0 = st[q] or 0
    if c0 ~= 1 then
      if c0 == 0 then
        for p = 1, q - 1 do
          if not st[p] then
            if nk > 1 and not k2[p] then local a2, b2 = ${process.env.VANTOBF_KRPH1 === '1' ? '_pkN((_pseed + _atp) % 2147483647, P.id, 1, 21, nk)' : '_pkN((_pseed + csum + _atp) % 2147483647, P.id, p, 21, nk)'}; k2[p] = { a2, b2, _ainvN(a2, nk) } end
            local A, B = _pk((_pseed + csum + _atp) % 2147483647, P.id, p, 1)
            dec1(p, A, B)
          end
        end
        if nk > 1 and not k2[q] then local a2, b2 = ${process.env.VANTOBF_KRPH1 === '1' ? '_pkN((_pseed + _atp) % 2147483647, P.id, 1, 21, nk)' : '_pkN((_pseed + csum + _atp) % 2147483647, P.id, q, 21, nk)'}; k2[q] = { a2, b2, _ainvN(a2, nk) } end
        ${process.env.VANTOBF_DBGD ? "print('PHC', P.id, q, csum)" : ''}
        local A, B = _pk((_pseed + csum + _atp) % 2147483647, P.id, q, 1)
        dec1(q, A, B)
      else
        local A, B
        if rk[q] then A, B = rk[q][1], rk[q][2] else A, B = _pk((_pseed + _atp) % 2147483647, P.id, q, 2) end
        local lo = (q - 1) * _PHS + 1
        local hi = q * _PHS
        if hi > P.nc then hi = P.nc end
        local Ai = _ainv(A)
        local co = P.co
        for i = lo, hi do
          local o = co[i]
          if o < _N0 then co[i] = ((o - B) * Ai) % _N0 end
        end
        do
          local _rh = 0
          for i = lo, hi do _rh = (_rh * 31 + (co[i] or 0)) % 2147483647 end
          if dh[q] and _rh ~= dh[q] then _dtZ = 7 + (_dtN % 3071) end
        end
        ${opMaskOn ? '_umop(P, lo, hi, A, B)' : ''}
        st[q] = 1
      end
    end
    if cur and cur ~= q and st[cur] == 1 then
      local A2, B2 = _pk((_pseed + csum + _atp) % 2147483647, P.id, cur, 2)
      rk[cur] = { A2, B2 }
      local lo2 = (cur - 1) * _PHS + 1
      local hi2 = cur * _PHS
      if hi2 > P.nc then hi2 = P.nc end
      local co2 = P.co
      do
        local _eh = 0
        for i = lo2, hi2 do _eh = (_eh * 31 + (co2[i] or 0)) % 2147483647 end
        if dh[cur] and _eh ~= dh[cur] then _dtZ = 7 + (_dtN % 3071) end
      end
      ${opMaskOn ? '_rmop(P, lo2, hi2, A2, B2)' : ''}
      for i = lo2, hi2 do
        local o2 = co2[i]
        if o2 < _N0 then co2[i] = (o2 * A2 + B2) % _N0 end
      end
      st[cur] = 2
    end
    cur = q
  end
end
${opts.lazyCode ? `
local function _pU(v, t)
  while v >= 128 do
    local b = v % 128
    t[#t + 1] = string.char(b + 128)
    v = (v - b) / 128
  end
  t[#t + 1] = string.char(v)
end
local function _pS(v, t)
  local u
  if v < 0 then u = -v * 2 - 1 else u = v * 2 end
  _pU(u, t)
end
local function _gU(s, p)
  local v, m = 0, 1
  while true do
    local b = string.byte(s, p)
    p = p + 1
    v = v + (b % 128) * m
    if b < 128 then break end
    m = m * 128
  end
  return v, p
end
local function _gs(s, p)
  local v, p2 = _gU(s, p)
  local neg = v % 2
  v = (v - neg) / 2
  if neg == 1 then return -v - 1, p2 end
  return v, p2
end
local function _ckey(pid)
  local s = (_pseed + _EF * 131 + pid * 1000003 + 17 * 104729) % 2147483647
  if s <= 0 then s = s + 2147483646 end
  return s * 16807 % 2147483647
end
local function _ck(ppid, pc)
  local s = (ppid * 1000003 + pc * 7919 + 13 * 104729) % 2147483647
  if s <= 0 then s = s + 2147483646 end
  return s * 16807 % 2147483647
end
local function _unc(P, cx)
  local s = P.sb
  local n = #s
  local k0 = _ckey(P.id)
  local t = {}
  for j = 1, n do
    k0 = k0 * 16807 % 2147483647
    t[j] = string.char(_bxor(string.byte(s, j), k0 % 256))
  end
  local raw = table.concat(t)
  local co, ca, cb, cc, cd = {}, {}, {}, {}, nil
  local pp, i = 1, 0
  while pp <= n do
    local o; o, pp = _gU(raw, pp)
    local a; a, pp = _gU(raw, pp)
    local b; b, pp = _gs(raw, pp)
    local c; c, pp = _gU(raw, pp)
    local d; d, pp = _gU(raw, pp)
    i = i + 1
    co[i] = o; ca[i] = a; cb[i] = b; cc[i] = c
    if d ~= 0 then
      if not cd then cd = {} end
      cd[i] = d
    end
  end
  P.co, P.ca, P.cb, P.cc, P.cd = co, ca, cb, cc, cd
  P.nc = i
  local C = { cx = cx, co = co, ca = ca, cb = cb, cc = cc, cd = cd, phdec = _mkph(P) }
  P._cA, P._cB = C, P._cA
  P.phdec = C.phdec
end
` : ''}
local function _proto()
  local P = {}
  local id = #_P + 1
  _P[id] = P
  P.id = id
${LT ? 'local _st0 = debug.info(1, "l") print("[DBG-PK] st0 line=" .. tostring(_st0))\n' : ''}  P.nv = _u8()
  P.np = _uv()
  P.nr = _uv()
  P.nb = _uv()
${LT ? 'print("[DBG-PK] hdr nv=" .. tostring(P.nv) .. " np=" .. tostring(P.np) .. " nr=" .. tostring(P.nr) .. " nb=" .. tostring(P.nb))\n' : ''}  local nu = _uv()
  P.u = {}
  for i = 1, nu do
    P.u[i] = { _u8(), _uv() }
  end
  if _ver >= 2 then _cf = _u8() else _cf = 0 end
${LT ? 'print("[DBG-PK] u-done nu-lines? cf=" .. tostring(_cf))\n' : ''}  local nk = _uv()
  P.k = {}
${LT ? 'print("[DBG-PK] nk=" .. tostring(nk))\n' : ''}
  local _lz = _band(_cf, 4) ~= 0
  if _lz then P.kn = {} end
  for i = 1, nk do
    P.k[i] = _k(id, i)
    if _lz and type(P.k[i]) == 'string' then P.kn[i] = 1 end
    if _YLD and i % 65536 == 0 then _YLD() end
${LT ? 'if i == nk then print("[DBG-PK] klast pos=" .. tostring(_pos)) end\n' : ''}
  end
${LT ? 'print("[DBG-PK] post-k pos=" .. tostring(_pos))\n' : ''}  local nc = _uv()
  P.nc = nc
${LT ? 'print("[DBG-PK] nc=" .. tostring(nc))\n' : ''}
  if _ver >= 4 then P.nph = _uv(); P.phdec = _mkph(P) end
  local _segf = 0
  if _CBC then _chc = _ch0(P.id) end
  if _ver >= 5 then _segf = _u8() end
  P.co = {}
  P.ca = {}
  P.cb = {}
  P.cc = {}
${LT ? 'print("[DBG-PK] nc=" .. tostring(nc) .. " segf=" .. tostring(_segf))\n' : ''}  if _segf == 1 then
${LT ? 'print("[DBG-PK] seg-on")\n' : ''}    local nseg = _uv()
    local segs, keys, idxs = {}, {}, {}
    for s = 1, nseg do
      segs[s] = _seg()
      keys[s] = _skey(_pseed, P.id, segs[s].si)
      idxs[s] = s
    end
    table.sort(idxs, function(x, y) return segs[x].si < segs[y].si end)
    local pos = 0
    for r = 1, nseg do
      local g = segs[idxs[r]]
      for i = 1, g.n do
        pos = pos + 1
        P.co[pos] = g.co[i]; P.ca[pos] = g.ca[i]; P.cb[pos] = g.cb[i]; P.cc[pos] = g.cc[i]
        if g.cd and g.cd[i] then
          if not P.cd then P.cd = {} end
          P.cd[pos] = g.cd[i]
        end
        if _YLD and pos % 65536 == 0 then _YLD() end
      end
    end
    P.nc = pos
  else
  for i = 1, nc do
    local oRaw = _u8()
    local o
    if _CBC then
      if oRaw >= _N0 then
        o = _N0 + (((oRaw - _N0 - _chc) % _NSUP) + _NSUP) % _NSUP
      else
        o = (oRaw - _chc) % _N0
      end
      _chc = (_chc * 31 + oRaw) % 2147483647
    else
      o = oRaw
    end
    local a, b, c, d = 0, 0, 0, 0
    if _ver >= 6 then
      ${fpNames} = ${fpReads}
      if o >= ${OP0_COUNT} then d = _uv() end
    elseif _ver >= 4 then
      a = _uv()
      b = _sv()
      c = _uv()
      if o >= ${OP0_COUNT} then d = _uv() end
    else
      a = _uv()
      b = _uv()
      c = _uv()
      if _ver >= 3 and o >= ${OP0_COUNT} then d = _uv() end
      if o == ${O.JMP} or o == ${O.FORPREP} or o == ${O.FORLOOP} or o == ${O.TFORLOOP} then
        b = i + 1 + ((b - b % 2) / 2 * (b % 2 == 1 and -1 or 1) - (b % 2 == 1 and 1 or 0))
      end
    end
    if _YLD and i % 65536 == 0 then _YLD() end
    P.co[i] = o; P.ca[i] = a; P.cb[i] = b; P.cc[i] = c
    if d ~= 0 then
      if not P.cd then P.cd = {} end
      P.cd[i] = d
    end
  end
  end
${opts.lazyCode ? `  if _LC then
    local t = {}
    local cd = P.cd
    for i = 1, P.nc do
      _pU(P.co[i], t); _pU(P.ca[i], t); _pS(P.cb[i], t); _pU(P.cc[i], t)
      _pU(cd and cd[i] or 0, t)
    end
    local raw = table.concat(t)
    local k0 = _ckey(P.id)
    local out = {}
    for j = 1, #raw do
      k0 = k0 * 16807 % 2147483647
      out[j] = string.char(_bxor(string.byte(raw, j), k0 % 256))
    end
    P.sb = table.concat(out)
    P.co = nil; P.ca = nil; P.cb = nil; P.cc = nil; P.cd = nil
  end
` : ''}  if _ver >= 4 and P.nph then P.mbh = {} for _mq = 1, P.nph do P.mbh[_mq] = _uv() end end
  local np2 = _uv()
  P.p = {}
  for i = 1, np2 do P.p[i] = _proto() end
${LT ? 'print("[DBG-PK] instr-done pos-end=" .. tostring(_pos))\n' : ''}
  if _ver >= 5 then
    local nk2 = #P.k
${LT ? 'print("[DBG-PK] protos-done")\n' : ''}
    if nk2 > 0 then
      local A, B = _pkN(_pseed, P.id, 0, 3, nk2)
      P.ki = {}
      for i = 0, nk2 - 1 do P.ki[((i * A + B) % nk2) + 1] = i + 1 end
    end
    if np2 > 0 then
      local A2, B2 = _pkN(_pseed, P.id, 0, 5, np2)
      P.pi = {}
      for i = 1, np2 do P.pi[((i - 1) * A2 + B2) % np2 + 1] = P.p[i].id end
    end
  end
  return P
end${SPLIT ? '' : `
_proto()`}
local _pack = table.pack or function(...) local t = {...}; t.n = select('#', ...); return t end
local _unpack = unpack or table.unpack
${process.env.VANTOBF_RTRACE ? `local _GST = 0
local _ON = { ${OP_NAMES.map((nm) => '[' + O[nm] + ']=' + JSON.stringify(nm)).join(',')} }
` : ''}
local function _run(pi, ups${opts.lazyCode ? ', cx0' : ''}, ...)
  local P = _P[pi]
${opts.lazyCode ? `  local _pend = 0
  if _LC and P.sb then
    local cA, cB = P._cA, P._cB
    if cA and cA.cx == cx0 then
      P.co = cA.co; P.ca = cA.ca; P.cb = cA.cb; P.cc = cA.cc; P.cd = cA.cd; P.phdec = cA.phdec
    elseif cB and cB.cx == cx0 then
      P.co = cB.co; P.ca = cB.ca; P.cb = cB.cb; P.cc = cB.cc; P.cd = cB.cd; P.phdec = cB.phdec
    else
      _unc(P, cx0)
    end
  end
` : ''}
  local R = {}
  local B = {}
  local args = _pack(...)
  local va = {}
  local n = args.n or #args
  for i = 1, P.np do R[i - 1] = args[i] end
  if P.nv == 1 then
    for i = P.np + 1, n do va[i - P.np] = args[i] end
    va.n = n - P.np
    if va.n < 0 then va.n = 0 end
  end
  local top = P.nr - 1
  local pc = 1
  local _jdx = _ver >= 5
  local CO = P.co
  local CA = P.ca
  local CB = P.cb
  local CC = P.cc
  local CD = P.cd
  local K = P.k
  local phEnd = 0
  local phLo = 1
  if not P.phdec then phEnd = 2147483647 end
  while true do
    _dtC = _dtC + 1
    if _dtZ then _dtZ = _dtZ - 1; if _dtZ <= 0 then return end end
    if _dtC >= _dtN then
      _dtC = 0
      if _dtChk() and not _dtZ then _dtZ = 7 + (_dtN % 3071) end
    end
    if pc > phEnd or pc < phLo then
      local _q = ((pc - 1) - (pc - 1) % _PHS) / _PHS + 1
      if P.phdec then P.phdec(_q) end
      phLo = (_q - 1) * _PHS + 1
      phEnd = _q * _PHS
      if phEnd > P.nc then phEnd = P.nc end
    end
    local o = CO[pc]
    local a = CA[pc]
    local b = CB[pc]
    local c = CC[pc]
    local d = CD and CD[pc] or 0
${process.env.VANTOBF_RTRACE ? `    _GST = _GST + 1
    if _GST <= 6000 then
      local _rs = {}
      for _ri = 0, 12 do local _rv = R[_ri]; _rs[#_rs + 1] = _rv == nil and 'n' or tostring(_rv) end
      print("R", _GST, P.id, pc, _ON[o] or tostring(o), table.concat(_rs, ","))
      if _GST == 6000 then print("RSTOP"); error("rstop", 0) end
    end
` : ''}
    pc = pc + 1
    if o == ${O.JMP} then
      pc = _jdx and (b - _jx) % 16777216 or b
    elseif o == ${O.TEST} then
      local v = R[a]
      local tv = not (not v)
      if tv ~= (c == 1) then pc = pc + 1 end
    elseif o == ${O.FORLOOP} then
      local v = R[a] + R[a + 2]
      R[a] = v
      local go
      if R[a + 2] > 0 then go = v <= R[a + 1] else go = v >= R[a + 1] end
      if go then R[a + 3] = v; pc = _jdx and (b - _jx) % 16777216 or b end
    elseif o == ${O.ADDK} then ${LT ? 'local _x1,_x2 = R[b],_kx(P, c, pc) if _x1==nil or _x2==nil then print("DBGNIL",_tpc,o,a,b,c,tostring(_x1),tostring(_x2)) end R[a] = _x1 + _x2' : 'R[a] = R[b] + _kx(P, c, pc)'}
    elseif o == ${O.SUBK} then ${LT ? 'local _x1,_x2 = R[b],_kx(P, c, pc) if _x1==nil or _x2==nil then print("DBGNIL",_tpc,o,a,b,c,tostring(_x1),tostring(_x2)) end R[a] = _x1 - _x2' : 'R[a] = R[b] - _kx(P, c, pc)'}
    elseif o == ${O.MULK} then ${LT ? 'local _x1,_x2 = R[b],_kx(P, c, pc) if _x1==nil or _x2==nil then print("DBGNIL",_tpc,o,a,b,c,tostring(_x1),tostring(_x2)) end R[a] = _x1 * _x2' : 'R[a] = R[b] * _kx(P, c, pc)'}
    elseif o == ${O.MODK} then ${LT ? 'local _x1,_x2 = R[b],_kx(P, c, pc) if _x1==nil or _x2==nil then print("DBGNIL",_tpc,o,a,b,c,tostring(_x1),tostring(_x2)) end R[a] = _x1 % _x2' : 'R[a] = R[b] % _kx(P, c, pc)'}
    elseif o == ${O.MOVE} then
      R[a] = R[b]
    elseif o == ${O.GETTABLE} then
      R[a] = R[b][R[c]]
    elseif o == ${O.ADD} then ${LT ? 'local _x1,_x2 = R[b],R[c] if _x1==nil or _x2==nil then print("DBGNIL",_tpc,o,a,b,c,tostring(_x1),tostring(_x2)) end R[a] = _x1 + _x2' : 'R[a] = R[b] + R[c]'}
    elseif o == ${O.SUB} then ${LT ? 'local _x1,_x2 = R[b],R[c] if _x1==nil or _x2==nil then print("DBGNIL",_tpc,o,a,b,c,tostring(_x1),tostring(_x2)) end R[a] = _x1 - _x2' : 'R[a] = R[b] - R[c]'}
    elseif o == ${O.MUL} then ${LT ? 'local _x1,_x2 = R[b],R[c] if _x1==nil or _x2==nil then print("DBGNIL",_tpc,o,a,b,c,tostring(_x1),tostring(_x2)) end R[a] = _x1 * _x2' : 'R[a] = R[b] * R[c]'}
    elseif o == ${O.FORPREP} then
      local st = R[a + 2]
      if st == 0 then error(${E("'for' step is zero")}, 0) end
      R[a] = R[a] - st
      pc = _jdx and (b - _jx) % 16777216 or b
    elseif o == ${O.LOADK} then
      R[a] = _kx(P, b, pc)
    elseif o == ${O.JUNK1} then
      local q1 = (d * ${JQ.m1} + pc * ${JQ.m2} + phEnd * ${JQ.m3} + _dtC * ${JQ.m4} + a) % ${JQ.mod}
      if q1 == ${JQ.g1} then q1 = q1 + 1 end
    elseif o == ${O.JUNK2} then
      local q2 = (b * ${JQ.m5} + _dtC * ${JQ.m6} + phLo) % ${JQ.mod}
      if q2 < 0 then q2 = -q2 end
    elseif o == ${O.JUNK3} then
      local q3 = (c * ${JQ.m2} + pc * ${JQ.m1} + _dtC + phEnd) % ${JQ.mod}
      if q3 == 0 then q3 = ${JQ.g2} end
    elseif o == ${O.GETTABLEK} then
      local kv = _kx(P, c, pc)
      local v = R[b][kv]
      if v == nil then _LGF = kv end
      R[a] = v
    elseif o == ${O.TFORLOOP} then
      if R[a + 2] ~= nil then pc = _jdx and (b - _jx) % 16777216 or b end
    elseif o == ${O.TFORCALL} then
      if R[a] == nil then error(${E('[Hyperium] error de ejecucion')}, 0) end
      if b == 2 then
        local r1, r2 = R[a](R[a + 1], R[a + 2])
        R[a + 2] = r1; R[a + 3] = r2
      elseif b == 3 then
        local r1, r2, r3 = R[a](R[a + 1], R[a + 2])
        R[a + 2] = r1; R[a + 3] = r2; R[a + 4] = r3
      else
        local res = _pack(R[a](R[a + 1], R[a + 2]))
        local m = res.n or #res
        for i = 1, b do R[a + 1 + i] = res[i] end
      end
    elseif o == ${O.CALL} then
      local f = R[a]
      if f == nil then error(${E('[Hyperium] error de ejecucion')}, 0) end
${opts.lazyCode ? `      _pend = _ck(P.id, pc - 1)
` : ''}      if c == 1 then
        if b == 1 then R[a] = f(R[a + 1])
        elseif b == 2 then R[a] = f(R[a + 1], R[a + 2])
        elseif b == 0 then R[a] = f(_unpack(R, a + 1, top))
        else R[a] = f(_unpack(R, a + 1, a + b - 1)) end
      else
        local res
        if b == 0 then res = _pack(f(_unpack(R, a + 1, top)))
        else res = _pack(f(_unpack(R, a + 1, a + b - 1))) end
        local m = res.n or #res
        if c == 0 then
          for i = 1, m do R[a + i - 1] = res[i] end
          top = a + m - 1
        else
          local n2 = c - 1
          if n2 < 1 then n2 = 1 end
          for i = 1, n2 do R[a + i - 1] = res[i] end
        end
      end
    elseif o == ${O.LTK} then
      if (R[a] < _kx(P, b, pc)) ~= (c == 1) then pc = pc + 1 end
    elseif o == ${O.LEK} then
      if (R[a] <= _kx(P, b, pc)) ~= (c == 1) then pc = pc + 1 end
    elseif o == ${O.EQK} then
      if (R[a] == _kx(P, b, pc)) ~= (c == 1) then pc = pc + 1 end
    elseif o == ${O.DIVK} then ${LT ? 'local _x1,_x2 = R[b],_kx(P, c, pc) if _x1==nil or _x2==nil then print("DBGNIL",_tpc,o,a,b,c,tostring(_x1),tostring(_x2)) end R[a] = _x1 / _x2' : 'R[a] = R[b] / _kx(P, c, pc)'}
    elseif o == ${O.DIV} then ${LT ? 'local _x1,_x2 = R[b],R[c] if _x1==nil or _x2==nil then print("DBGNIL",_tpc,o,a,b,c,tostring(_x1),tostring(_x2)) end R[a] = _x1 / _x2' : 'R[a] = R[b] / R[c]'}
    elseif o == ${O.LOADBOOL} then
      R[a] = (b == 1)
    elseif o == ${O.MOD} then ${LT ? 'local _x1,_x2 = R[b],R[c] if _x1==nil or _x2==nil then print("DBGNIL",_tpc,o,a,b,c,tostring(_x1),tostring(_x2)) end R[a] = _x1 % _x2' : 'R[a] = R[b] % R[c]'}
    elseif o == ${O.POW} then ${LT ? 'local _x1,_x2 = R[b],R[c] if _x1==nil or _x2==nil then print("DBGNIL",_tpc,o,a,b,c,tostring(_x1),tostring(_x2)) end R[a] = _x1 ^ _x2' : 'R[a] = R[b] ^ R[c]'}
    elseif o == ${O.POWK} then ${LT ? 'local _x1,_x2 = R[b],_kx(P, c, pc) if _x1==nil or _x2==nil then print("DBGNIL",_tpc,o,a,b,c,tostring(_x1),tostring(_x2)) end R[a] = _x1 ^ _x2' : 'R[a] = R[b] ^ _kx(P, c, pc)'}
    elseif o == ${O.LOADNIL} then
      for i = a, a + b do R[i] = nil end
    elseif o == ${O.SETTABLE} then
      R[a][R[b]] = R[c]
    elseif o == ${O.SETTABLEK} then
      R[a][_kx(P, b, pc)] = R[c]
    elseif o == ${O.RETURN} then
      if b == 0 then return _unpack(R, a, top)
      elseif b == 1 then return
      else return _unpack(R, a, a + b - 2) end
    elseif o == ${O.EQ} then
      if (R[a] == R[b]) ~= (c == 1) then pc = pc + 1 end
    elseif o == ${O.LT} then
      if (R[a] < R[b]) ~= (c == 1) then pc = pc + 1 end
    elseif o == ${O.LE} then
      if (R[a] <= R[b]) ~= (c == 1) then pc = pc + 1 end
    elseif o == ${O.GETGLOBAL} then
      local kb = _kx(P, b, pc)
      local v = _G[kb]
      if v == nil and _EV then v = _EV[kb] end
      if v == nil and _GVX and _GVX ~= _EV then v = _GVX[kb] end
      if v == nil and _G then
        local _VE = _G[${E2('HYPERIUM_ENV')}]
        if type(_VE) == "table" and _VE ~= _G and _VE ~= _EV then v = _VE[kb] end
      end
      if v == nil and _ARGV and type(_ARGV) == "table" then v = _ARGV[kb] end
      R[a] = v
      if v == nil then _LGN = kb end
    elseif o == ${O.SETGLOBAL} then
      local k = _kx(P, b, pc)
      pcall(function() _G[k] = R[a] end)
      if _EV then _EV[k] = R[a] end
      if _GVX and _GVX ~= _G and _GVX ~= _EV then _GVX[k] = R[a] end
    elseif o == ${O.SELF} then
      R[a + 1] = R[b]
      local kv = _kx(P, c, pc)
      local v = R[b][kv]
      if v == nil then _LGF = kv end
      R[a] = v
    elseif o == ${O.NOT} then R[a] = not R[b]
    elseif o == ${O.LEN} then R[a] = #R[b]
    elseif o == ${O.UNM} then R[a] = -R[b]
    elseif o == ${O.CONCAT} then
      local s = R[b]
      for i = b + 1, c do s = s .. R[i] end
      R[a] = s
    elseif o == ${O.VARARG} then
      if b == 0 then
        local m = va.n or #va
        for i = 1, m do R[a + i - 1] = va[i] end
        top = a + m - 1
      else
        for i = 1, b do R[a + i - 1] = va[i] end
      end
    elseif o == ${O.NEWTABLE} then
      R[a] = {}
    elseif o == ${O.SETLIST} then
      if b == 0 then b = top - a end
      for i = 1, b do R[a][c + i - 1] = R[a + i] end
    elseif o == ${O.CLOSURE} then
      local bid = _pi(P, b)
      local cp = _P[bid]
      local cu = {}
      for i = 1, cp.u and #cp.u or 0 do
        local d = cp.u[i]
        if d[1] == 1 then cu[i] = B[d[2]] else cu[i] = ups[d[2] + 1] end
      end
      R[a] = function(...) return _run(bid, cu, ${opts.lazyCode ? '_pend, ' : ''}...) end
    elseif o == ${O.GETUPVAL} then
      R[a] = ups[b + 1][1]
    elseif o == ${O.SETUPVAL} then
      ups[b + 1][1] = R[a]
    elseif o == ${O.BOXNEW} then
      B[a] = { R[b] }
    elseif o == ${O.BOXGET} then
      R[a] = B[b][1]
    elseif o == ${O.BOXSET} then
      B[a][1] = R[b]
    elseif o == ${O.BAND} then R[a] = _band(R[b], R[c])
    elseif o == ${O.BOR} then R[a] = _bor(R[b], R[c])
    elseif o == ${O.BXOR} then R[a] = _bxor(R[b], R[c])
    elseif o == ${O.SHL} then R[a] = _shl(R[b], R[c])
    elseif o == ${O.SHR} then R[a] = _shr(R[b], R[c])
    elseif o == ${O.MULK_ADDK} then ${LT ? 'local _x1,_x2,_x3 = R[b],_kx(P, c, pc),_kx(P, d, pc) if _x1==nil or _x2==nil or _x3==nil then print("DBGNIL",_tpc,o,a,b,c,tostring(_x1),tostring(_x2),tostring(_x3)) end R[a] = _x1 * _x2 + _x3' : 'R[a] = R[b] * _kx(P, c, pc) + _kx(P, d, pc)'}
    elseif o == ${O.MULK_SUBK} then ${LT ? 'local _x1,_x2,_x3 = R[b],_kx(P, c, pc),_kx(P, d, pc) if _x1==nil or _x2==nil or _x3==nil then print("DBGNIL",_tpc,o,a,b,c,tostring(_x1),tostring(_x2),tostring(_x3)) end R[a] = _x1 * _x2 - _x3' : 'R[a] = R[b] * _kx(P, c, pc) - _kx(P, d, pc)'}
    elseif o == ${O.MULK_MULK} then ${LT ? 'local _x1,_x2 = R[b],_kx(P, c, pc) * _kx(P, d, pc) if _x1==nil or _x2==nil then print("DBGNIL",_tpc,o,a,b,c,tostring(_x1),tostring(_x2)) end R[a] = _x1 * _x2' : 'R[a] = R[b] * _kx(P, c, pc) * _kx(P, d, pc)'}
    elseif o == ${O.MULK_DIVK} then ${LT ? 'local _x1,_x2 = R[b],_kx(P, c, pc) / _kx(P, d, pc) if _x1==nil or _x2==nil then print("DBGNIL",_tpc,o,a,b,c,tostring(_x1),tostring(_x2)) end R[a] = _x1 * _x2' : 'R[a] = R[b] * _kx(P, c, pc) / _kx(P, d, pc)'}
    elseif o == ${O.ADDK_ADDK} then ${LT ? 'local _x1,_x2 = R[b],_kx(P, c, pc) + _kx(P, d, pc) if _x1==nil or _x2==nil then print("DBGNIL",_tpc,o,a,b,c,tostring(_x1),tostring(_x2)) end R[a] = _x1 + _x2' : 'R[a] = R[b] + _kx(P, c, pc) + _kx(P, d, pc)'}
    elseif o == ${O.ADDK_SUBK} then ${LT ? 'local _x1,_x2 = R[b],_kx(P, c, pc) - _kx(P, d, pc) if _x1==nil or _x2==nil then print("DBGNIL",_tpc,o,a,b,c,tostring(_x1),tostring(_x2)) end R[a] = _x1 + _x2' : 'R[a] = R[b] + _kx(P, c, pc) - _kx(P, d, pc)'}
    elseif o == ${O.ADDK_MULK} then R[a] = (R[b] + _kx(P, c, pc)) * _kx(P, d, pc)
    elseif o == ${O.ADDK_DIVK} then R[a] = (R[b] + _kx(P, c, pc)) / _kx(P, d, pc)
    elseif o == ${O.SUBK_ADDK} then ${LT ? 'local _x1,_x2,_x3 = R[b],_kx(P, c, pc),_kx(P, d, pc) if _x1==nil or _x2==nil or _x3==nil then print("DBGNIL",_tpc,o,a,b,c,tostring(_x1),tostring(_x2),tostring(_x3)) end R[a] = _x1 - _x2 + _x3' : 'R[a] = R[b] - _kx(P, c, pc) + _kx(P, d, pc)'}
    elseif o == ${O.SUBK_SUBK} then ${LT ? 'local _x1,_x2,_x3 = R[b],_kx(P, c, pc),_kx(P, d, pc) if _x1==nil or _x2==nil or _x3==nil then print("DBGNIL",_tpc,o,a,b,c,tostring(_x1),tostring(_x2),tostring(_x3)) end R[a] = _x1 - _x2 - _x3' : 'R[a] = R[b] - _kx(P, c, pc) - _kx(P, d, pc)'}
    elseif o == ${O.SUBK_MULK} then R[a] = (R[b] - _kx(P, c, pc)) * _kx(P, d, pc)
    elseif o == ${O.SUBK_DIVK} then R[a] = (R[b] - _kx(P, c, pc)) / _kx(P, d, pc)
    elseif o == ${O.DIVK_ADDK} then ${LT ? 'local _x1,_x2,_x3 = R[b],_kx(P, c, pc),_kx(P, d, pc) if _x1==nil or _x2==nil or _x3==nil then print("DBGNIL",_tpc,o,a,b,c,tostring(_x1),tostring(_x2),tostring(_x3)) end R[a] = _x1 / _x2 + _x3' : 'R[a] = R[b] / _kx(P, c, pc) + _kx(P, d, pc)'}
    elseif o == ${O.DIVK_SUBK} then ${LT ? 'local _x1,_x2,_x3 = R[b],_kx(P, c, pc),_kx(P, d, pc) if _x1==nil or _x2==nil or _x3==nil then print("DBGNIL",_tpc,o,a,b,c,tostring(_x1),tostring(_x2),tostring(_x3)) end R[a] = _x1 / _x2 - _x3' : 'R[a] = R[b] / _kx(P, c, pc) - _kx(P, d, pc)'}
    elseif o == ${O.DIVK_MULK} then R[a] = (R[b] / _kx(P, c, pc)) * _kx(P, d, pc)
    elseif o == ${O.DIVK_DIVK} then R[a] = (R[b] / _kx(P, c, pc)) / _kx(P, d, pc)
    elseif o == ${O.GETTABLEK2} then
      local kv = _kx(P, c, pc)
      local v = R[b][kv]
      if v == nil then _LGF = kv end
      R[a] = v[_kx(P, d, pc)]
    elseif o == ${O.GETTABLEK_CALL} then
      local kv = _kx(P, c, pc)
      local f = R[b][kv]
      if f == nil then error(${E('[Hyperium] error de ejecucion')}, 0) end
      if d == 1 then R[a] = f()
      elseif d == 2 then R[a] = f(R[a + 1])
      elseif d == 3 then R[a] = f(R[a + 1], R[a + 2])
      elseif d == 4 then R[a] = f(R[a + 1], R[a + 2], R[a + 3])
      else R[a] = f(_unpack(R, a + 1, a + d - 1)) end
    elseif o == ${O.SELF_CALL} then
      R[a + 1] = R[b]
      local kv = _kx(P, c, pc)
      local f = R[b][kv]
      if f == nil then error(${E('[Hyperium] error de ejecucion')}, 0) end
      R[a] = f
      if d == 2 then R[a] = f(R[a + 1])
      elseif d == 3 then R[a] = f(R[a + 1], R[a + 2])
      elseif d == 4 then R[a] = f(R[a + 1], R[a + 2], R[a + 3])
      elseif d == 5 then R[a] = f(R[a + 1], R[a + 2], R[a + 3], R[a + 4])
      else R[a] = f(_unpack(R, a + 1, a + d - 1)) end
    elseif o == ${O.GETGLOBAL_CALL} then
      local kn = _kx(P, b, pc)
      local f = _G[kn]
      if f == nil and _EV then f = _EV[kn] end
      if f == nil and _GVX and _GVX ~= _EV then f = _GVX[kn] end
      if f == nil and _G then
        local _VE = _G[${E2('HYPERIUM_ENV')}]
        if type(_VE) == 'table' and _VE ~= _G and _VE ~= _EV then f = _VE[kn] end
      end
      if f == nil and _ARGV and type(_ARGV) == 'table' then f = _ARGV[kn] end
      if f == nil then _LGN = kn; error(${E('[Hyperium] error de ejecucion')}, 0) end
      if d == 1 then R[a] = f()
      elseif d == 2 then R[a] = f(R[a + 1])
      elseif d == 3 then R[a] = f(R[a + 1], R[a + 2])
      elseif d == 4 then R[a] = f(R[a + 1], R[a + 2], R[a + 3])
      elseif d == 5 then R[a] = f(R[a + 1], R[a + 2], R[a + 3], R[a + 4])
      else R[a] = f(_unpack(R, a + 1, a + d - 1)) end
    else
      error(${E('vantobf: opcode desconocido ')} .. tostring(o), 0)
    end  end
end
${withPool(pcBlock(seed, SPLIT, B, opts))}\n${opts.antiEnv !== false ? AE + '\n' : ''}${!SPLIT && opts.guard ? GD + '\n' : ''}${SPLIT ? ENTRY : (typeof opts.loaderPrelude === 'string' && opts.loaderPrelude ? 'do\n' + opts.loaderPrelude + '\nend\n' : '') + entryTail(opts)}
`;
  if (opts.style === 'aegis' && !SPLIT) {
    // Marcas-comentario que sobreviven a los motores y al renombrado: delimitan los
    // bloques que Aegis reubica (AE y GD suben al arranque; ATX corta el estado cero).
    const plant = (frag, before, after) => {
      const i = luaBase.indexOf(frag);
      if (i < 0) return;
      luaBase = luaBase.slice(0, i) + before + luaBase.slice(i, i + frag.length) + after + luaBase.slice(i + frag.length);
    };
    if (opts.antiEnv !== false) plant(AE + '\n', '--AG_AE\n', '--AG_AE_END\n');
    if (opts.guard) plant(GD + '\n', '--AG_GD\n', '--AG_GD_END\n');

  }
  if (!opts.lazyStrings) luaBase = luaBase.replace(/_ks\(P, ([^)]+)\)/g, 'K[$1]');
  // Dos motores alternantes: la semilla impar toma el motor B. Mismo bytecode y semantica,
  // otra forma del bucle de ejecucion; los builds de distinta semilla ya no comparten una
  // sola estructura reconocible.
  // Tres motores alternantes por semilla: A (template), B (grupos mod-4) y C (arbol binario).
  // opts.engine (1/2/3) fuerza el motor de despacho; si no, la semilla elige (A/B/C)
  // Motor 1 = hibrido Luraph + LuaUObfuscator, motor 2 = despacho por grupos, motor 3 =
  // arbol binario. Auto reparte entre los tres por semilla.
  const valFreq = {};
  if (opts.opFreq) OP_NAMES.forEach((nm, i) => { if (opts.opFreq[i]) valFreq[O[nm]] = opts.opFreq[i]; });
  const selC = opts.engine === 1 || opts.engine === 2 || opts.engine === 3 || opts.engine === 4 ? opts.engine - 1 : seed % 4;
  let lua = selC === 0 ? buildEngineA(luaBase, seed, valFreq) : selC === 1 ? buildEngineB(luaBase, seed, valFreq) : selC === 2 ? buildEngineC(luaBase, seed, valFreq) : buildEngineD(luaBase, seed, _koV, valFreq);
  // Despacho enmascarado: toda comparacion de igualdad del opcode pasa a comparar
  // o + _KO contra la constante desplazada. _KO solo existe en runtime (derivada de la
  // cadena de claves, nunca como literal), asi que el mapa rama->opcode deja de ser
  // legible de forma estatica. La suma preserva la igualdad: la semantica no cambia.
  lua = lua.replace(/\bo == (\d+)\b/g, (mm, nn) => 'o + _KO == ' + (parseInt(nn, 10) + _koV));
  // Ramas senuelo: parecen manejadores reales (cuerpo plausible, constantes enmascaradas)
  // pero nunca se ejecutan: el opcode no puede llegar a esos valores. Envenenan a los
  // mapeadores estaticos que intentan reconstruir la tabla de despacho.
  {
    const DK = [
      '      local _dq1 = CB[pc - 1]\n      if _dq1 and _dq1 ~= _dq1 then R[a] = R[b] + R[c] end\n',
      '      if P.cd and P.cd[pc] then R[a] = R[b] end\n',
      '      local _dq2 = CC[pc]\n      if _dq2 == nil or _dq2 ~= _dq2 then R[a] = R[b] end\n'
    ];
    let dk = 0;
    lua = lua.replace(/\n    else\n      error\(/g, (mm) => {
      const fake = 1000003 + dk * 977 + _koV * 13;
      const body = DK[dk % DK.length];
      dk++;
      return '\n    elseif o + _KO == ' + fake + ' then\n' + body + '    else\n      error(';
    });
  }
  if (opts.style === 'aegis' && !SPLIT) {
    const gc = buildGChunks(maskBytes(enc, seed), KS);
    lua = aegisWrapLua(lua, { seed, guard: !!opts.guard, antiEnv: opts.antiEnv !== false, enc, chunkKeys: gc.keys, burnKeys: HAS_BURN, ksExpr: KEXPR });
    globalThis.__AEGIS_BLOB_G = gc.lua;
  }
  const DATA = SPLIT ? (() => {
    const BT = newTok();
    const ET = newTok();
    const VT = newTok();
    // Tope de cadenas del ejecutor movil: un literal de ~1 MB (o varios unidos con ..,
    // que el compilador de Luau FUNDE en una sola constante) llega truncado y el parseo
    // varint lee de mas -> arithmetic (mod) on nil. Cada trozo viaja como constante
    // separada dentro de una tabla (la tabla no se funde) y solo se une EN EJECUCION con
    // table.concat; si el resultado queda corto, se reporta con el largo exacto.
    const b64 = b64Of(enc, shuffledB64(seed));
    const CH = 65536;
    const parts = [];
    for (let i = 0; i < b64.length; i += CH) parts.push('[[' + b64.slice(i, i + CH) + ']]');
    const head = `-- [Hyperium] ${opts.tag || ''}\n`;
    const tail = `local ${ET} = _G[${E2(GK.vm)}]\nif not ${ET} then error(${E2('[Hyperium] loader desactualizado, descarga el loader de nuevo')}, 0) end\n${splitEntryTail(opts, BT, ET)}`;
    const lit = parts.join(', ');
    return head +
`local ${BT} = {${lit}}
local ${ET} = _G[${E2(GK.vm)}]
if not ${ET} then
pcall(function() if type(getgenv) == 'function' then ${ET} = rawget(getgenv(), ${E2(GK.vm)}) end end)
end
if not ${ET} then
pcall(function() local fe = getfenv and getfenv(0) if fe then ${ET} = fe[${E2(GK.vm)}] end end)
end
if not ${ET} then error(${E2('[Hyperium] loader desactualizado, descarga el loader de nuevo')}, 0) end
pcall(function() _G[${E2(GK.b64Len)}] = ${b64.length} end)
pcall(function() local fe = getfenv and getfenv(0) if fe then fe[${E2(GK.b64Len)}] = ${b64.length} end end)
pcall(function() _G[${E2(GK.blobLen)}] = ${enc.length} end)
pcall(function() local fe = getfenv and getfenv(0) if fe then fe[${E2(GK.blobLen)}] = ${enc.length} end end)
local ${VT} = _G[${E2(GK.ver)}]
if not ${VT} then
pcall(function() if type(getgenv) == 'function' then ${VT} = rawget(getgenv(), ${E2(GK.ver)}) end end)
end
if not ${VT} then
pcall(function() local fe = getfenv and getfenv(0) if fe then ${VT} = fe[${E2(GK.ver)}] end end)
end
if not ${VT} or ${VT} < 6 then error(${E2('[Hyperium] loader desactualizado, descarga el loader de nuevo')}, 0) end
if ${VT} >= 6 then
  ${splitEntryTail(opts, BT, ET)}
end
do
  local _t0 = os.clock()
  ${BT} = table.concat(${BT})
end
if #${BT} < ${b64.length} then error(${E2('[Hyperium] el ejecutor cortó el blob: ')} .. #${BT} .. ' de ${b64.length} bytes', 0) end
${splitEntryTail(opts, BT, ET)}`;
  })() : null;
  if (opts.mangle !== false) {
    // Renombrado sistematico: TODOS los locales internos del runtime reciben tokens propios
    // de la semilla (por tokens, sin tocar cadenas, campos ni claves). La lista historica
    // queda despues como cinturon extra.
    globalThis.__ENGINE_BASE = lua;
    let out = renameLocals(lua, newTok, globalThis.__ONLY);
    for (const n of ['_NX','_x','_S0','_S','_blob','_bch','_bdec','_pos','_u8','_uv','_sv','_str','_de','_k','_P','_proto','_pack','_unpack','_band','_bor','_bxor','_shl','_shr','_run','_cf','_ver','_pass','_j1','_j2','_i','_exp','_v','b32']) {
      out = out.replace(new RegExp('\\b' + n + '\\b', 'g'), newTok());
    }
    if (selC === 0) out = luraphShorten(out, seed);
    out = out.split('\n').filter((l) => l.trim().length > 0).map((l) => l.replace(/^[ \t]+/, '')).join('\n');
    return SPLIT ? { engine: out, data: DATA } : out;
  }
  return SPLIT ? { engine: lua, data: DATA } : lua;
}

// Aegis (estilo Luraph v14.9): la misma maquinaria del runtime se entrega como una tabla
// de metodos que termina en }):A()(...). El arranque es una maquina de estados con saltos
// senuelo; los chequeos de entorno (AE + GD + ATX) corren en el estado 0 ANTES del
// descifrado, el blob viaja en el campo G como binario con escapes y el resto del runtime
// vive en el ultimo estado. Los metodos senuelo rellenan la tabla con aritmetica opaca.
function aegisWrapLua(lua, ctx) {
  const { seed, guard, antiEnv, chunkKeys, burnKeys, ksExpr } = ctx;
  let t = (seed ^ 0x41454749) >>> 0;
  const rnd = () => { t = (t * 1664525 + 1013904223) >>> 0; return t; };
  const A1 = 'abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ';
  const KW2 = new Set(['if', 'in', 'do', 'or']);
  const usedN = new Set();
  const big = () => 100000 + (rnd() % 8999999);
  const sent = () => 1000 + (rnd() % 89999);
  const take = (markStart, markEnd) => {
    const i0 = lua.indexOf(markStart);
    if (i0 < 0) return null;
    const i1 = lua.indexOf(markEnd, i0);
    if (i1 < 0) throw new Error('aegis: marca sin cierre ' + markStart);
    const block = lua.slice(i0 + markStart.length, i1);
    const i2 = i1 + markEnd.length;
    return { block: block.replace(/\n$/, ''), cut: [i0, i2] };
  };
  const mAE = antiEnv ? take('--AG_AE\n', '--AG_AE_END\n') : null;
  const mGD = guard ? take('--AG_GD\n', '--AG_GD_END\n') : null;
  // AE y GD salen del flujo y corren antes del body; el resto corre igual que en vm7
  const cutRange = (s, r) => s.slice(0, r[0]) + s.slice(r[1]);
  let body = lua;
  if (mGD) body = cutRange(body, mGD.cut);
  if (mAE) body = cutRange(body, mAE.cut);
  body = body.replace(/^-- {2}Protect by \[(?:Hyperium)\][^\n]*\n/, '');
  const blobRe = /^local _blob = \(function\(\) local A='[\s\S]*?end\)\(\)/m;
  if (!blobRe.test(body)) throw new Error('aegis: no se encontro el blob');
  const nm = () => {
    for (;;) {
      const s = A1[rnd() % 52] + A1[rnd() % 52];
      if (KW2.has(s) || usedN.has(s)) continue;
      usedN.add(s);
      if (new RegExp('\\b' + s + '\\b').test(body)) { usedN.delete(s); continue; }
      return s;
    }
  };
  const D = nm(), FR = nm(), BF = nm(), gK = nm(), gCm = nm();
  let AF = 'a';
  if (new RegExp('\\ba\\b').test(body)) AF = nm(); else usedN.add('a');
  const fType = nm(), fMath = nm(), fStr = nm(), fTab = nm(), fBit = nm(), fPc = nm(), fRaw = nm(), fSel = nm(), fG = nm();
  const eT = nm(), sT = nm(), cM = nm(), nT = nm(), Rn = nm();
  const aeQ = mAE ? nm() : null;
  const gdQ = mGD ? nm() : null;
  const S0 = big(), S1 = big(), D1 = big(), D2 = big(), D3 = big();
  const SC = sent();
  let SC2 = sent(); while (SC2 === SC) SC2 = sent();
  let SC3 = sent(); while (SC3 === SC || SC3 === SC2) SC3 = sent();
  const Rv = [];
  for (let k = 0; k < 16; k++) Rv.push(big());
  const Rref = () => D + '.R[' + (rnd() % 16) + ']';
  const OVMB = ovmIifeLua(seed, D + ':' + gCm + '()');
  body = body.replace(blobRe, OVMB);
  if (burnKeys) {
    const bmark = OVMB;
    const bcnt = body.split(bmark).length - 1;
    if (bcnt !== 1) throw new Error('blob call not unique: ' + bcnt);
    const bset = D + '.' + gK + '={' + chunkKeys.map((k, i) => '((' + ksExpr + ' + ' + (i * 1000003) + ' + ' + ((i + 7) * 104729) + ') % 2147483647)').join(',') + '}\n';
    body = body.replace(bmark, bset + bmark);
  }
  // ---- metodos senuelo estilo Luraph: aritmetica opaca, referencias a R y centinelas ----
  const decos = [];
  for (let k = 0; k < 8; k++) {
    const N = nm();
    const sA = sent(), sB = sent();
    const shape = (rnd() + k) % 5;
    const p = [nm(), nm(), nm(), nm(), nm(), nm()], v0 = nm(), v1 = nm(), lp = nm();
    if (shape === 0) {
      decos.push(`${N}=function(${D},${p[0]},${p[1]},${p[2]}) local ${v0},${v1},${p[2]}=${p[0]},${p[1]},${big()};for ${lp}=${big()},${big()} do ${v0},${v1},${p[2]}=${p[2]},${v0},${v1};if ${v0}==${big()} then continue;end;if ${v1}~=${big()} then ${p[2]}=(${p[2]}+${Rref()})%${big()} else return ${sA},${p[2]},${v1} end end;return nil,${v1},(${p[2]});end,`);
    } else if (shape === 1) {
      decos.push(`${N}=function(${D},${p[0]},${p[1]},${p[2]},${p[3]}) local ${lp},${v0}=${p[0]} or 0,${p[1]} or 0;repeat if ${lp}==${big()} then ${v0}=(${v0}*${Rref()})%${big()};${lp}=${lp}+1;continue;end;if ${v0}~=${big()} then return ${lp},nil,${v0},${p[2]} end;${lp}=${lp}+1;until ${lp}>${big()};return nil,${v0};end,`);
    } else if (shape === 2) {
      decos.push(`${N}=function(${D},${p[0]},${p[1]},${p[2]}) local ${v0}=(${p[0]} or 0)+${big()};while ${v0}<${big()} do ${v0}=${v0}+(${p[1]} or 1);if ${v0}%${big()}==0 then ${v0}=${v0}+1 else return ${v0},nil,${p[2]} end end;return nil,(${v0});end,`);
    } else if (shape === 3) {
      decos.push(`${N}=function(${D},${p[0]},${p[1]},${p[2]},${p[3]},${p[4]},${p[5]}) ${p[5]}=nil;${p[2]}=nil;${p[0]}=nil;${p[4]}=nil;${p[1]}=nil;${p[3]}=nil;return ${p[2]},${p[0]},${p[5]},${p[4]},${p[1]},${p[3]};end,`);
    } else {
      decos.push(`${N}=function(${D},${p[0]},${p[1]},${p[2]},${p[3]}) (${p[1]})[${big()}]=(${Rref()});if not ${p[0]}[${big()}] then (${p[0]})[${big()}]=(${sent()}+(${Rref()}+(-${Rref()}+${p[3]})));${p[3]}=(${sent()}+(${Rref()}%${big()}));(${p[2]})[${big()}]=(function() local ${v0},${v1};${v0},${v1}=${D}:${sT}(${p[2]});if ${v0}==-0x2 then return ${v1};else if ${v0}==-0x1 then return;end;end;end);return ${sA},${p[3]};else ${p[3]}=${D}:${eT}();end;return ${p[3]};end,`);
    }
  }
  // ---- probe: dos tandas con centinelas, envueltas en pcall ----
  const eTfn = `${eT}=function(${D},${nm()},${nm()},${nm()})
  local x,g,ok
  x=(0)
  repeat
    ok,x,g=pcall(${D}.${sT},${D},g,x)
    if not ok then return false end
    if x==${SC2} then continue end
    if x==-0x2 then return false end
    break
  until false
  return g
end,`;
  const sTfn = `${sT}=function(${D},${nm()},${nm()})
  if ${D}.${fType}(1) ~= 'number' or ${D}.${fType}('') ~= 'string' or ${D}.${fType}(nil) ~= 'nil' then return -0x2, false end
  if ${D}.${fStr}.byte('AZ', 1, 2) ~= 0x41 or ${D}.${fSel}(2, ${D}.${fStr}.byte('AZ', 1, 2)) ~= 0x5A then return -0x2, false end
  if ${D}.${fStr}.char(72, 0b1000001) ~= 'HA' or ${D}.${fStr}.rep('ab', 3) ~= 'ababab' then return -0x2, false end
  if ${D}.${fMath}.floor(7.5) ~= 7 or ${D}.${fMath}.max(3, 9) ~= 9 or ${D}.${fMath}.abs(-4) ~= 4 then return -0x2, false end
  if ${D}.${fTab}.concat({ 5, 6 }, 'q') ~= '5q6' then return -0x2, false end
  if ${D}.${fBit} and ${D}.${fBit}.bxor(0xA5A5A5A5, 0x5A5A5A5A) ~= 0xFFFFFFFF then return -0x2, false end
  return ${SC2}, nil
end,
`;
  // segunda tanda: identidad de globals via rawget y gancho de depuracion
  const sT2fn = `${sT}=function(${D},${nm()},${nm()})
  if ${D}.${fRaw}(${D}.${fG}, 'string') ~= string then return -0x2, false end
  if ${D}.${fRaw}(${D}.${fG}, 'math') ~= math then return -0x2, false end
  if ${D}.${fRaw}(${D}.${fG}, 'pcall') ~= pcall then return -0x2, false end
  if ${D}.${fRaw}(${D}.${fG}, 'rawget') ~= rawget then return -0x2, false end
  if ${D}.${fRaw}(${D}.${fG}, 'select') ~= select then return -0x2, false end
  local hb = ${D}.${fSel}(2, pcall(function() if debug and debug.gethook then return debug.gethook() end end))
  if hb ~= nil then return -0x2, false end
  return ${SC3}, true
end,`;
  const stripDo = (blk) => blk.replace(/^do\n/, '').replace(/\nend$/, '');
  const aeFn = mAE ? `${aeQ}=function(${D},${nm()})\n${stripDo(mAE.block)}\n  return true\nend,` : '';
  const gdFn = mGD ? `${gdQ}=function(${D},${nm()})\n${stripDo(mGD.block)}\n  return true\nend,` : '';
  const stv = nm();
  const stageFn = `${nT}=function(${D},${FR},${nm()},${nm()},${nm()})
  local ${stv}=${FR}[0X30]
  if ${stv}==${S0} then
    local x=${D}:${eT}()
${mAE ? `    if not ${D}:${aeQ}() then return -0x1 end` : ''}
${mGD ? `    if not ${D}:${gdQ}() then return -0x1 end` : ''}
    if not x then return -0x1 end
    ${FR}[0X30]=${S1}
    return ${SC}
  elseif ${stv}==${D1} then ${FR}[0X30]=${S0};return ${SC}
  elseif ${stv}==${D2} then ${FR}[0X30]=${D1};return ${SC}
  elseif ${stv}==${S1} then return -0x2
  elseif ${stv}==${D3} then ${FR}[0X30]=${S1};return ${SC}
  else ${FR}[0X30]=${S1};return ${SC}
  end
end,`;
  return `--  Protect by [Hyperium] And its website: [https://hyperium.up.railway.app]
-- This file was protected using Aegis Obfuscator v1.0 [https://hyperium.up.railway.app/]

return({
${decos.join('\n')}${fType}=type,${fMath}=math,${fStr}=string,${fTab}=table,${fBit}=bit32,${fPc}=pcall,${fRaw}=rawget,${fSel}=select,${fG}=_G,
${Rn}={${Rv.join(',')}},
${eTfn}
${sTfn}${sT2fn}
${aeFn}${gdFn}
${cM}=function(${D},${FR},...)
${body}
end,
${stageFn}
${AF}=function(${D},...)
  local ${FR}={}
  ${FR}[0X30]=(${S0})
  local o
  repeat
    o=${D}:${nT}(${FR})
    if o==${SC} then continue end
    if o~=-0x2 then return end
    break
  until false
  return ${D}:${cM}(${FR}, ...)
end,
${BF}='__AEGIS_BLOB_CH__',
${gK}={${(burnKeys ? '' : chunkKeys.join(','))}},
${gCm}=function(${D})
  local o={}
  for i=1,#${D}.${BF} do
    local c=${D}.${BF}[i]
    local s=${D}.${gK}[i]%2147483647
    if s<=0 then s=s+2147483646 end
    local t={}
    for j=1,#c do
      s=(s*16807)%2147483647
      t[j]=string.char((string.byte(c,j)-s%256)%256)
    end
    o[i]=table.concat(t)
    ${D}.${BF}[i]=nil
  end
  return table.concat(o)
end,
}):${AF}(...);
`;
}
