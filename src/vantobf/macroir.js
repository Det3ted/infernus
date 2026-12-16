// macroir.js - AutoMacros de Aegis: reescritura de patrones sobre el IR ya compilado,
// estilo Luraph. Todo lo que aplica aqui preserva el comportamiento exacto del script:
// plegado de constantes (+ - *), identidades algebraicas, fusion de aritmetica encadenada
// en superinstrucciones, condiciones constantes, codigo muerto tras RETURN, dobles
// negaciones, concatenaciones literales, LEN y UNM sobre literales, y saltos al siguiente.
// Se aplica sola (automacros), solo en Aegis, escalando con el modo:
// bajo = saltos triviales; medio = + constantes/identidades/fusion; alto = todo.
import { OP, OP_NAMES } from './vm.js';

const JUMPLIKE = new Set([OP.JMP, OP.FORPREP, OP.FORLOOP, OP.TFORLOOP]);
const COND = new Set([OP.TEST, OP.EQ, OP.LT, OP.LE, OP.EQK, OP.LTK, OP.LEK, OP.TFORCALL]);
const ARITH_K = new Map([
  [OP.ADDK, (a, b) => a + b],
  [OP.SUBK, (a, b) => a - b],
  [OP.MULK, (a, b) => a * b],
]);
const FUSED_NAMES = new Set(OP_NAMES.filter(n => /^(MULK|ADDK|SUBK|DIVK)_(ADDK|SUBK|MULK|DIVK)$/.test(n)));

function byteCmp(a, b) {
  const ba = Buffer.from(a, 'utf8'), bb = Buffer.from(b, 'utf8');
  const n = Math.min(ba.length, bb.length);
  for (let i = 0; i < n; i++) if (ba[i] !== bb[i]) return ba[i] < bb[i] ? -1 : 1;
  return ba.length === bb.length ? 0 : (ba.length < bb.length ? -1 : 1);
}
function luaEq(a, b) {
  if (typeof a === 'number' && typeof b === 'number') return a === b;
  if (typeof a === 'string' && typeof b === 'string') return a === b;
  if (typeof a === 'boolean' && typeof b === 'boolean') return a === b;
  return false; // tipos distintos: nil vs x y tabla vs tabla constante no ocurren aqui
}
const truthyOf = (v) => (v === false ? false : true);

// regs que escribe una instruccion (sobreampliado a proposito)
function writes(ins) {
  const o = ins.o;
  if (o === OP.CALL || o === OP.VARARG) { const r = []; for (let i = 0; i <= 25; i++) r.push(ins.a + i); return r; }
  if (o === OP.SELF || o === OP.SELF_CALL) return [ins.a, ins.a + 1];
  if (o === OP.LOADNIL) { const r = []; for (let i = 0; i <= (ins.b | 0) + 1; i++) r.push(ins.a + i); return r; }
  if (o === OP.FORPREP || o === OP.FORLOOP) { const r = []; for (let i = 0; i <= 4; i++) r.push(ins.a + i); return r; }
  if (o === OP.TFORCALL || o === OP.TFORLOOP) { const r = []; for (let i = 0; i <= 5; i++) r.push(ins.a + i); return r; }
  if (o === OP.EQ || o === OP.LT || o === OP.LE || o === OP.EQK || o === OP.LTK || o === OP.LEK ||
      o === OP.TEST || o === OP.JMP || o === OP.BOXSET || o === OP.BOXNEW || o === OP.SETLIST) return [];
  return [ins.a];
}

export function autoMacros(protos, opts = {}) {
  const level = opts.mode === 'high' ? 3 : opts.mode === 'medium' ? 2 : 1;
  let st = (opts.seed ^ 0x51ce0b5) >>> 0;
  const rnd = () => { st = (st * 1664525 + 1013904223) >>> 0; return st; };
  const skipPct = level >= 3 ? 10 : level === 2 ? 6 : 0;
  let total = 0;
  for (const fn of protos) total += protoMacros(fn, level, rnd, skipPct, opts);
  return total;
}

function protoMacros(fn, level, rnd, skipPct, opts) {
  const code = fn.code, k = fn.k;
  const addK = (v) => {
    const key = typeof v === 'string' ? 's:' + v : 'n:' + v;
    if (fn.kMap.has(key)) return fn.kMap.get(key);
    const idx = k.length; k.push(v); fn.kMap.set(key, idx); return idx;
  };
  let applied = 0;
  const maybe = () => !(skipPct > 0 && (rnd() % 100) < skipPct);

  for (let pass = 0; pass < 5; pass++) {
    const n = code.length;
    // objetivos de salto absolutos, y la instruccion que un condicional puede saltarse
    const targets = new Set(), origT = new Map(), skipAfter = new Set();
    for (let i = 0; i < n; i++) {
      const ins = code[i];
      if (JUMPLIKE.has(ins.o)) { const t = i + 1 + (ins.b | 0); targets.add(t); origT.set(i, t); }
      if (COND.has(ins.o)) skipAfter.add(i + 1);
    }
    const del = new Set();
    let changed = false;

    // recorrido lineal por tramos (los objetivos de salto cortan el analisis de constantes)
    let track = new Map(); // reg -> {k:idx} | {bool:0|1}
    for (let i = 0; i < n; i++) {
      if (targets.has(i)) track = new Map();
      const ins = code[i];
      const o = ins.o;
      // P5: salto al siguiente = borrable siempre (flujo-neutro incluso si alguien lo apunta)
      if (o === OP.JMP && (ins.b | 0) === 0) { del.add(i); changed = true; applied++; track = new Map(); continue; }
      // P4: condicion constante
      if (level >= 3 && COND.has(o) && o !== OP.TFORCALL && i + 1 < n && code[i + 1].o === OP.JMP &&
          !skipAfter.has(i) && !targets.has(i + 1) && track.size) {
        let res = null;
        const kvA = track.has(ins.a) ? (track.get(ins.a).bool !== undefined ? (track.get(ins.a).bool === 1) : k[track.get(ins.a).k]) : undefined;
        if (o === OP.TEST) { if (kvA !== undefined) res = truthyOf(kvA); }
        else if (o === OP.EQK) { if (kvA !== undefined && ins.b < k.length) res = luaEq(kvA, k[ins.b]); }
        else if (o === OP.EQ) {
          const kvB = track.has(ins.b) ? (track.get(ins.b).bool !== undefined ? (track.get(ins.b).bool === 1) : k[track.get(ins.b).k]) : undefined;
          if (kvA !== undefined && kvB !== undefined) res = luaEq(kvA, kvB);
        } else { // LTK / LEK / LT / LE
          const kvB = (o === OP.LTK || o === OP.LEK) ? k[ins.b]
            : (track.has(ins.b) && track.get(ins.b).k !== undefined ? k[track.get(ins.b).k] : undefined);
          if (kvA !== undefined && kvB !== undefined && typeof kvA === typeof kvB) {
            const c = typeof kvA === 'string' ? byteCmp(kvA, kvB) : (kvA < kvB ? -1 : kvA > kvB ? 1 : 0);
            res = (o === OP.LTK || o === OP.LT) ? c < 0 : c <= 0;
          }
        }
        if (res !== null) {
          const skipNext = (res !== (ins.c === 1));
          if (skipNext) { del.add(i); del.add(i + 1); }
          else { del.add(i); }
          changed = true; applied++;
          track = new Map();
          continue;
        }
      }
      // patrones que dependen de constantes en registros
      if (track.size) {
        // P1+P2: identidad algebraica y plegado de constantes con XK
        if (ARITH_K.has(o)) {
          const ky = k[ins.c];
          const srcT = track.get(ins.b);
          const f = ARITH_K.get(o);
          if (typeof ky === 'number' && srcT && srcT.k !== undefined && typeof k[srcT.k] === 'number' && maybe()) {
            ins.o = OP.LOADK; ins.b = addK(f(k[srcT.k], ky)); ins.c = 0; ins.d = undefined;
            applied++; changed = true;
            track.set(ins.a, { k: ins.b });
            continue;
          }
          if (level >= 2 && typeof ky === 'number' && (o === OP.ADDK || o === OP.SUBK) && ky === 0 && maybe()) {
            if (ins.b === ins.a) { del.add(i); changed = true; applied++; }
            else { ins.o = OP.MOVE; ins.c = 0; applied++; changed = true; track.delete(ins.a); }
            continue;
          }
          if (level >= 2 && o === OP.MULK && ky === 1 && maybe()) {
            if (ins.b === ins.a) { del.add(i); changed = true; applied++; }
            else { ins.o = OP.MOVE; ins.c = 0; applied++; changed = true; track.delete(ins.a); }
            continue;
          }
          // P3: fusion XK+YK en superinstruccion cuando el registro no es constante
          if (level >= 2 && !opts.noFuse && srcT === undefined && i + 1 < n && !targets.has(i + 1) && !skipAfter.has(i + 1)) {
            const n2 = code[i + 1];
            if (ARITH_K.has(n2.o) && n2.a === ins.a && n2.b === ins.a && typeof k[n2.c] === 'number') {
              const xName = NAMEK(o), yName = NAMEK(n2.o);
              if (xName && yName && FUSED_NAMES.has(xName + '_' + yName)) {
                ins.o = OP[xName + '_' + yName]; ins.d = n2.c;
                del.add(i + 1); applied++; changed = true;
              }
            }
          }
        }
        // P8: NOT sobre constante; doble NOT
        if (o === OP.NOT) {
          const srcT = track.get(ins.b);
          if (srcT && maybe()) {
            const t = srcT.bool !== undefined ? srcT.bool === 1 : truthyOf(k[srcT.k]);
            ins.o = OP.LOADBOOL; ins.b = t ? 0 : 1; ins.c = 0;
            track.set(ins.a, { bool: t ? 0 : 1 });
            applied++; changed = true; continue;
          }
        }
        // UNM sobre constante numerica
        if (o === OP.UNM) {
          const srcT = track.get(ins.b);
          if (srcT && srcT.k !== undefined && typeof k[srcT.k] === 'number' && maybe()) {
            ins.o = OP.LOADK; ins.b = addK(-k[srcT.k]); ins.c = 0;
            track.set(ins.a, { k: ins.b }); applied++; changed = true; continue;
          }
        }
        // LEN sobre cadena literal
        if (o === OP.LEN) {
          const srcT = track.get(ins.b);
          if (srcT && srcT.k !== undefined && typeof k[srcT.k] === 'string' && maybe()) {
            ins.o = OP.LOADK; ins.b = addK(Buffer.byteLength(k[srcT.k], 'utf8')); ins.c = 0;
            track.set(ins.a, { k: ins.b }); applied++; changed = true; continue;
          }
        }
        // CONCAT de literales de cadena consecutivos
        if (o === OP.CONCAT && level >= 3) {
          const parts = [];
          let ok = true;
          for (let r = ins.b; r <= ins.c; r++) {
            const t = track.get(r);
            if (!t || t.k === undefined || typeof k[t.k] !== 'string') { ok = false; break; }
            parts.push(k[t.k]);
          }
          if (ok && maybe()) {
            ins.o = OP.LOADK; ins.b = addK(parts.join('')); ins.c = 0;
            track.set(ins.a, { k: ins.b }); applied++; changed = true; continue;
          }
        }
      }
      // actualizacion del analisis de constantes
      const ws = writes(ins);
      for (const r of ws) track.delete(r);
      if (o === OP.LOADK && typeof k[ins.b] !== 'number' && typeof k[ins.b] !== 'string') track.delete(ins.a);
      else if (o === OP.LOADK) track.set(ins.a, { k: ins.b });
      else if (o === OP.LOADBOOL && ins.c === 0) track.set(ins.a, { bool: ins.b ? 1 : 0 });
      else if (o === OP.MOVE && track.has(ins.b)) track.set(ins.a, track.get(ins.b));
    }
    // P6: codigo muerto tras RETURN
    for (let i = 0; i < n; i++) {
      if (code[i].o !== OP.RETURN) continue;
      for (let j = i + 1; j < n; j++) {
        if (targets.has(j) || skipAfter.has(j)) break;
        const cj = code[j];
        if (JUMPLIKE.has(cj.o) || COND.has(cj.o) || cj.o === OP.RETURN) break;
        del.add(j); changed = true; applied++;
      }
    }
    if (!changed || del.size === 0) break;
    // reconstruccion + remapeo de saltos
    const keep = [];
    for (let i = 0; i < n; i++) if (!del.has(i)) keep.push(i);
    if (keep.length === n) break;
    const newIdx = new Map(); for (let x = 0; x < keep.length; x++) newIdx.set(keep[x], x);
    const out = [];
    for (const i of keep) {
      const ins = code[i];
      if (JUMPLIKE.has(ins.o)) {
        let t = origT.get(i);
        while (!newIdx.has(t)) t++; // solo se borran saltos-al-siguiente: el siguiente vivo conserva el flujo
        ins.b = newIdx.get(t) - (newIdx.get(i) + 1);
      }
      out.push(ins);
    }
    for (let x = 0; x < out.length; x++) code[x] = out[x];
    code.length = out.length;
  }
  return applied;
}
function NAMEK(o) { return o === OP.ADDK ? 'ADDK' : o === OP.SUBK ? 'SUBK' : o === OP.MULK ? 'MULK' : o === OP.DIVK ? 'DIVK' : null; }

// ================= blindaje estatico (solo Aegis) =================

// Rangos calientes: cuerpos de bucles (for numerico, for generico, while/repeat). Dentro
// de ellos no se insertan predicados ni reconstrucciones: se ejecutarian en cada vuelta y
// el coste del blindaje se pagaria en los bucles calientes. Fuera de los bucles cuesta una
// sola vez y el valor anti-deobf se mantiene (casi todo el codigo real es linea recta).
function hotRanges(fn) {
  const code = fn.code, n = code.length;
  const spans = [];
  for (let i = 0; i < n; i++) {
    const ins = code[i];
    if (!JUMPLIKE.has(ins.o)) continue;
    const t = i + 1 + (ins.b | 0);
    if (t < 0 || t > n) continue;
    if (ins.o === OP.FORPREP) spans.push([i + 1, t]);
    else if (ins.o === OP.TFORLOOP) { if (t <= i) spans.push([t, i]); }
    else if (ins.o === OP.JMP && t < i) spans.push([t, i]);
  }
  if (!spans.length) return [];
  spans.sort((a, b) => a[0] - b[0]);
  const out = [spans[0].slice()];
  for (let k = 1; k < spans.length; k++) {
    const last = out[out.length - 1];
    if (spans[k][0] <= last[1] + 1) last[1] = Math.max(last[1], spans[k][1]);
    else out.push(spans[k].slice());
  }
  return out;
}
function inHot(ranges, i) {
  for (const [lo, hi] of ranges) if (i >= lo && i <= hi) return true;
  return false;
}


// Reconstruccion de enteros: una constante entera nunca viaja tal cual. Se parte como
// a1 * 2^s + b1 y se reconstruye con MULK/ADDK al ejecutar (exacto en doubles), con
// recursion opcional sobre a1. Un analizador estatico ya no encuentra el literal.
export function reconstructInts(protos, opts = {}) {
  const level = opts.mode === 'high' ? 3 : opts.mode === 'medium' ? 2 : 1;
  if (level < 2) return 0;
  let st = (opts.seed ^ 0x1a7e55) >>> 0;
  const rnd = () => { st = (st * 1664525 + 1013904223) >>> 0; return st; };
  const pPct = level === 3 ? 50 : 25;
  let total = 0;
  for (const fn of protos) total += protoReconstruct(fn, rnd, pPct);
  return total;
}

function protoReconstruct(fn, rnd, pPct) {
  const code = fn.code, k = fn.k;
  const hot = hotRanges(fn);
  const addK = mkAddK(fn);
  const skipAfter = new Set();
  for (let i = 0; i < code.length; i++) if (COND.has(code[i].o)) skipAfter.add(i + 1);
  const eligible = (i) => {
    const ins = code[i];
    if (ins.o !== OP.LOADK) return false;
    const v = k[ins.b];
    return typeof v === 'number' && Number.isInteger(v) && Math.abs(v) >= 64 && Math.abs(v) < 2 ** 31 &&
      !skipAfter.has(i) && !(i > 0 && COND.has(code[i - 1].o)) && !inHot(hot, i);
  };
  const chain = (v, depth) => {
    const s = 4 + (rnd() % 9);
    const a1 = Math.floor(v / 2 ** s), b1 = v - a1 * 2 ** s;
    let seq;
    if (depth < 2 && Math.abs(a1) >= 64 && Math.abs(a1) < 2 ** 31 && (rnd() % 100) < 35) seq = chain(a1, depth + 1);
    else seq = [{ o: OP.LOADK, b: addK(a1) }];
    seq.push({ o: OP.MULK, c: addK(2 ** s) });
    if (b1 !== 0) seq.push({ o: OP.ADDK, c: addK(b1) });
    return seq;
  };
  const out = [];
  const extra = new Map();
  for (let i = 0; i < code.length; i++) {
    const ins = code[i];
    if (eligible(i) && (rnd() % 100) < pPct) {
      const seq = chain(k[ins.b], 0);
      const first = seq[0];
      out.push(first.o === OP.LOADK ? { o: OP.LOADK, a: ins.a, b: first.b, c: 0 } : { o: first.o, a: ins.a, b: ins.a, c: first.c });
      for (let j = 1; j < seq.length; j++) out.push({ o: seq[j].o, a: ins.a, b: ins.a, c: seq[j].c });
      extra.set(i, seq.length - 1);
      continue;
    }
    out.push(ins);
  }
  if (extra.size) {
    const shift = new Array(code.length + 1).fill(0);
    for (const [i, e] of extra) for (let q = i + 1; q <= code.length; q++) shift[q] += e;
    for (let i = 0; i < code.length; i++) {
      const ins = code[i];
      if (JUMPLIKE.has(ins.o)) {
        const t = Math.min(code.length, Math.max(0, i + 1 + (ins.b | 0)));
        ins.b = ins.b + shift[t] - shift[i];
      }
    }
  }
  code.length = 0; for (const x of out) code.push(x);
  return extra.size;
}

// Predicados opacos: bloque que siempre salta el codigo muerto pero cuyo valor depende
// de datos que el analizador estatico no puede resolver sin ejecutar (largo de cadenas
// cifradas en reposo, tamano de tabla). El bloque muerto solo escribe temporarios y
// re-une el flujo en el mismo punto: si el predicado fallara, el resultado es igual.
export function opaquePredicates(protos, opts = {}) {
  const level = opts.mode === 'high' ? 3 : opts.mode === 'medium' ? 2 : 1;
  if (level < 2) return 0;
  let st = (opts.seed ^ 0x7ec4a1) >>> 0;
  const rnd = () => { st = (st * 1664525 + 1013904223) >>> 0; return st; };
  let total = 0;
  for (const fn of protos) total += protoOpaque(fn, level, rnd, opts);
  return total;
}

function randStr(rnd, min, max) {
  const chars = 'abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789';
  const len = min + (rnd() % (max - min + 1));
  let s = '';
  for (let i = 0; i < len; i++) s += chars[rnd() % chars.length];
  return s;
}

function protoOpaque(fn, level, rnd, opts) {
  const code = fn.code;
  const addK = mkAddK(fn);
  const hot = hotRanges(fn);
  const skipAfter = new Set();
  for (let i = 0; i < code.length; i++) if (COND.has(code[i].o)) skipAfter.add(i + 1);
  const t0 = fn.nr, t1 = fn.nr + 1, t2 = fn.nr + 2;
  fn.maxReg = Math.max(fn.maxReg || 0, t2); fn.nr = fn.maxReg + 1;
  const eligible = (i) => {
    const ins = code[i];
    if (COND.has(ins.o) || ins.o === OP.SETLIST || ins.o === OP.RETURN) return false;
    if (skipAfter.has(i)) return false;
    if (inHot(hot, i)) return false;
    if (ins.o === OP.LOADBOOL && ins.c !== 0) return false;
    return true;
  };
  const cap = Math.max(1, Math.ceil(code.length * (level === 3 ? 0.10 : 0.06)));
  const insAt = [];
  for (let i = 0; i < code.length && insAt.length < cap; i++) {
    if ((rnd() % 100) >= (level === 3 ? 8 : 5)) continue;
    if (!eligible(i)) continue;
    insAt.push(i);
  }
  const blocks = new Map(), blockLen = new Map();
  for (const i of insAt) {
    const kind = rnd() % 100;
    const pre = [];
    if (kind < 60) {
      const s = randStr(rnd, 8, 24);
      pre.push({ o: OP.LOADK, a: t0, b: addK(s), c: 0 });
      pre.push({ o: OP.LEN, a: t1, b: t0, c: 0 });
      pre.push({ o: OP.LTK, a: t1, b: addK(s.length + 1), c: 1 });
    } else if (kind < 80) {
      pre.push({ o: OP.NEWTABLE, a: t0, b: 0, c: 0 });
      pre.push({ o: OP.LEN, a: t1, b: t0, c: 0 });
      pre.push({ o: OP.LTK, a: t1, b: addK(1), c: 1 });
    } else {
      const aa = 1 + (rnd() % 100000), bb = 1 + (rnd() % 100000);
      pre.push({ o: OP.LOADK, a: t1, b: addK(aa), c: 0 });
      pre.push({ o: OP.MULK, a: t1, b: t1, c: addK(bb) });
      pre.push({ o: OP.SUBK, a: t1, b: t1, c: addK(aa * bb) });
      pre.push({ o: OP.LTK, a: t1, b: addK(1), c: 1 });
    }
    const junk = [];
    const jBase = 2 + (rnd() % 5);
    // basura de bytecode tambien se adapta al peso: pesado menos, liviano mas
    const junkN = opts.junkLevel === 1 ? Math.max(1, jBase - 1) : opts.junkLevel === 3 ? jBase + 2 : jBase;
    for (let j = 0; j < junkN; j++) {
      const r = rnd() % 6;
      if (r === 0) junk.push({ o: OP.MULK, a: t2, b: t2, c: addK(1 + (rnd() % 999983)) });
      else if (r === 1) junk.push({ o: OP.ADDK, a: t2, b: t2, c: addK(rnd() % 999983) });
      else if (r === 2) junk.push({ o: OP.LOADK, a: t2, b: addK(rnd() % 999983), c: 0 });
      else if (r === 3) junk.push({ o: OP.MODK, a: t2, b: t2, c: addK(2 + (rnd() % 997)) });
      else if (r === 4) {
        // cadena organica: reusa una cadena real de la tabla de constantes y la procesa
        const strs = [];
        for (let q = 0; q < fn.k.length; q++) if (typeof fn.k[q] === 'string' && fn.k[q].length >= 4 && fn.k[q].length <= 64) strs.push(q);
        if (strs.length) {
          junk.push({ o: OP.LOADK, a: t2, b: strs[rnd() % strs.length], c: 0 });
          junk.push({ o: OP.LEN, a: t2, b: t2, c: 0 });
          junk.push({ o: OP.ADDK, a: t2, b: t2, c: addK(rnd() % 999983) });
        } else junk.push({ o: OP.LOADK, a: t2, b: addK(rnd() % 999983), c: 0 });
      } else junk.push({ o: OP.MULK, a: t2, b: t2, c: addK(3 + (rnd() % 99997)) });
    }
    blocks.set(i, { pre, junk });
    blockLen.set(i, pre.length + 1 + junk.length + 1);
  }
  if (!blocks.size) return 0;
  const shift = new Array(code.length + 1).fill(0);
  for (const [i, len] of blockLen) for (let q = i + 1; q <= code.length; q++) shift[q] += len;
  const out = [];
  for (let i = 0; i < code.length; i++) {
    const ins = code[i];
    if (JUMPLIKE.has(ins.o)) {
      const t = Math.min(code.length, Math.max(0, i + 1 + (ins.b | 0)));
      ins.b = ins.b + shift[t] - shift[i];
    }
    out.push(ins);
    if (blocks.has(i)) {
      const { pre, junk } = blocks.get(i);
      for (const pr of pre) out.push({ o: pr.o, a: pr.a, b: pr.b, c: pr.c });
      out.push({ o: OP.JMP, a: 0, b: junk.length + 1, c: 0, _jump: true });
      for (const jj of junk) out.push({ o: jj.o, a: jj.a, b: jj.b, c: jj.c });
      out.push({ o: OP.JMP, a: 0, b: 0, c: 0, _jump: true });
    }
  }
  code.length = 0; for (const x of out) code.push(x);
  return blocks.size;
}

// Desdoblamiento semantico de constantes aritmeticas (solo Aegis, tras el AutoMacros):
// la constante K de un ADDK/SUBK grande nunca viaja entera: se parte en dos mitades que
// el runtime recombina (exacto en doubles porque todo queda entero < 2^31), y a veces la
// operacion se niega (ADDK c -> SUBK -c) para romper pares operador/literal. En MULK el
// factor se parte en dos factores exactos. El plegado de constantes ya corrio antes, asi
// que el auto-macro no deshace esto; los bucles calientes quedan fuera (coste por vuelta).
export function unfoldArith(protos, opts = {}) {
  const level = opts.mode === 'high' ? 3 : opts.mode === 'medium' ? 2 : 1;
  if (level < 2) return 0;
  let st = (opts.seed ^ 0x3f17aa) >>> 0;
  const rnd = () => { st = (st * 1664525 + 1013904223) >>> 0; return st; };
  let total = 0;
  for (const fn of protos) total += protoUnfold(fn, level, rnd);
  return total;
}

function factorPair(v) {
  const av = Math.abs(v);
  for (let d = 2; d * d <= av; d++) {
    if (av % d === 0) return v < 0 ? [-d, av / d] : [d, av / d];
  }
  return null;
}

function protoUnfold(fn, level, rnd) {
  const code = fn.code;
  const addK = mkAddK(fn);
  const hot = hotRanges(fn);
  const skipAfter = new Set();
  for (let i = 0; i < code.length; i++) if (COND.has(code[i].o)) skipAfter.add(i + 1);
  const cap = Math.max(1, Math.ceil(code.length * (level === 3 ? 0.15 : 0.08)));
  const rep = new Map();
  for (let i = 0; i < code.length && rep.size < cap; i++) {
    if (skipAfter.has(i) || inHot(hot, i)) continue;
    const ins = code[i];
    if (ins.o !== OP.ADDK && ins.o !== OP.SUBK && ins.o !== OP.MULK) continue;
    const v = fn.k[ins.c];
    if (typeof v !== 'number' || !Number.isInteger(v) || Math.abs(v) < 4096 || Math.abs(v) >= 2 ** 31) continue;
    const r = rnd() % 100;
    if (r < 12 && (ins.o === OP.ADDK || ins.o === OP.SUBK)) {
      rep.set(i, [{ o: ins.o === OP.ADDK ? OP.SUBK : OP.ADDK, a: ins.a, b: ins.b, c: addK(-v) }]);
      continue;
    }
    if (ins.o === OP.MULK) {
      const parts = factorPair(v);
      if (!parts) continue;
      rep.set(i, [
        { o: OP.MULK, a: ins.a, b: ins.b, c: addK(parts[0]) },
        { o: OP.MULK, a: ins.a, b: ins.a, c: addK(parts[1]) },
      ]);
    } else {
      const half = Math.floor(Math.abs(v) / 3) + (rnd() % Math.max(1, Math.floor(Math.abs(v) / 3)));
      const c1 = v >= 0 ? half : -half;
      const c2 = v - c1;
      if (c1 === 0 || c2 === 0) continue;
      rep.set(i, [
        { o: ins.o, a: ins.a, b: ins.b, c: addK(c1) },
        { o: ins.o, a: ins.a, b: ins.a, c: addK(c2) },
      ]);
    }
  }
  if (!rep.size) return 0;
  const shift = new Array(code.length + 1).fill(0);
  for (const [i, list] of rep) for (let q = i + 1; q <= code.length; q++) shift[q] += list.length - 1;
  const out = [];
  for (let i = 0; i < code.length; i++) {
    const ins = code[i];
    if (JUMPLIKE.has(ins.o)) {
      const t = Math.min(code.length, Math.max(0, i + 1 + (ins.b | 0)));
      ins.b = ins.b + shift[t] - shift[i];
    }
    if (rep.has(i)) { for (const ni of rep.get(i)) out.push({ o: ni.o, a: ni.a, b: ni.b, c: ni.c }); }
    else out.push(ins);
  }
  code.length = 0; for (const x of out) code.push(x);
  return rep.size;
}

// Constantes seuelo: entradas de la tabla de constantes que nadie referencia. Engordan
// el ataque estatico (hay que descifrar y descartar) y no cuestan nada en ejecucion.
export function decoyK(protos, opts = {}) {
  const level = opts.mode === 'high' ? 3 : opts.mode === 'medium' ? 2 : 1;
  if (level < 2) return 0;
  let st = (opts.seed ^ 0xd3c07) >>> 0;
  const rnd = () => { st = (st * 1664525 + 1013904223) >>> 0; return st; };
  let total = 0;
  for (const fn of protos) {
    const n = fn.k.length;
    const cnt = level === 3 ? Math.floor(n * 0.12) + 3 : level === 2 ? Math.floor(n * 0.06) + 2 : 0;
    for (let j = 0; j < cnt; j++) {
      if (rnd() % 100 < 55) mkAddK(fn)(randStr(rnd, 6, 22));
      else mkAddK(fn)((rnd() % 1000000) / 8 + 0.125);
    }
    total += cnt;
  }
  return total;
}

function mkAddK(fn) {
  return (v) => {
    const key = typeof v === 'string' ? 's:' + v : 'n:' + v;
    if (fn.kMap.has(key)) return fn.kMap.get(key);
    const idx = fn.k.length; fn.k.push(v); fn.kMap.set(key, idx); return idx;
  };
}
