// AEG_NO_VIRTUALIZE automatico (solo Aegis).
// Seleccion automatica: funciones sin upvalues y con bucles o llamadas pesadas salen
// de la VM y viajan como Lua nativo (numeros enmascarados, cadenas escapadas, locales
// renombrados). La sustitucion es un trampolin global en el sitio original, asi el
// orden de ejecucion y la semantica quedan exactos. El resto del script sigue cifrado
// en la VM con todo el blindaje (burn, bytecode auto-descifrante, anti-tamper).
// Alternar: VANTOBF_NOVAL=0 desactiva.
import { tokenize } from './lexer.js';
import { renameLocals } from './rename.js';

const HEAVY = new Set(['GetDescendants', 'GetChildren', 'GetPlayers', 'ipairs', 'pairs', 'next',
  'FindFirstChild', 'FindFirstChildOfClass', 'FindFirstChildWhichIsA', 'WaitForChild', 'IsA',
  'GetAttribute', 'SetAttribute', 'GetService', 'GetPropertyChangedSignal', 'Stepped', 'Heartbeat', 'RenderStepped']);
const BUDGET = { high: 0.25, medium: 0.4, low: 0.6 };
const MIN_SCORE = 4;

function spanOf(tokens, sA, sB) { return { a: tokens[sA].a, b: tokens[sB - 1].b }; }

function analyzeAll(ast) {
  const infos = new Map();
  const scopes = [];
  let cur = null;
  const info = (fn) => infos.get(fn);
  function push(fn) {
    if (fn) cur = fn;
    scopes.push({ m: new Map(), fn: cur });
    if (fn && !infos.has(fn)) infos.set(fn, { up: new Set(), glo: new Set(), score: 0, nloops: 0, kids: [] });
  }
  function pop() { scopes.pop(); cur = scopes.length ? scopes[scopes.length - 1].fn : null; }
  function declare(n) { scopes[scopes.length - 1].m.set(n, cur); }
  function ref(n) {
    for (let i = scopes.length - 1; i >= 0; i--) {
      if (scopes[i].m.has(n)) {
        const owner = scopes[i].fn;
        if (cur && owner !== cur) info(cur).up.add(n);
        return;
      }
    }
    if (cur) info(cur).glo.add(n);
  }
  function heavyName(e) {
    if (!e) return null;
    if (e.method) return e.method;
    const f = e.func;
    if (f && f.t === 'Name') return f.name;
    if (f && f.t === 'Index' && f.key && f.key.t === 'Str') return f.key.v;
    return null;
  }
  function walkExpr(e, ld) {
    if (!e || typeof e !== 'object') return;
    switch (e.t) {
      case 'Name': ref(e.name); return;
      case 'Paren': walkExpr(e.e, ld); return;
      case 'Index': walkExpr(e.obj, ld); if (e.key) walkExpr(e.key, ld); return;
      case 'Call': {
        const hn = heavyName(e);
        if (cur && hn && HEAVY.has(hn) && ld > 0) info(cur).score += 3;
        walkExpr(e.func, ld);
        for (const a of e.args) walkExpr(a, ld);
        return;
      }
      case 'Func': {
        const me = cur;
        push(e);
        const inf = info(e);
        if (me) { inf.kids.push(e); }
        for (const pn of e.params) declare(pn);
        walkBlock(e.body, 0);
        pop();
        return;
      }
      case 'Table': for (const en of e.entries) { if (en.k) walkExpr(en.k, ld); walkExpr(en.v, ld); } return;
      case 'Un': walkExpr(e.e, ld); return;
      case 'Bin': walkExpr(e.l, ld); walkExpr(e.r, ld); return;
      default: return;
    }
  }
  function walkBlock(stats, ld) { for (const st of stats) walkStat(st, ld); }
  function loopTick(fn, body) { if (fn) { const inf = info(fn); inf.nloops++; inf.score += body.length * 2; } }
  function walkStat(st, ld) {
    switch (st.t) {
      case 'Local':
        for (const ex of st.exprs) walkExpr(ex, ld);
        for (const nm of st.names) declare(nm);
        return;
      case 'LocalFunc': declare(st.name); walkExpr(st.fn, ld); return;
      case 'FuncStat': walkExpr(st.fn, ld); return;
      case 'Assign':
        for (const tg of st.targets) { if (tg.t === 'Name') ref(tg.name); else walkExpr(tg, ld); }
        for (const ex of st.exprs) walkExpr(ex, ld);
        return;
      case 'CompAssign':
        if (st.target.t === 'Name') ref(st.target.name); else walkExpr(st.target, ld);
        walkExpr(st.expr, ld);
        return;
      case 'ExprStat': walkExpr(st.expr, ld); return;
      case 'If':
        for (const cl of st.clauses) { walkExpr(cl.cond, ld); push(null); walkBlock(cl.body, ld); pop(); }
        if (st.orelse) { push(null); walkBlock(st.orelse, ld); pop(); }
        return;
      case 'While':
        walkExpr(st.cond, ld); loopTick(cur, st.body);
        push(null); walkBlock(st.body, ld + 1); pop();
        return;
      case 'Repeat':
        loopTick(cur, st.body);
        push(null); walkBlock(st.body, ld + 1); walkExpr(st.cond, ld + 1); pop();
        return;
      case 'NumFor':
        walkExpr(st.from, ld); walkExpr(st.to, ld); if (st.step) walkExpr(st.step, ld);
        loopTick(cur, st.body);
        push(null); declare(st.name); walkBlock(st.body, ld + 1); pop();
        return;
      case 'GenFor':
        for (const ex of st.exprs) walkExpr(ex, ld);
        loopTick(cur, st.body);
        push(null); for (const nm of st.names) declare(nm); walkBlock(st.body, ld + 1); pop();
        return;
      case 'Do': push(null); walkBlock(st.body, ld); pop(); return;
      case 'Return': for (const ex of st.exprs) walkExpr(ex, ld); return;
      default: return;
    }
  }
  push(null);
  walkBlock(ast, 0);
  pop();
  for (const [, inf] of infos) {
    let t = inf.score;
    for (const k of inf.kids) { const ki = infos.get(k); if (ki) t += ki.score * 0.5; }
    inf.total = t;
  }
  return infos;
}

// true si el cuerpo usa '...' que se liga a un vararg EXTERNO a la fn
function externalVararg(fn, tokens) {
  if (fn.isVararg) return false;
  if (fn._fnA === undefined) return true;
  const nested = [];
  (function rec(sts) {
    for (const st of sts) {
      if (st.t === 'FuncStat' || st.t === 'LocalFunc') collect(st.fn);
      if (st.t === 'Local') for (const ex of st.exprs) collectExpr(ex);
      if (st.t === 'Assign') for (const ex of st.exprs) collectExpr(ex);
      if (st.t === 'ExprStat') collectExpr(st.expr);
      if (st.t === 'Return') for (const ex of st.exprs) collectExpr(ex);
      const blocks = [];
      if (st.t === 'If') { for (const cl of st.clauses) blocks.push(cl.body); if (st.orelse) blocks.push(st.orelse); }
      if (st.t === 'While' || st.t === 'Repeat' || st.t === 'NumFor' || st.t === 'GenFor' || st.t === 'Do') blocks.push(st.body);
      for (const b of blocks) rec(b);
    }
  })(fn.body);
  function collectExpr(e) { if (e && e.t === 'Func') collect(e); if (e && e.t === 'Call') { collectExpr(e.func); for (const a of e.args) collectExpr(a); } if (e && e.t === 'Table') for (const en of e.entries) { if (en.k) collectExpr(en.k); collectExpr(en.v); } if (e && e.t === 'Bin') { collectExpr(e.l); collectExpr(e.r); } if (e && e.t === 'Un') collectExpr(e.e); if (e && e.t === 'Paren') collectExpr(e.e); if (e && e.t === 'Index') { collectExpr(e.obj); if (e.key) collectExpr(e.key); } }
  function collect(f) { if (f._fnA === undefined) return; nested.push([tokens[f._fnA].a, tokens[f._fnB - 1].b]); (function rb(sts) { for (const st of sts) { if (st.t === 'FuncStat' || st.t === 'LocalFunc') collect(st.fn); if (st.t === 'Local') for (const ex of st.exprs) collectExpr(ex); if (st.t === 'Assign') for (const ex of st.exprs) collectExpr(ex); if (st.t === 'ExprStat') collectExpr(st.expr); if (st.t === 'Return') for (const ex of st.exprs) collectExpr(ex); const blocks = []; if (st.t === 'If') { for (const cl of st.clauses) blocks.push(cl.body); if (st.orelse) blocks.push(st.orelse); } if (st.t === 'While' || st.t === 'Repeat' || st.t === 'NumFor' || st.t === 'GenFor' || st.t === 'Do') blocks.push(st.body); for (const b of blocks) rb(b); } })(f.body); }
  for (let i = fn._fnA; i < fn._fnB; i++) {
    const t = tokens[i];
    if (t.type === 'punct' && t.value === '...') {
      let inside = false;
      for (const [na, nb] of nested) if (t.a >= na && t.b <= nb) { inside = true; break; }
      if (!inside) return true;
    }
  }
  return false;
}

function collectFuncs(ast, topFns) {
  const out = [];
  const visit = (e) => {
    if (!e || typeof e !== 'object') return;
    if (Array.isArray(e)) { e.forEach(visit); return; }
    if (e.t === 'Func' && topFns.indexOf(e) < 0 && e._fnA !== undefined) out.push(e);
    for (const k of Object.keys(e)) {
      const v = e[k];
      if (Array.isArray(v)) v.forEach(visit);
      else if (v && typeof v === 'object') visit(v);
    }
  };
  visit(ast);
  return out;
}

export function pickNoVirtualize(ast, srcText, tokens, opts) {
  const infos = analyzeAll(ast);
  const mode = opts.mode || 'medium';
  const budget = Math.floor(srcText.length * (BUDGET[mode] || 0.4));
  const cands = [];
  // declaraciones de funcion (FuncStat/LocalFunc) en CUALQUIER nivel, no solo el bloque raiz;
  // una declaracion anidada tomada por la via "expr" hoisteaba `nombre = function nombre()`
  // que es Luau invalido ("Expected '(' when parsing function")
  const stmtFns = new Set();
  const stmts = [];
  (function visitSt(e) {
    if (!e || typeof e !== 'object') return;
    if (Array.isArray(e)) { e.forEach(visitSt); return; }
    if ((e.t === 'FuncStat' || e.t === 'LocalFunc') && e._sA !== undefined && e.fn) { stmts.push(e); stmtFns.add(e.fn); }
    for (const k of Object.keys(e)) {
      const v = e[k];
      if (Array.isArray(v)) v.forEach(visitSt);
      else if (v && typeof v === 'object') visitSt(v);
    }
  })(ast);
  for (const st of stmts) {
    const fn = st.fn, inf = infos.get(fn);
    if (!inf || fn._fnA === undefined) continue;
    if (inf.up.size === 0 && inf.nloops > 0 && inf.total >= MIN_SCORE && !externalVararg(fn, tokens)) {
      cands.push({ fn, inf, kind: st.t === 'FuncStat' ? 'funcstat' : 'localfunc', st, span: spanOf(tokens, st._sA, st._sB), fnSpan: spanOf(tokens, fn._fnA, fn._fnB) });
    }
  }
  const topFns = [];
  for (const st of stmts) topFns.push(st.fn);
  for (const fn of collectFuncs(ast, topFns)) {
    if (stmtFns.has(fn)) continue;
    const inf = infos.get(fn);
    if (inf.up.size === 0 && inf.nloops > 0 && inf.total >= MIN_SCORE && !externalVararg(fn, tokens)) {
      cands.push({ fn, inf, kind: 'expr', span: spanOf(tokens, fn._fnA, fn._fnB), fnSpan: spanOf(tokens, fn._fnA, fn._fnB) });
    }
  }
  if (process.env.VANT_NOVAL_DBG) {
    for (const st of ast) {
      if (st.t === 'FuncStat' || st.t === 'LocalFunc') {
        const inf = infos.get(st.fn);
        console.error('DBG', st.t, st.name || st.target.parts.join('.'), 'up', inf ? inf.up.size : 'noinfo', 'loops', inf && inf.nloops, 'total', inf && inf.total, 'evar', inf && externalVararg(st.fn, tokens));
      }
    }
  }
  cands.sort((x, y) => y.inf.total - x.inf.total);
  const taken = [];
  const picks = [];
  let left = budget;
  for (const c of cands) {
    if (left <= 0) break;
    const bytes = c.span.b - c.span.a;
    if (bytes > left) continue;
    let clash = false;
    for (const t of taken) if (!(c.span.b <= t.a || c.span.a >= t.b)) { clash = true; break; }
    if (clash) continue;
    left -= bytes;
    taken.push(c.span);
    picks.push(c);
  }
  picks.sort((x, y) => x.span.a - y.span.a);
  return picks;
}

export function applyNoVirtualize(srcText, tokens, picks) {
  const repls = [];
  let n = 0;
  for (const p of picks) {
    n++;
    const name = '__AEG_NV_' + n + '_';
    let piece;
    if (p.kind === 'expr') {
      piece = name + ' = ' + srcText.slice(p.fnSpan.a, p.fnSpan.b);
      repls.push({ a: p.fnSpan.a, b: p.fnSpan.b, txt: name + ' ' });
    } else if (p.kind === 'localfunc') {
      const paramTxt = p.fn._pA >= 0 && p.fn._pB > p.fn._pA ? srcText.slice(tokens[p.fn._pA].a, tokens[p.fn._pB - 1].b) : '';
      const bodyTxt = p.fn._bB > p.fn._bA ? srcText.slice(tokens[p.fn._bA].a, tokens[p.fn._bB - 1].b) : '';
      piece = name + ' = function(' + paramTxt + ') ' + bodyTxt + ' end';
      repls.push({ a: p.span.a, b: p.span.b, txt: 'local ' + p.st.name + ' = ' + name + ' ' });
    } else {
      const m = !!p.st.target.method;
      const paramTxt = p.fn._pA >= 0 && p.fn._pB > p.fn._pA ? srcText.slice(tokens[p.fn._pA].a, tokens[p.fn._pB - 1].b) : '';
      const bodyTxt = p.fn._bB > p.fn._bA ? srcText.slice(tokens[p.fn._bA].a, tokens[p.fn._bB - 1].b) : '';
      piece = name + ' = function(' + (m ? 'self' + (paramTxt ? ', ' : '') : '') + paramTxt + ') ' + bodyTxt + ' end';
      const tname = p.st.target.parts.join('.') + (m ? '.' + p.st.target.method : '');
      repls.push({ a: p.span.a, b: p.span.b, txt: tname + ' = ' + name + ' ' });
    }
    p.piece = piece;
    if (process.env.VANT_NOVAL_DBG) console.error('PIECE-BEFORE ' + n + ': ' + piece);
  }
  repls.sort((x, y) => y.a - x.a);
  let out = srcText;
  for (const r of repls) out = out.slice(0, r.a) + r.txt + out.slice(r.b);
  return { newText: out, pieces: picks.map((p) => p.piece) };
}

function escBytes(s) {
  let o = '';
  for (let i = 0; i < s.length; i++) {
    const c = s.charCodeAt(i);
    if (c >= 0x20 && c <= 0x7e && c !== 0x22 && c !== 0x5c) o += String.fromCharCode(c);
    else if (c < 0x100) o += '\\x' + c.toString(16).padStart(2, '0');
    else o += '\\u{' + c.toString(16) + '}';
  }
  return o;
}

function escapeStrLits(text) {
  const toks = tokenize(text);
  let out = '', last = 0;
  for (const t of toks) {
    if (t.type !== 'str' || typeof t.value !== 'string') continue;
    out += text.slice(last, t.a);
    out += '"' + escBytes(t.value) + '"';
    last = t.b;
  }
  out += text.slice(last);
  return out;
}

export function hardenNative(pieces, seed) {
  if (process.env.VANT_NOVAL_DBG) for (let i = 0; i < pieces.length; i++) console.error('PIECE-IN ' + (i + 1) + ': ' + pieces[i]);
  let x = (seed ^ 0x5f3759df) >>> 0;
  const newTok = () => { x = (x * 1103515245 + 12345) >>> 0; return '_v' + x.toString(36); };
  return pieces.map((p) => {
    let t = p;
    try { t = escapeStrLits(t); } catch (e) {}
    try { t = renameLocals(t, newTok, null); } catch (e) {}
    if (process.env.VANT_NOVAL_DBG) console.error('PIECE-OUT ' + (pieces.indexOf(p) + 1) + ': ' + t);
    return t;
  });
}
