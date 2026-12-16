// VantObf - pipeline: macros -> capturas -> parse -> compilar -> serializar -> runtime
import { preprocess, tokensToSource } from './macros.js';
import { parse, ParseError } from './parser.js';
import { LexError, tokenize } from './lexer.js';
import { pickNoVirtualize, applyNoVirtualize, hardenNative } from './noval.js';
import { compile, emitRuntime, shuffledOps, serializeRoot, OP, VantError, checkPayload } from './vm.js';
import { autoMacros, reconstructInts, opaquePredicates, decoyK, unfoldArith } from './macroir.js';


// Encabezado de marca que pide el user, en la primera linea de cada salida.
const HEADER = '--  Protect by [Hyperium] And its website: [https://hyperium.up.railway.app]\n';

// Radicaliza numeros (estilo Luraph): cada entero decimal del codigo de salida puede
// salir en hex (mayusculas o minusculas), binario o decimal con guiones bajos, elegido
// por semilla. Solo toca literales enteros FUERA de cadenas y comentarios; los floats,
// los ya hex/binarios y los de un digito se quedan igual. Rompe la busqueda de patrones
// por literales sin tocar la semantica.
function mangleNumbers(srcTxt, seed) {
  let st = (seed ^ 0x4e2d1b9) >>> 0;
  const rnd = () => { st = (st * 1664525 + 1013904223) >>> 0; return st; };
  const isId = (c) => c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || c >= '0' && c <= '9' || c === '_';
  let out = '';
  let i = 0;
  const n = srcTxt.length;
  while (i < n) {
    const c = srcTxt[i];
    if (c === '-' && srcTxt[i + 1] === '-') {
      let j = srcTxt.indexOf('\n', i); if (j < 0) j = n;
      out += srcTxt.slice(i, j); i = j; continue;
    }
    if (c === '[' && (srcTxt[i + 1] === '[' || srcTxt[i + 1] === '=')) {
      let k = i + 1, level = 0;
      while (srcTxt[k] === '=') { level++; k++; }
      if (srcTxt[k] === '[') {
        const close = ']' + '='.repeat(level) + ']';
        const end = srcTxt.indexOf(close, k + 1);
        if (end < 0) { out += srcTxt.slice(i); break; }
        out += srcTxt.slice(i, end + close.length); i = end + close.length; continue;
      }
    }
    if (c === "'" || c === '"') {
      const q = c; let j = i + 1;
      while (j < n) { if (srcTxt[j] === '\\') j += 2; else if (srcTxt[j] === q) { j++; break; } else j++; }
      out += srcTxt.slice(i, j); i = j; continue;
    }
    if (c >= '0' && c <= '9' && !(i > 0 && isId(srcTxt[i - 1]))) {
      let j = i;
      // 0x/0b ya enmascarado: se consume completo (guiones bajos incluidos) y se deja tal
      // cual. Sin esto una segunda pasada partia "16_777_216" en "16" + "_777_216" y
      // reenmascaraba el "16" como 0b10000, saliendo un numero malformado que ni luau
      // compila (la build de ping-la no corria en Delta por esto).
      let radix = '';
      if (srcTxt[j] === '0' && (srcTxt[j + 1] === 'x' || srcTxt[j + 1] === 'X' || srcTxt[j + 1] === 'b' || srcTxt[j + 1] === 'B')) {
        radix = srcTxt[j + 1];
        j += 2;
      }
      const esDig = radix === 'x' || radix === 'X' ? (ch) => /[0-9a-fA-F_]/.test(ch)
        : radix === 'b' || radix === 'B' ? (ch) => ch === '0' || ch === '1' || ch === '_'
        : (ch) => (ch >= '0' && ch <= '9') || ch === '_';
      while (j < n && esDig(srcTxt[j])) j++;
      while (j > i + (radix ? 2 : 0) && srcTxt[j - 1] === '_') j--;
      const next = srcTxt[j] || ' ';
      const prev = srcTxt[i - 1] || ' ';
      const tok = srcTxt.slice(i, j);
      const isExpMk_ = (ch) => ch === 'e' || ch === 'E' || ch === 'p' || ch === 'P';
      const prevIsExp_ = isExpMk_(prev) || ((prev === '+' || prev === '-') && isExpMk_(srcTxt[i - 2]));
      if (radix || tok.includes('_') || next === '.' || next === 'e' || next === 'E' || prev === '.' || prevIsExp_ || tok.length < 2) {
        out += tok; i = j; continue;
      }
      const v = parseInt(tok, 10);
      const r = rnd() % 4;
      if (r === 0) out += tok;
      else if (r === 1) out += '0x' + v.toString(16).toUpperCase();
      else if (r === 2) out += '0x' + v.toString(16);
      else if (v <= 0xffff) out += '0b' + v.toString(2);
      else out += tok.replace(/\B(?=(\d{3})+(?!\d))/g, '_');
      i = j; continue;
    }
    out += c; i++;
  }
  return out;
}

export class BuildError extends Error {}

// mejor: integrar fnNode directamente en el walker
export function computeCaptures2(ast) {
  const decls = []; // {fnNode, name, captured}
  const scopes = []; // {map, fnNode}
  let curFn = { pseudo: true };

  function push(newFn) {
    if (newFn) curFn = newFn;
    scopes.push({ map: new Map(), fnNode: curFn });
  }
  function pop() { scopes.pop(); curFn = scopes.length ? scopes[scopes.length - 1].fnNode : { pseudo: true }; }
  function declare(name) {
    const d = { fnNode: curFn, name, captured: false };
    decls.push(d);
    scopes[scopes.length - 1].map.set(name, d);
    return d;
  }
  function reference(name) {
    for (let i = scopes.length - 1; i >= 0; i--) {
      const d = scopes[i].map.get(name);
      if (d) {
        if (d.fnNode !== curFn) d.captured = true;
        return;
      }
    }
  }
  function walkExpr(e) {
    if (!e || typeof e !== 'object') return;
    switch (e.t) {
      case 'Name': reference(e.name); return;
      case 'Paren': walkExpr(e.e); return;
      case 'Index': walkExpr(e.obj); walkExpr(e.key); return;
      case 'Call': walkExpr(e.func); for (const a of e.args) walkExpr(a); return;
      case 'Func':
        push(e);
        for (const p of e.params) declare(p);
        walkBlock(e.body);
        pop();
        return;
      case 'Table': for (const en of e.entries) { if (en.k) walkExpr(en.k); walkExpr(en.v); } return;
      case 'Un': walkExpr(e.e); return;
      case 'Bin': walkExpr(e.l); walkExpr(e.r); return;
      default: return;
    }
  }
  function walkBlock(stats) { for (const st of stats) walkStat(st); }
  function walkStat(st) {
    switch (st.t) {
      case 'Local':
        for (const ex of st.exprs) walkExpr(ex);
        for (const nm of st.names) declare(nm);
        return;
      case 'LocalFunc': { declare(st.name); walkExpr(st.fn); return; }
      case 'FuncStat': walkExpr(st.fn); return;
      case 'Assign':
        for (const tg of st.targets) { if (tg.t === 'Name') reference(tg.name); else walkExpr(tg); }
        for (const ex of st.exprs) walkExpr(ex);
        return;
      case 'CompAssign':
        if (st.target.t === 'Name') reference(st.target.name); else walkExpr(st.target);
        walkExpr(st.expr);
        return;
      case 'ExprStat': walkExpr(st.expr); return;
      case 'If':
        for (const cl of st.clauses) { walkExpr(cl.cond); push(null); walkBlock(cl.body); pop(); }
        if (st.orelse) { push(null); walkBlock(st.orelse); pop(); }
        return;
      case 'While':
        walkExpr(st.cond); push(null); walkBlock(st.body); pop();
        return;
      case 'Repeat':
        push(null); walkBlock(st.body); walkExpr(st.cond); pop();
        return;
      case 'NumFor':
        walkExpr(st.from); walkExpr(st.to); if (st.step) walkExpr(st.step);
        push(null); declare(st.name); walkBlock(st.body); pop();
        return;
      case 'GenFor':
        for (const ex of st.exprs) walkExpr(ex);
        push(null);
        for (const nm of st.names) declare(nm);
        walkBlock(st.body);
        pop();
        return;
      case 'Do': push(null); walkBlock(st.body); pop(); return;
      case 'Return': for (const ex of st.exprs) walkExpr(ex); return;
      default: return;
    }
  }
  push(null); // raiz: curFn = pseudo
  walkBlock(ast);
  pop();
  const cap = new Set();
  for (const d of decls) if (d.captured && d.fnNode && d.fnNode.pseudo) cap.add(d.name);
  ast._capNames = cap;
  // anotar cada Func
  function annotateFn(fnNode) {
    const c = new Set();
    for (const d of decls) if (d.captured && d.fnNode === fnNode) c.add(d.name);
    fnNode._capNames = c;
  }
  function rec(e) {
    if (!e || typeof e !== 'object') return;
    if (e.t === 'Func') annotateFn(e); // anotar y SEGUIR: los Func anidados (dentro de otro Func) tambien necesitan _capNames
    for (const k of Object.keys(e)) {
      const v = e[k];
      if (Array.isArray(v)) v.forEach(rec);
      else if (v && typeof v === 'object' && v.t) rec(v);
    }
  }
  const walkAll = (stats) => { for (const st of stats) rec(st); };
  walkAll(ast);
  // FuncStat tiene fn anidado dentro de target? no: fn es campo directo
  return ast;
}

// Macros de rendimiento del Ofuscador 5: lineas "--VANT_MACRO(nivel)" justo encima de la funcion.
// Acepta niveles en espanol o ingles: bajo/low, medio/medium, alto/high, extremo/extreme.
const MACRO_ALIASES = { low: 'bajo', bajo: 'bajo', medium: 'medio', medio: 'medio', high: 'alto', alto: 'alto', extreme: 'extremo', extremo: 'extremo' };

export function scanVantMacros(srcText) {
  const out = [];
  const lines = srcText.split('\n');
  const fnRe = /^(?:\s*)(?:local\s+)?function\s+([\w.:]+)\s*\(|^(?:\s*)(?:local\s+)?([\w.]+)\s*=\s*function\s*\(/;
  for (let i = 0; i < lines.length; i++) {
    const m = lines[i].match(/^\s*--\s*VANT_MACRO\s*\(\s*([A-Za-z]+)\s*\)/);
    if (!m) continue;
    const lvl = MACRO_ALIASES[m[1].toLowerCase()];
    if (!lvl) continue;
    for (let j = i + 1; j < Math.min(i + 4, lines.length); j++) {
      if (!lines[j].trim()) continue;
      const fm = lines[j].match(fnRe);
      if (fm) out.push({ name: fm[1] || fm[2], level: lvl });
      break;
    }
  }
  return out;
}

// Anota cada Func del arbol con el nivel de su macro (solo funciones con nombre, igual que el picker de la web).
// "extremo" se hereda a las funciones anidadas que no tienen macro propia.
export function annotateMacros(ast, wanted) {
  if (!wanted.length) return;
  const map = new Map();
  for (const w of wanted) map.set(w.name, w.level);
  const roots = [];
  for (const st of ast) {
    if (st.t === 'FuncStat') {
      const key = st.target && (st.target.method || (st.target.parts && st.target.parts[st.target.parts.length - 1]));
      if (key && map.has(key)) { st.fn._macroLevel = map.get(key); roots.push(st.fn); }
    } else if (st.t === 'LocalFunc') {
      if (map.has(st.name)) { st.fn._macroLevel = map.get(st.name); roots.push(st.fn); }
    }
  }
  for (const rootFn of roots) {
    if (rootFn._macroLevel !== 'extremo') continue;
    (function inherit(e) {
      if (!e || typeof e !== 'object') return;
      if (e.t === 'Func') { if (!e._macroLevel) e._macroLevel = 'extremo'; }
      for (const k of Object.keys(e)) {
        const v = e[k];
        if (Array.isArray(v)) v.forEach(inherit);
        else if (v && typeof v === 'object' && v.t) inherit(v);
      }
    })(rootFn);
  }
}

// Expande cosas de Luau que el nucleo Lua 5.1 no tiene, antes del lexer:
//  - strings interpoladas `hola {nombre}` -> ("hola " .. tostring(nombre) .. "")
//  - atributos @native / @checked -> linea descartada
// Char Unicode (codepoint) -> bytes UTF-8 como chars de JS.
function utf8EncodeCp(cp) {
  if (cp < 0x80) return String.fromCharCode(cp);
  if (cp < 0x800) return String.fromCharCode(0xC0 | (cp >> 6)) + String.fromCharCode(0x80 | (cp & 63));
  if (cp < 0x10000) return String.fromCharCode(0xE0 | (cp >> 12)) + String.fromCharCode(0x80 | ((cp >> 6) & 63)) + String.fromCharCode(0x80 | (cp & 63));
  return String.fromCharCode(0xF0 | (cp >> 18)) + String.fromCharCode(0x80 | ((cp >> 12) & 63)) + String.fromCharCode(0x80 | ((cp >> 6) & 63)) + String.fromCharCode(0x80 | (cp & 63));
}
// Char >= 0x80 -> \xNN por byte (los 0x80-0xFF ya son bytes; >= 0x100 pasa por UTF-8).
function escapeBytes(s) {
  let res = '';
  for (let i = 0; i < s.length; i++) {
    const c = s.charCodeAt(i);
    if (c < 0x80) { res += s[i]; continue; }
    if (c < 0x100) { res += '\\x' + c.toString(16).padStart(2, '0'); continue; }
    let cp = c, adv = 1;
    if (c >= 0xD800 && c <= 0xDBFF && i + 1 < s.length) {
      const c2 = s.charCodeAt(i + 1);
      if (c2 >= 0xDC00 && c2 <= 0xDFFF) { cp = 0x10000 + ((c - 0xD800) << 10) + (c2 - 0xDC00); adv = 2; }
    }
    const enc2 = utf8EncodeCp(cp);
    for (let k = 0; k < enc2.length; k++) res += '\\x' + enc2.charCodeAt(k).toString(16).padStart(2, '0');
    i += adv - 1;
  }
  return res;
}

export function expandLuau(src) {
  let out = '';
  let i = 0, line = 1;
  const n = src.length;
  const err = (msg) => { throw new LexError(msg, line); };
  while (i < n) {
    const c = src[i];
    if (c === '\n') { line++; out += c; i++; continue; }
    // comentarios
    if (c === '-' && src[i+1] === '-') {
      if (src[i+2] === '[') {
        let j = i+3, lvl = 0;
        while (src[j] === '=') { lvl++; j++; }
        if (src[j] === '[') {
          const close = ']' + '='.repeat(lvl) + ']';
          const end = src.indexOf(close, j+1);
          const stop = end === -1 ? n : end + close.length;
          for (let k = i; k < stop; k++) if (src[k] === '\n') line++;
          out += src.slice(i, stop); i = stop; continue;
        }
      }
      let j = src.indexOf('\n', i); if (j === -1) j = n;
      out += src.slice(i, j); i = j; continue;
    }
    // cadenas normales, sin tocar
    if (c === '"' || c === "'") {
      let j = i + 1;
      while (j < n && src[j] !== c) { if (src[j] === '\\') j++; if (src[j] === '\n') break; j++; }
      const stop = Math.min(j + 1, n);
      for (let k = i; k < stop; k++) if (src[k] === '\n') line++;
      out += src.slice(i, stop); i = stop; continue;
    }
    // cadenas largas [[..]], sin tocar
    if (c === '[') {
      let j = i + 1, lvl = 0;
      while (src[j] === '=') { lvl++; j++; }
      if (src[j] === '[') {
        const close = ']' + '='.repeat(lvl) + ']';
        const end = src.indexOf(close, i);
        const stop = end === -1 ? n : end + close.length;
        for (let k = i; k < stop; k++) if (src[k] === '\n') line++;
        out += src.slice(i, stop); i = stop; continue;
      }
    }
    // atributos @algo: descartar la linea
    if (c === '@' && /[A-Za-z_]/.test(src[i+1] || '')) {
      let j = src.indexOf('\n', i); if (j === -1) j = n;
      out += ' '; i = j; continue;
    }
    // string interpolado
    if (c === '`') {
      i++;
      let lit = '';
      const parts = [];
      while (true) {
        if (i >= n) err('cadena interpolada sin cerrar');
        const d = src[i];
        if (d === '\n') { line++; lit += d; i++; continue; }
        if (d === '`') { i++; break; }
        if (d === '\\') {
          i++;
          const e2 = src[i];
          if (i >= n) err('escape sin caracter en string interpolada');
          if (e2 === '`' || e2 === '{' || e2 === '}') { lit += e2; i++; continue; }
          if (e2 === '\n') { lit += '\n'; i++; line++; continue; }
          const simple = { n:'\n', t:'\t', r:'\r', a:'\x07', b:'\b', f:'\f', v:'\v', '\\':'\\', '"':'"', "'":"'" };
          if (simple[e2] !== undefined) { lit += simple[e2]; i++; continue; }
          if (e2 === 'z') { i++; while (i < n && (src[i] === ' ' || src[i] === '\n' || src[i] === '\t' || src[i] === '\r')) { if (src[i] === '\n') line++; i++; } continue; }
          if (e2 === 'x' || e2 === 'X') {
            const m3 = src.slice(i+1).match(/^[0-9a-fA-F]{1,2}/);
            if (!m3) err('escape \\x mal formado en string interpolada');
            lit += String.fromCharCode(parseInt(m3[0], 16)); i += 1 + m3[0].length; continue;
          }
          if (e2 === 'u' || e2 === 'U') {
            const m3 = src.slice(i+1).match(/^\{([0-9a-fA-F]+)\}/);
            if (!m3) err('escape \\u mal formado en string interpolada');
            const cp = parseInt(m3[1], 16);
            if (cp < 0x80) lit += String.fromCharCode(cp);
            else if (cp < 0x800) lit += String.fromCharCode(0xC0 | (cp >> 6)) + String.fromCharCode(0x80 | (cp & 63));
            else if (cp < 0x10000) lit += String.fromCharCode(0xE0 | (cp >> 12), 0x80 | ((cp >> 6) & 63), 0x80 | (cp & 63));
            else lit += String.fromCharCode(0xF0 | (cp >> 18), 0x80 | ((cp >> 12) & 63), 0x80 | ((cp >> 6) & 63), 0x80 | (cp & 63));
            i += 1 + m3[0].length; continue;
          }
          if (e2 >= '0' && e2 <= '9') {
            const m3 = src.slice(i).match(/^\d{1,3}/);
            lit += String.fromCharCode(parseInt(m3[0], 10)); i += m3[0].length; continue;
          }
          err('escape desconocido \\' + e2 + ' en string interpolada');
        }
        if (d === '{') {
          i++;
          let ex = '', depth = 1, q = false;
          while (i < n && depth > 0) {
            const e3 = src[i];
            if (q) {
              if (e3 === '\\') { ex += src.slice(i, i + 2); i += 2; continue; }
              if (e3 === q) q = false;
              ex += e3; i++; continue;
            }
            if (e3 === '\n') { line++; ex += e3; i++; continue; }
            if (e3 === '"' || e3 === "'") { q = e3; ex += e3; i++; continue; }
            if (e3 === '{') { depth++; ex += e3; i++; continue; }
            if (e3 === '}') { depth--; if (depth === 0) { i++; break; } ex += e3; i++; continue; }
            ex += e3; i++;
          }
          if (depth > 0) err('llave sin cerrar en string interpolada');
          const ex2 = ex.trim();
          if (!ex2) err('expresion vacia en string interpolada');
          parts.push({ lit, ex: ex2 }); lit = '';
          continue;
        }
        { const cb = d.charCodeAt(0);
          if (cb < 0x80) lit += d;
          else {
            let cpb = cb, advb = 1;
            if (cb >= 0xD800 && cb <= 0xDBFF && i + 1 < n) {
              const c2b = src.charCodeAt(i + 1);
              if (c2b >= 0xDC00 && c2b <= 0xDFFF) { cpb = 0x10000 + ((cb - 0xD800) << 10) + (c2b - 0xDC00); advb = 2; }
            }
            lit += utf8EncodeCp(cpb);
            i += advb - 1;
          }
          i++;
        }
      }
      const enc = (t) => '"' + escapeBytes(t.replace(/\\/g, '\\\\').replace(/"/g, '\\"').replace(/\n/g, '\\n').replace(/\r/g, '\\r').replace(/\t/g, '\\t')) + '"';
      let expr;
      if (parts.length === 0) expr = enc(lit);
      else {
        const segs = [];
        for (const p of parts) { if (p.lit) segs.push(enc(p.lit)); segs.push('tostring(' + p.ex + ')'); }
        if (lit) segs.push(enc(lit));
        expr = '(' + segs.join(' .. ') + ')';
      }
      out += expr;
      continue;
    }
    out += c; i++;
  }
  return out;
}

// Burn anti-dump + trampa de bucle (Motor 1, modo high): el stream del programa arranca
// con dos bucles compilados como instrucciones VM (pagan el mismo dispatch que todo lo
// demas, asi un dump por hooks tiene que tragarlos completos):
// - Burn: millones de operaciones dummy incondicionales antes de nada real.
// - Trampa: un segundo bucle que solo corta si aparecen globals de entorno real
//   (elegidos por semilla); en un sandbox/stub nunca aparecen y gira su cupo completo.
// Los cupos salen de la semilla (cada build distinto). VANTOBF_BURN fija ambos cupos
// para pruebas rapidas (el build resultante es identico salvo el numero de vueltas).
const BURN_GLOBS = ['game', 'getgenv', 'workspace', 'task', 'wait', 'identifyexecutor', 'hookmetamethod', 'gethui'];
function burnValue(a) {
  // Replica EXACTA del bucle puro del burn en el runtime (emitRuntime): el resultado
  // alimenta la semilla de claves del build, asi borrar o recortar el burn rompe todo.
  let na = a, x = 0;
  while (na > 0) { na--; x = (x + na) % 2147483629; x = (x * 3) % 100003; }
  return x;
}
function burnScale(size) {
  // Escala del burn por tamano del script: un script de 1.5KB no necesita el mismo
  // calentamiento que uno de 200KB. 1.5KB ~ 6%, 40KB ~ 21%, 100KB ~ 45%, >=238KB ~ 100%.
  const sc = 0.05 + size / 250000;
  return Math.max(0.055, Math.min(1, sc));
}
function burnCounts(seed, size) {
  const env = process.env.VANTOBF_BURN;
  if (env) {
    const n = parseInt(env, 10);
    if (n > 0) return { a: n, b: n };
  }
  let s = (seed * 2654435761) >>> 0;
  s = (s * 1664525 + 1013904223) >>> 0;
  const aBase = 24000000 + (s % 9000001); // cupo base 24M-33M (scripts grandes)
  // Escalado por tamano, piso de 1.5M: el valor del burn alimenta las claves, asi que
  // el cupo reducido sigue siendo una dependencia computacional real del descifrado.
  const a = Math.max(1500000, Math.floor(aBase * (size == null ? 1 : burnScale(size))));
  s = (s * 1103515245 + 12345) >>> 0;
  const b = 6000000 + (s % 4000001); // 6M-10M: solo pagan los entornos stub/sandbox
  return { a, b };
}
function burnPreamble(seed, size) {
  const c = burnCounts(seed, size);
  let s = (seed ^ 0x5a5a1234) >>> 0;
  const rnd = () => { s = (s * 1664525 + 1013904223) >>> 0; return s; };
  const g1 = BURN_GLOBS[rnd() % BURN_GLOBS.length];
  let g2 = BURN_GLOBS[rnd() % BURN_GLOBS.length];
  if (g2 === g1) g2 = BURN_GLOBS[(rnd() % (BURN_GLOBS.length - 1) + 1) % BURN_GLOBS.length];
  const n = 'b' + (rnd() % 0xfffff).toString(16);
  // v6: aqui queda solo el bucle trampa (globals de executor real). El burn puro vive
  // en el runtime del motor y su resultado alimenta las claves (opts.burnA/burnValue).
  return 'local ' + n + 'b=' + c.b + ' local ' + n + 'x=0 while ' + n + 'b>0 do '
    + n + 'b=' + n + 'b-1 '
    + n + 'x=(' + n + 'x-' + n + 'b)%2147483629 '
    + 'if ' + g1 + '~=nil or ' + g2 + '~=nil then break end end ';
}

export function buildVantObf(source, seed, opts = {}) {
  if (typeof source !== 'string' || !source.trim()) throw new BuildError('El script esta vacio');
  const isAegis = opts.style === 'aegis';
  // Cada ofuscador lleva su motor fijo: Aegis = despacho enmascarado (2), Luraph = una linea (1).
  // VantVM lo fija el servidor aparte (split: true + motor 3, arbol binario).
  if (isAegis) opts = { ...opts, split: false, engine: (opts.engine >= 1 && opts.engine <= 4) ? opts.engine : (Number(process.env.VANT_ENGINE) || 2) };
  const mode = opts.mode === 'low' || opts.mode === 'high' ? opts.mode : 'medium';
  const macros = scanVantMacros(source);
  try {
    source = expandLuau(source);
    const srcLen = source.length;
    let prefix = mode !== 'low' && opts.burn !== false ? burnPreamble(seed, srcLen) : '';
    if (opts.antiEnv !== false) prefix += checkPayload(seed, mode);
    if (prefix) source = prefix + source;
    // v6: el valor del burn puro (el runtime lo calcula antes de descifrar nada) se
    // mezcla en la semilla de claves: sin completar el burn no hay keystream posible.
    let keySeed = ((seed % 2147483647) + 0) % 2147483647;
    let burnA = 0;
    if (mode !== 'low' && opts.burn !== false) {
      // medium paga la mitad del calentamiento; high el completo
      // v6.1 (split): el motor del loader se compila aparte (return 1), asi que la semilla
      // de claves NO puede depender del tamano del fuente: ambos lados derivan el mismo cupo
      // fijo por semilla (8KB de escala) y el burn sigue siendo dependencia del descifrado.
      const burnSize = opts.split ? 8000 : srcLen;
      burnA = burnCounts(seed, burnSize).a;
      keySeed = ((seed % 2147483647) + burnValue(burnA)) % 2147483647;
    }
    if (keySeed <= 0) keySeed += 2147483646;
    let pre;
    try {
      pre = preprocess(source, { fileName: opts.fileName || 'script.lua' });
    } catch (err) {
      if (err instanceof ParseError || err instanceof LexError) throw new BuildError(err.message);
      throw err;
    }
    let srcText = tokensToSource(pre);
    let nativePieces = [];
    let ast;
    try {
      ast = parse(srcText);
    } catch (err) {
      if (err instanceof ParseError || err instanceof LexError) throw new BuildError(err.message);
      throw err;
    }
    // AEG_NO_VIRTUALIZE automatico (solo Aegis): bloques calientes sin upvalues salen
    // de la VM y viajan nativos; ante cualquier fallo se sigue sin exemptions.
    if (isAegis && process.env.VANTOBF_NOVAL !== '0') {
      try {
        const toks = tokenize(srcText);
        const picks = pickNoVirtualize(ast, srcText, toks, { seed: keySeed, mode });
        if (picks.length) {
          const applied = applyNoVirtualize(srcText, toks, picks);
          nativePieces = hardenNative(applied.pieces, keySeed);
          srcText = applied.newText;
          ast = parse(srcText);
        }
      } catch (err) { nativePieces = []; }
    }
    // peso del script: densidad de callbacks y loops => nivel de basura
    // pesado (lento en ejecutar) = nivel 1 (menos basura); liviano = nivel 3 (mas)
    const cbHits = (srcText.match(/\bfunction\b|\bpcall\b|\bxpcall\b|\bspawn\b|\bdelay\b|\bwhile\b|\bfor\b|\brepeat\b|\bConnect\b/g) || []).length;
    const cbDensity = cbHits / Math.max(1, srcText.length / 1024);
    const junkLevel = cbDensity > 30 || srcText.length > 80000 ? 1 : cbDensity > 15 ? 2 : 3;
    annotateMacros(ast, macros);
    computeCaptures2(ast);
    const compiled = compile(ast, ast._capNames);
    const root = compiled.root;
    let shieldCount = 0;
    // desdoblamiento semantico de constantes: corre ANTES del AutoMacros para cubrir tambien
    // las cadenas que despues se funden en superinstrucciones; el plegado no lo deshace
    // porque opera sobre registros, y si el auto-macro funde un par partido las mitades
    // siguen viajando separadas
    const shieldOn = mode !== 'low';
    if (shieldOn && process.env.VANT_SHIELD_UNF !== '0') shieldCount += unfoldArith(compiled.protos, { seed: keySeed, mode });
    // AutoMacros de Aegis: peephole sobre el IR (estilo Luraph) antes de serializar
    const macroCount = isAegis ? autoMacros(compiled.protos, { seed: keySeed, mode, noFuse: process.env.VANT_NO_FUSE === '1', junkLevel }) : 0;
    if (shieldOn) {
      if (process.env.VANT_SHIELD_REC !== '0') shieldCount += reconstructInts(compiled.protos, { seed: keySeed, mode });
      if (process.env.VANT_SHIELD_OPA !== '0') shieldCount += opaquePredicates(compiled.protos, { seed: keySeed, mode });
      if (process.env.VANT_SHIELD_DEC !== '0') shieldCount += decoyK(compiled.protos, { seed: keySeed, mode });
    }
    const ops = shuffledOps(keySeed, mode !== 'low');
    // v7 opMask: los operandos viajan enmascarados con la clave de fase. Solo en builds de
    // payload completo; el trozo vm7 (split) mantiene el formato v6 para que el motor
    // empotrado en loaders viejos siga leyendo el stream.
    const serOpts = { seed: keySeed, constFlag: mode === 'low' ? 0 : 3, lazyStrings: mode !== 'low', junkP: mode === 'high' ? 0.06 : mode === 'medium' ? 0.05 : 0.012, opMask: !opts.split && process.env.VANTOBF_OPMASK !== '0' };
    const data = serializeRoot(root, ops, serOpts);
    const code = emitRuntime(data, seed, ops, {
      keySeed,
      burnA,
      layers: mode === 'low' ? 1 : 2,
      mangle: opts.mangle !== false,
      junk: mode !== 'low',
      guard: typeof opts.guard === 'string' && /^[0-9a-f]{32}$/.test(opts.guard) ? opts.guard : '',
      antiEnv: opts.antiEnv !== false,
      junkLevel,
      lazyCode: (isAegis && mode === 'high') && process.env.VANTOBF_LAZYCODE !== '0',
      split: !!opts.split,
      precheck: opts.precheck,
      // :b2 = contrato de burn fijo por semilla (v6.2). Copias con tag sin sufijo caen al rebuild.
      tag: opts.split ? `vm7:${seed}:${mode}:b5` : '',
      loaderPrelude: typeof opts.loaderPrelude === 'string' ? opts.loaderPrelude : '',
      engine: opts.engine === 1 || opts.engine === 2 || opts.engine === 3 || opts.engine === 4 ? opts.engine : undefined,
      lazyStrings: mode !== 'low',
      opFreq: serOpts._freq,
      fieldPerm: serOpts.fieldPerm,
      style: isAegis ? 'aegis' : undefined,
    });
    const HEADER = '--  Protect by [Hyperium] And its website: [https://hyperium.up.railway.app]\n';
    // el shell de Aegis ya sale con su propia cabecera: se limpia para que la build
    // final lleve exactamente una, la que agrega el pipeline
    const stripHeader = (s) => (typeof s === 'string' && s.startsWith(HEADER)) ? s.slice(HEADER.length) : s;
    // Una linea + mangling total de literales: header en linea 1, todo el resto
    // en linea 2, y sin un solo string en claro (todo sale por string.char)
    const oneLineEncode = (body) => {
      // Cifrado de literales: cada string corto sale cifrado con una de 4 variantes
      // LCG (estilo Fulcrum O/Q/U/V) cuya clave NUNCA va inline en el archivo: vive
      // en una tabla generada en runtime por el PRNG derivado de la semilla.
      const MODN = 16777216;
      const modP = (x, m) => ((x % m) + m) % m;
      const pickName = (base) => {
        let nm = base + Math.floor(seed % 46657).toString(36) + Math.floor((Math.floor(seed / 46657)) % 46657).toString(36);
        while (body.indexOf(nm) !== -1) nm += 'x';
        return nm;
      };
      const nameKT = pickName('_kc');
      const nameD = pickName('_vd');
      const nameFT = pickName('_kf');
      const nameFM = pickName('_km');
      let A = 1000003 + (seed % 83000) * 97;
      if (A % 2 === 0) A += 1;
      const B = 101 + (seed % 9000000);
      let SECRET = Math.floor(Math.floor(seed / 7) % MODN);
      if (SECRET === 0) SECRET = 1;
      // Anti-tamper estilo Luarmor (v3): la semilla de la tabla de claves sale de
      // math.floor sobre OCHO floats NO enteros construidos EN el runtime. La
      // semilla se deriva por DOS caminos independientes (suma ponderada y mezcla
      // iterativa); si no coinciden, el runtime envenena la semilla en silencio:
      // NO hay punto de fallo visible, el descifrado simplemente da basura y
      // corta el chequeo de cabecera. Los canarios estaticos tambien envenenan
      // en vez de error(). Ademas el LCG depende de math.floor sobre cocientes
      // NO enteros en TRES cadencias (i%7==3 -> /7.3, i%5==1 -> /6.1,
      // i%11==7 -> /9.7): un floor parcheado corrompe la semilla Y la tabla paso
      // a paso. La tabla FT evita que el compilador pliegue las constantes: los
      // math.floor corren de verdad en el runtime, no en el compilador. Todos
      // los productos caben en doubles exactos (<2^53): el modelo JS y el
      // runtime de Luau producen los mismos bits (division IEEE identica).
      const secHiF = SECRET - (SECRET % 4096), secLoF = SECRET % 4096;
      const ftK = [];
      let fts = seed >>> 0;
      for (let j = 0; j < 8; j++) {
        fts = (Math.imul(fts, 1103515245) + 12345) >>> 0;
        const fp = 3 + (fts % 89999) * 2 + 1;
        fts = (Math.imul(fts, 1103515245) + 12345) >>> 0;
        const fq = 5 + (fts % 79999) * 2;
        fts = (Math.imul(fts, 1103515245) + 12345) >>> 0;
        const fd = 100003 + (fts % 899) * 11;
        fts = (Math.imul(fts, 1103515245) + 12345) >>> 0;
        let fc = 17 + (fts % 49999);
        while ((secHiF * fp + secLoF * fq + fc) % fd === 0) fc += 1;
        ftK.push({ p: fp, q: fq, c: fc, d: fd });
      }
      const ftM = ftK.map((k) => Math.floor((secHiF * k.p + secLoF * k.q + k.c) / k.d));
      const x0a = modP(ftM[0] + ftM[1] * 251 + ftM[2] * 63001 + ftM[3] * 9973
        + ftM[4] * 100003 + ftM[5] * 1000003 + ftM[6] * 7 + ftM[7] * 11, MODN);
      const x0b = modP(
        modP(ftM[0] + ftM[1] * 251, MODN)
        + modP(ftM[2] * 63001 + ftM[3] * 9973, MODN)
        + modP(ftM[4] * 100003 + ftM[5] * 1000003, MODN)
        + ftM[6] * 7 + ftM[7] * 11, MODN);
      if (x0a !== x0b) throw new Error('vantobf: ft cross-check mismatch seed=' + seed);
      const x0poison = modP(x0a * 7919 + 13, MODN);
      const kt = [];
      let px = x0a;
      for (let t = 1; t <= 60; t++) {
        px = modP(px * A + B, MODN);
        if (t % 7 === 3) px = modP(px + Math.floor(px / 7.3), MODN);
        if (t % 5 === 1) px = modP(px + Math.floor(px / 6.1), MODN);
        if (t % 11 === 7) px = modP(px + Math.floor(px / 9.7), MODN);
        let v = (px % 251) + 1;
        if (t % 5 === 3 && v % 2 === 0) v += 1;
        kt.push(v);
      }
      const cinvCache = {};
      const cinv = (cc) => {
        if (!cinvCache[cc]) { let t = 1; while ((t * cc) % 256 !== 1) t += 1; cinvCache[cc] = t; }
        return cinvCache[cc];
      };
      body = body.split('\n').filter((l) => !/^\s*--/.test(l)).join('\n');
      let out = '', canary = '', i = 0, litIdx = 0;
      const n = body.length;
      // nivel de un bracket largo [[ ]=] en la posicion k (0 si no lo hay)
      const longEq = (k) => {
        if (body[k] !== '[') return -1;
        let m = k + 1;
        while (m < n && body[m] === '=') m += 1;
        return body[m] === '[' ? m - k - 1 : -1;
      };
      while (i < n) {
        const c = body[i];
        if (c === '-' && body[i + 1] === '-') {
          const eq = longEq(i + 2);
          if (eq >= 0) {
            const close = ']' + '='.repeat(eq) + ']';
            const end = body.indexOf(close, i + 2 + eq + 1);
            if (end < 0) throw new BuildError('Comentario de bloque sin cerrar al aplastar a una linea');
            i = end + close.length;
            canary += ' ';
            continue;
          }
          while (i < n && body[i] !== '\n') i += 1;
          canary += ' ';
          continue;
        }
        const leq = longEq(i);
        if (leq >= 0) {
          const close = ']' + '='.repeat(leq) + ']';
          const end = body.indexOf(close, i + leq + 2);
          const stop = end < 0 ? n : end + close.length;
          out += body.slice(i, stop); canary += ' '.repeat(stop - i);
          i = stop;
          continue;
        }
        if (c === "'" || c === '"') {
          let j = i + 1, raw = '', closed = false;
          while (j < n) {
            const ch = body[j];
            if (ch === '\\') {
              const nx = body[j + 1];
              if (/[0-9]/.test(nx)) { let k = j + 1, d = ''; while (k < n && /[0-9]/.test(body[k]) && d.length < 3) { d += body[k]; k++; } raw += String.fromCharCode(parseInt(d, 10)); j = k; }
              else if (nx === 'x') { raw += String.fromCharCode(parseInt(body.substr(j + 2, 2), 16)); j += 4; }
              else { raw += ({ n: '\n', t: '\t', r: '\r' })[nx] ?? nx; j += 2; }
            } else if (ch === c) { j++; closed = true; break; }
            else { raw += ch; j++; }
          }
          if (!closed) throw new BuildError('Literal sin cerrar al aplastar a una linea');
          if (raw.length > 160) { out += body.slice(i, j); }
          else if (raw.length === 0) { out += "''"; }
          else {
            const ki = 1 + ((seed + litIdx * 7919) % 12);
            const vr = 1 + ((seed * 3 + litIdx * 97 + 5) % 4);
            const sd = modP((seed % MODN) * 97 + litIdx * 40503 + 12345, MODN) || 1;
            const o = (ki - 1) * 5;
            const ka = kt[o], kb = kt[o + 1], kc = kt[o + 2], kd = kt[o + 3], ke = kt[o + 4];
            const ci = cinv(kc);
            const enc = [];
            let s = sd;
            for (let k = 0; k < raw.length; k++) {
              const p = raw.charCodeAt(k) & 0xff;
              const fm = modP(s + Math.floor(s / 256) * kd + Math.floor(s / 65536) * ke, 256);
              let v;
              if (vr === 1) v = modP(p * ci + fm, 256);
              else if (vr === 2) v = modP((p + fm) * ci, 256);
              else if (vr === 3) v = modP(p * ci - fm, 256);
              else v = modP((p - fm) * ci, 256);
              enc.push(v);
              if (vr === 1) s = modP(s * ka + kb, MODN);
              else if (vr === 2) s = modP((s + kb) * ka, MODN);
              else if (vr === 3) s = modP(s * ka - kb, MODN);
              else s = modP((s - kb) * ka, MODN);
            }
            const sdHi = sd - (sd % 4096), sdLo = sd % 4096;
            // si el caracter anterior es identificador (return"x", f"x"), la llamada
            // cifrada se pegaria al nombre anterior (return_vdnixg) y el lexer la leeria
            // como un identificador inexistente; un espacio lo evita
            if (/[A-Za-z0-9_]/.test(out.slice(-1))) out += ' ';
            out += nameD + '(' + ki + ',' + vr + ',(' + sdHi + '+' + sdLo + '),string.char(' + enc.join(',') + '))';
            litIdx += 1;
          }
          i = j;
          continue;
        }
        out += c; canary += c; i++;
      }
      if (canary.includes('--')) throw new BuildError('Quedo un comentario al aplastar a una linea');
      const MODX = '(4194304*4)';
      const secHi = SECRET - (SECRET % 4096), secLo = SECRET % 4096;
      const ftH = ftK.map((k) => k.c - (k.c % 4096)), ftL = ftK.map((k) => k.c % 4096);
      const ftC = ftK.map((k) => '(' + (k.c - (k.c % 4096)) + '+' + (k.c % 4096) + ')').join(',');
      const ftF = ftK.map((k, j) =>
        ' local f' + (j + 1) + '=(' + secHi + '*' + k.p + '+' + secLo + '*' + k.q + '+' + nameFT + '[' + (j + 1) + '])/' + k.d).join('');
      const ftFTM = ftK.map((k, j) => 'math.floor(f' + (j + 1) + ')').join(',');
      // Sonda de conformidad de math.floor con operandos opacos: cada literal se sustituye por
      // una fraccion entera elegida por build (determinista con la semilla) cuyo cociente
      // redondea al mismo double que el literal original, asi la deteccion de hooks es
      // identica pero el patron "math.floor(7.9)~=7" deja de ser reconocible en la salida.
      let _sndaSr = (Number(seed) >>> 0) ^ 0x5f3759df;
      const _sndaNr = (m) => { _sndaSr = (Math.imul(_sndaSr, 1664525) + 1013904223) >>> 0; return _sndaSr % m; };
      const _sndaSum = (n) => { const a = _sndaNr(n); return '(' + a + '+' + (n - a) + ')'; };
      const _sndaT1 = 3 + _sndaNr(120), _sndaT2 = 2 + _sndaNr(60), _sndaT3 = 3 + _sndaNr(120), _sndaT4 = 3 + _sndaNr(120);
      const _sndaD5 = 97 + _sndaNr(300);
      const _sndaPo1 = 4001 + 2 * _sndaNr(3000), _sndaPq1 = 3 + _sndaNr(60);
      const _sndaPo2 = 4001 + 2 * _sndaNr(3000), _sndaPq2 = 3 + _sndaNr(60);
      const ftPre =
        'local ' + nameFT + '={' + ftC + '}' +
        ftF +
        ' local ' + nameFM + '={' + ftFTM + '}' +
        ' local xa=(' + nameFM + '[1]+' + nameFM + '[2]*251+' + nameFM + '[3]*63001+' + nameFM + '[4]*9973+' + nameFM + '[5]*100003+' + nameFM + '[6]*1000003+' + nameFM + '[7]*7+' + nameFM + '[8]*11)%' + MODX +
        ' local xb=((' + nameFM + '[1]+' + nameFM + '[2]*251)%' + MODX + '+(' + nameFM + '[3]*63001+' + nameFM + '[4]*9973)%' + MODX + '+(' + nameFM + '[5]*100003+' + nameFM + '[6]*1000003)%' + MODX + '+' + nameFM + '[7]*7+' + nameFM + '[8]*11)%' + MODX +
        ' local x=xa if xa~=xb then x=(xa*' + _sndaPo1 + '+' + _sndaPq1 + ')%' + MODX + ' end' +
        ' if math.floor(' + _sndaSum(79 * _sndaT1) + '/' + (10 * _sndaT1) + ')~=7'
        + ' or math.floor(-' + (5 * _sndaT2) + '/' + (2 * _sndaT2) + ')~=-3'
        + ' or math.floor(' + _sndaT3 + '/' + (2 * _sndaT3) + ')~=0'
        + ' or math.floor(-' + _sndaT4 + '/' + (2 * _sndaT4) + ')~=-1'
        + ' or math.floor(' + (3 * _sndaD5 + 1 + _sndaNr(_sndaD5 - 2)) + '/' + _sndaD5 + ')~=3'
        + ' then x=(x*' + _sndaPo2 + '+' + _sndaPq2 + ')%' + MODX + ' end';
      const pre = 'local ' + nameKT + '={} do ' + ftPre + ' local i=1 while i<=60 do x=(x*' + A + '+' + B + ')%' + MODX + ' if i%7==3 then x=(x+math.floor(x/7.3))%' + MODX + ' end if i%5==1 then x=(x+math.floor(x/6.1))%' + MODX + ' end if i%11==7 then x=(x+math.floor(x/9.7))%' + MODX + ' end local v=x%251+1 if i%5==3 and v%2==0 then v=v+1 end ' + nameKT + '[i]=v i=i+1 end end local function ' + nameD + '(ki,vr,sd,s) local o=(ki-1)*5 local a,b,c,d,e=' + nameKT + '[o+1],' + nameKT + '[o+2],' + nameKT + '[o+3],' + nameKT + '[o+4],' + nameKT + '[o+5] local ci=1 while ci<=256 and ci*c%256~=1 do ci=ci+1 end local r={} local n=#s for i=1,n do local v=string.byte(s,i) local fm=(sd+math.floor(sd/256)*d+math.floor(sd/65536)*e)%256 local p if vr==1 then p=((v-fm)*c)%256 elseif vr==2 then p=(v*c-fm)%256 elseif vr==3 then p=((v+fm)*c)%256 else p=(v*c+fm)%256 end r[i]=string.char(p) if vr==1 then sd=(sd*a+b)%' + MODX + ' elseif vr==2 then sd=(sd+b)*a%' + MODX + ' elseif vr==3 then sd=(sd*a-b)%' + MODX + ' else sd=(sd-b)*a%' + MODX + ' end end return table.concat(r) end ';
      return pre + out.replace(/\s*\n\s*/g, ' ').trim();
    };

    if (opts.split) {
      if (!code || !code.engine || !code.data) throw new BuildError('La build VM (motor/datos) salio vacia');
      const engine = mangleNumbers(HEADER + stripCommentLines(stripHeader(code.engine)), seed);
      const dataOut = mangleNumbers(HEADER + stripCommentLines(stripHeader(code.data), true), seed);
      return { engine, data: dataOut, stats: { protos: countProtos(root), instrs: countInstrs(root), bytes: data.length, mode, macros: macroCount, shield: shieldCount } };
    }
    let finalCode = mangleNumbers(HEADER + (nativePieces.length ? nativePieces.join('\n') + '\n' : '') + stripHeader(code), seed);
    if (isAegis) {
      const blobG = globalThis.__AEGIS_BLOB_G;
      globalThis.__AEGIS_BLOB_G = null;
      if (!blobG) throw new BuildError('Aegis: el blob no se genero');
      finalCode = finalCode.replace("'__AEGIS_BLOB_CH__'", () => blobG);
    }
    finalCode = HEADER + oneLineEncode(finalCode.slice(HEADER.length)) + '\n';
    return { code: finalCode, stats: { protos: countProtos(root), instrs: countInstrs(root), bytes: data.length, mode, macros: macroCount, shield: shieldCount, noval: nativePieces.length } };

  } catch (err) {
    if (err instanceof BuildError) throw err;
    if (err instanceof LexError || err instanceof ParseError || err instanceof VantError) {
      throw new BuildError('El ofuscador no soporta esta parte del codigo (' + err.message + ')');
    }
    throw err;
  }
}


// Entrega limpia: el motor y los datos entregados no llevan lineas de comentario
// indicativo. En los datos se conserva la marca vm7 (el loader la parsea).
function stripCommentLines(text, keepTag) {
  return String(text).split('\n').filter(l => !/^\s*--/.test(l) || (keepTag && /vm7:/.test(l))).join('\n');
}
function countProtos(fn) { return 1 + fn.protos.reduce((n, c) => n + countProtos(c), 0); }
function countInstrs(fn) { return fn.code.length + fn.protos.reduce((n, c) => n + countInstrs(c), 0); }
