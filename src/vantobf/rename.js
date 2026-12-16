// Renombrado sistematico de locales del runtime: cada build nombra sus variables
// internas con tokens propios de la semilla. Se hace por TOKENS (no por regex sobre
// el texto) para no tocar nunca cadenas, comentarios ni nombres de campos/llaves.
// Reglas: solo se renombra un identificador DECLARADO como local (local a, b /
// local function f(x) / for k, v in ... / parametros). Nunca se toca un nombre que
// va detras de '.' o ':' (campo/metodo) ni la clave de un constructor { k = v }.

const KEYWORDS = new Set(['and','break','do','else','elseif','end','false','for','function',
  'if','in','local','nil','not','or','repeat','return','then','true','until','while','continue','goto']);

function isNameStart(c) { return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c === '_'; }
function isNameChar(c) { return isNameStart(c) || (c >= '0' && c <= '9'); }
function isDigit(c) { return c >= '0' && c <= '9'; }

// Lexer minimo de Lua 5.1: devuelve tokens con su tramo exacto del texto original.
function lex(src) {
  const toks = [];
  const n = src.length;
  let i = 0;
  while (i < n) {
    const c = src[i];
    if (c === ' ' || c === '\t' || c === '\r' || c === '\n') { i++; continue; }
    if (c === '-' && src[i + 1] === '-') {
      // comentario de linea, o bloque --[[ ]] / --[=[ ]=]
      if (src[i + 2] === '[') {
        let lvl = 0;
        while (src[i + 3 + lvl] === '=') lvl++;
        if (src[i + 3 + lvl] === '[') {
          const close = ']' + '='.repeat(lvl) + ']';
          const end = src.indexOf(close, i + 4 + lvl);
          const j = end === -1 ? n : end + close.length;
          toks.push({ k: 'com', a: i, b: j }); i = j; continue;
        }
      }
      let j = i + 2;
      while (j < n && src[j] !== '\n') j++;
      toks.push({ k: 'com', a: i, b: j }); i = j; continue;
    }
    if (c === '"' || c === "'") {
      let j = i + 1;
      while (j < n) {
        if (src[j] === '\\') j += 2;
        else if (src[j] === c) { j++; break; }
        else j++;
      }
      toks.push({ k: 'str', a: i, b: Math.min(j, n) }); i = Math.min(j, n); continue;
    }
    if (c === '[' && (src[i + 1] === '[' || src[i + 1] === '=')) {
      let lvl = 0;
      while (src[i + 1 + lvl] === '=') lvl++;
      if (src[i + 1 + lvl] === '[') {
        const close = ']' + '='.repeat(lvl) + ']';
        const end = src.indexOf(close, i + 2 + lvl);
        const j = end === -1 ? n : end + close.length;
        toks.push({ k: 'str', a: i, b: j }); i = j; continue;
      }
      toks.push({ k: 'op', v: '[', a: i, b: i + 1 }); i++; continue;
    }
    if (isNameStart(c)) {
      let j = i + 1;
      while (j < n && isNameChar(src[j])) j++;
      const v = src.slice(i, j);
      toks.push({ k: KEYWORDS.has(v) ? 'kw' : 'name', v, a: i, b: j }); i = j; continue;
    }
    if (isDigit(c) || (c === '.' && isDigit(src[i + 1] || ''))) {
      let j = i;
      if (c === '0' && (src[i + 1] === 'x' || src[i + 1] === 'X')) {
        j = i + 2;
        while (j < n && /[0-9a-fA-F]/.test(src[j])) j++;
      } else {
        while (j < n && isDigit(src[j])) j++;
        if (src[j] === '.') { j++; while (j < n && isDigit(src[j])) j++; }
        if (src[j] === 'e' || src[j] === 'E') {
          let k = j + 1;
          if (src[k] === '+' || src[k] === '-') k++;
          if (isDigit(src[k] || '')) { j = k; while (j < n && isDigit(src[j])) j++; }
        }
      }
      toks.push({ k: 'num', a: i, b: j }); i = j; continue;
    }
    const three = src.slice(i, i + 3);
    if (three === '...') { toks.push({ k: 'op', v: '...', a: i, b: i + 3 }); i += 3; continue; }
    const two = src.slice(i, i + 2);
    if (two === '==' || two === '~=' || two === '<=' || two === '>=' || two === '..' || two === '//') {
      toks.push({ k: 'op', v: two, a: i, b: i + 2 }); i += 2; continue;
    }
    toks.push({ k: 'op', v: c, a: i, b: i + 1 }); i++;
  }
  return toks;
}

// Inventario de nombres declarados como locales
function collectLocals(toks) {
  const names = new Set();
  const params = (j) => { // toks[j] === '('
    let depth = 1; j++;
    while (j < toks.length && depth > 0) {
      const t = toks[j];
      if (t.k === 'op' && t.v === '(') depth++;
      else if (t.k === 'op' && t.v === ')') { depth--; if (depth === 0) return j + 1; }
      else if (depth === 1 && t.k === 'name') names.add(t.v);
      j++;
    }
    return j;
  };
  for (let i = 0; i < toks.length; i++) {
    const t = toks[i];
    if (t.k !== 'kw') continue;
    if (t.v === 'local') {
      let j = i + 1;
      if (toks[j] && toks[j].k === 'kw' && toks[j].v === 'function') {
        j++;
        if (toks[j] && toks[j].k === 'name') { names.add(toks[j].v); j++; }
        if (toks[j] && toks[j].k === 'op' && toks[j].v === '(') j = params(j);
        i = j - 1; continue;
      }
      while (toks[j] && toks[j].k === 'name') {
        names.add(toks[j].v); j++;
        if (toks[j] && toks[j].k === 'op' && toks[j].v === ',') { j++; continue; }
        break;
      }
      i = j - 1; continue;
    }
    if (t.v === 'function') {
      let j = i + 1;
      if (toks[j] && toks[j].k === 'name') j++; // function nombre(...) (metodos punto)
      if (toks[j] && toks[j].k === 'op' && toks[j].v === '(') j = params(j);
      i = j - 1; continue;
    }
    if (t.v === 'for') {
      let j = i + 1;
      while (toks[j] && toks[j].k === 'name') {
        names.add(toks[j].v); j++;
        if (toks[j] && toks[j].k === 'op' && toks[j].v === ',') { j++; continue; }
        break;
      }
      i = j - 1; continue;
    }
  }
  return names;
}

// Devuelve el fuente con todos los locales internos renombrados por newTok()
export function renameLocals(src, newTok, only) {
  const toks = lex(src);
  const locals = collectLocals(toks);
  if (!locals.size) return src;
  const map = new Map();
  for (const n of locals) map.set(n, newTok());
  if (only) for (const n of locals) if (!only.has(n)) map.delete(n);
  if (globalThis.__DBG_LOCALS) console.log('LOCALS: ' + [...map.keys()].join(' '));
  // pila de contextos abiertos: 'T' constructor de tabla, 'P' parentesis/params,
  // 'B' cuerpo de bloque (function/do/if/repeat). La clave de constructor { k = v }
  // solo se detecta cuando el tope es T: dentro de un bloque B una asignacion
  // "local ok, r = ..." tras una coma ya no se confunde con una clave.
  const stack = [];
  const out = [];
  let last = 0;
  const prevTok = (i) => { for (let k = i - 1; k >= 0; k--) if (toks[k].k !== 'com') return toks[k]; return null; };
  const nextTok = (i) => { for (let k = i + 1; k < toks.length; k++) if (toks[k].k !== 'com') return toks[k]; return null; };
  const popIf = (want) => { if (stack.length && stack[stack.length - 1] === want) stack.pop(); };
  for (let i = 0; i < toks.length; i++) {
    const t = toks[i];
    if (t.k === 'kw') {
      if (t.v === 'function' || t.v === 'do' || t.v === 'if' || t.v === 'repeat') stack.push('B');
      else if (t.v === 'end' || t.v === 'until') popIf('B');
    } else if (t.k === 'op') {
      if (t.v === '{') stack.push('T');
      else if (t.v === '(') stack.push('P');
      else if (t.v === '}') popIf('T');
      else if (t.v === ')') popIf('P');
    }
    if (t.k !== 'name' || !map.has(t.v)) continue;
    const p = prevTok(i);
    const nx = nextTok(i);
    if (p && p.k === 'op' && (p.v === '.' || p.v === ':')) continue; // campo/metodo
    // clave de constructor { k = v }: '=' como siguiente token, tope T y venimos
    // de '{' o ','. El lexer emite '==' como un solo token, asi que '=' suelto
    // aqui solo puede ser asignacion de clave.
    if (nx && nx.k === 'op' && nx.v === '=' && stack[stack.length - 1] === 'T' && p && p.k === 'op' && (p.v === '{' || p.v === ',')) {
      continue;
    }
    out.push(src.slice(last, t.a));
    out.push(map.get(t.v));
    last = t.b;
  }
  out.push(src.slice(last));
  return out.join('');
}
