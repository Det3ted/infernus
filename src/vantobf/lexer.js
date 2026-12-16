// VantObf - Lexer Lua 5.1 + extensiones Luau (asignaciones compuestas, continue)
export class LexError extends Error { constructor(msg, line) { super(`Linea ${line}: ${msg}`); this.line = line; } }

const KW = new Set(['and','break','do','else','elseif','end','false','for','function','if','in',
  'local','nil','not','or','repeat','return','then','true','until','while','continue']);

const PUNCT = [
  '...','..','.','::',':',',',';','(',')','[',']','{','}','+','-','*','/','//','%','^','#','==','~=','!=','<=','>=','<','>','=','+=','-=','*=','/=','//=','%=','^=','..=','->','&&','||','&','|','?','!'
];
// orden: los mas largos primero
PUNCT.sort((a,b) => b.length - a.length);

const ESC = { a:'\x07', b:'\b', f:'\f', n:'\n', r:'\r', t:'\t', v:'\v', '\\':'\\', '"':'"', "'":"'", '\n':'\n' };

function utf8Bytes(cp) {
  if (cp < 0x80) return String.fromCharCode(cp);
  if (cp < 0x800) return String.fromCharCode(0xC0 | (cp >> 6)) + String.fromCharCode(0x80 | (cp & 63));
  if (cp < 0x10000) return String.fromCharCode(0xE0 | (cp >> 12), 0x80 | ((cp >> 6) & 63), 0x80 | (cp & 63));
  return String.fromCharCode(0xF0 | (cp >> 18), 0x80 | ((cp >> 12) & 63), 0x80 | ((cp >> 6) & 63), 0x80 | (cp & 63));
}

// Segmento crudo (sin escapes) de una cadena larga: chars no-ASCII del source -> bytes UTF-8.
function rawSegBytes(seg) {
  let out = '';
  for (let i = 0; i < seg.length; i++) {
    const c = seg.charCodeAt(i);
    if (c < 0x80) { out += seg[i]; continue; }
    let cp = c, adv = 1;
    if (c >= 0xD800 && c <= 0xDBFF && i + 1 < seg.length) {
      const c2 = seg.charCodeAt(i + 1);
      if (c2 >= 0xDC00 && c2 <= 0xDFFF) { cp = 0x10000 + ((c - 0xD800) << 10) + (c2 - 0xDC00); adv = 2; }
    }
    out += utf8Bytes(cp);
    i += adv - 1;
  }
  return out;
}

export function tokenize(src) {
  const toks = [];
  let i = 0, line = 1;
  const n = src.length;
  let a0 = 0;
  function push(type, value) { toks.push({ type, value, line, a: a0, b: i }); }
  while (i < n) {
    const c = src[i];
    if (c === '\n') { line++; i++; continue; }
    if (c === ' ' || c === '\t' || c === '\r' || c === '\v' || c === '\f') { i++; continue; }
    // comentarios largos
    if (c === '-' && src[i+1] === '-') {
      let j = i + 2, lvl = 0;
      if (src[j] === '[') {
        j++;
        while (src[j] === '=') { lvl++; j++; }
        if (src[j] === '[') {
          const close = ']' + '='.repeat(lvl) + ']';
          const end = src.indexOf(close, j + 1);
          if (end === -1) throw new LexError('comentario largo sin cerrar', line);
          for (let k = i; k < end + close.length; k++) if (src[k] === '\n') line++;
          i = end + close.length; continue;
        }
      }
      // directiva de macro: --# ...
      if (src[i+2] === '#') {
        let j = i + 3, txt = '';
        while (j < n && src[j] !== '\n') { txt += src[j]; j++; }
        push('dir', txt);
        i = j; continue;
      }
      // comentario de linea normal
      while (i < n && src[i] !== '\n') i++;
      continue;
    }
    a0 = i;
    // shebang / luau type annotations basicas: <, :: se tratan como punct
    if (c >= '0' && c <= '9' || (c === '.' && src[i+1] >= '0' && src[i+1] <= '9')) {
      const s = src.slice(i);
      let m = null;
      const isBin = /^0[bB]/.test(s);
      let isHex = /^0[xX]/.test(s);
      if (isBin) {
        m = s.match(/^0[bB][01_]+/);
        if (m) { push('num', parseInt(m[0].replace(/_/g, '').slice(2), 2)); i += m[0].length; continue; }
      } else if (isHex) {
        m = s.match(/^0[xX][0-9a-fA-F_]*\.?[0-9a-fA-F_]*(?:[pP][+-]?\d+)?/);
        if (m && !/[0-9a-fA-F]/.test(m[0].slice(2).replace(/\./g, ''))) m = null;
      } else {
        m = s.match(/^(?:\d[\d_]*(?:\.\d[\d_]*)?|\.\d[\d_]*)(?:[eE][+-]?\d+)?/);
      }
      if (!m || !m[0]) throw new LexError('numero mal formado', line);
      const txt = m[0].replace(/_/g, '');
      let val;
      if (isHex) {
        const pm = txt.match(/[pP]([+-]?\d+)$/);
        const exp = pm ? parseInt(pm[1], 10) : 0;
        const mant = txt.replace(/[pP][+-]?\d+$/, '');
        const body = mant.slice(2);
        if (body.indexOf('.') === -1) {
          val = parseInt(body, 16) * Math.pow(2, exp);
        } else {
          const dot = body.indexOf('.');
          const ip = body.slice(0, dot) || '0';
          const fp = body.slice(dot + 1);
          val = (parseInt(ip, 16) + parseInt(fp || '0', 16) * Math.pow(2, -4 * fp.length)) * Math.pow(2, exp);
        }
      } else {
        val = parseFloat(txt);
      }
      push('num', val); i += m[0].length; continue;
    }
    if (c === '"' || c === "'") {
      let j = i + 1, out = '';
      while (j < n && src[j] !== c) {
        if (src[j] === '\\') {
          const e = src[j+1];
          if (e === '\n') { out += '\n'; j += 2; line++; continue; }
          if (e === 'x' || e === 'X') { out += String.fromCharCode(parseInt(src.slice(j+2, j+4), 16)); j += 4; continue; }
          if (e === 'z' || e === 'Z') { let k = j + 2; while (src[k] === ' ' || src[k] === '\n' || src[k] === '\t' || src[k] === '\r') { if (src[k] === '\n') line++; k++; } j = k; continue; }
          if (e === 'z') { j += 2; continue; }
          if (e >= '0' && e <= '9') { const m2 = src.slice(j+1).match(/^\d{1,3}/); out += String.fromCharCode(parseInt(m2[0], 10)); j += 1 + m2[0].length; continue; }
          if (e === 'u' || e === 'U') {
            const m2 = src.slice(j+2).match(/^\{([0-9a-fA-F]+)\}/);
            if (!m2) throw new LexError('escape \\u mal formado', line);
            out += utf8Bytes(parseInt(m2[1], 16)); j += 2 + m2[0].length; continue;
          }
          const ch = ESC[e]; if (ch === undefined) throw new LexError('escape desconocido \\' + e, line);
          out += ch; j += 2; continue;
        }
        if (src[j] === '\n') throw new LexError('cadena sin cerrar', line);
        const cch = src.charCodeAt(j);
        if (cch < 0x80) { out += src[j]; j++; continue; }
        // char no-ASCII del source (UTF-8 decodificado) -> sus bytes UTF-8 (Lua = bytes)
        let cpq = cch, advq = 1;
        if (cch >= 0xD800 && cch <= 0xDBFF && j + 1 < n) {
          const c2q = src.charCodeAt(j + 1);
          if (c2q >= 0xDC00 && c2q <= 0xDFFF) { cpq = 0x10000 + ((cch - 0xD800) << 10) + (c2q - 0xDC00); advq = 2; }
        }
        out += utf8Bytes(cpq); j += advq;
      }
      if (j >= n) throw new LexError('cadena sin cerrar', line);
      push('str', out); i = j + 1; continue;
    }
    // cadena larga [[ ... ]] con nivel =
    if (c === '[') {
      let j = i + 1, lvl = 0;
      while (src[j] === '=') { lvl++; j++; }
      if (src[j] === '[') {
        const open = '[' + '='.repeat(lvl) + '[';
        const close = ']' + '='.repeat(lvl) + ']';
        let start = j + 1;
        if (src[start] === '\n') { start++; line++; }
        const end = src.indexOf(close, start);
        if (end === -1) throw new LexError('cadena larga sin cerrar', line);
        for (let k = i; k < end; k++) if (src[k] === '\n') line++;
        push('str', rawSegBytes(src.slice(start, end))); i = end + close.length; continue;
      }
    }
    if (/[A-Za-z_]/.test(c)) {
      let j = i; while (j < n && /[A-Za-z0-9_]/.test(src[j])) j++;
      const w = src.slice(i, j);
      push(KW.has(w) ? 'kw' : 'name', w); i = j; continue;
    }
    const p = PUNCT.find(pp => src.startsWith(pp, i));
    if (!p) throw new LexError('caracter inesperado ' + JSON.stringify(c), line);
    push('punct', p); i += p.length; continue;
  }
  push('eof', null);
  // b exacto: el fin de cada token es el inicio del siguiente (el srcText que se
  // re-tokeniza aqui no trae comentarios, asi no hay huecos con texto suelto)
  for (let k = 0; k < toks.length - 1; k++) toks[k].b = toks[k + 1].a;
  toks[toks.length - 1].b = n;
  return toks;
}
