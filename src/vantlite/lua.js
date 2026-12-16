'use strict';
import crypto from "node:crypto";

// A lexical pass, not regex replacement inside strings/comments. Used only on
// generated VantLite runtime/factories, never as a source-decrypting fallback.
function spans(source) {
  const out = [];
  let i = 0;
  while (i < source.length) {
    const start = i,
      c = source[i];
    if (/\s/.test(c)) {
      while (i < source.length && /\s/.test(source[i])) i++;
      out.push(['space', source.slice(start, i)]);
      continue;
    }
    const comment = c === '-' && source[i + 1] === '-';
    const long = /^\[(=*)\[/.exec(
      source.slice(i + (comment ? 2 : 0), i + (comment ? 2 : 0) + 64),
    );
    if (long) {
      const at = i + (comment ? 2 : 0),
        close = ']' + long[1] + ']',
        end = source.indexOf(close, at + long[0].length);
      if (end < 0) throw Error('VantLite: unterminated generated literal');
      i = end + close.length;
      out.push([comment ? 'comment' : 'literal', source.slice(start, i)]);
      continue;
    }
    if (comment) {
      while (i < source.length && source[i] !== '\n' && source[i] !== '\r') i++;
      out.push(['comment', source.slice(start, i)]);
      continue;
    }
    if (c === '"' || c === "'") {
      i++;
      while (i < source.length) {
        if (source[i] === '\\') {
          i += 2;
          continue;
        }
        if (source[i++] === c) break;
      }
      out.push(['literal', source.slice(start, i)]);
      continue;
    }
    const name = /^[A-Za-z_][A-Za-z_0-9]*/.exec(source.slice(i, i + 256));
    if (name) {
      i += name[0].length;
      out.push(['name', name[0]]);
      continue;
    }
    const number =
      /^(?:0[xX][0-9a-fA-F]+(?:\.[0-9a-fA-F]*)?(?:[pP][+-]?\d+)?|(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)/.exec(
        source.slice(i, i + 128),
      );
    if (number) {
      i += number[0].length;
      out.push(['number', number[0]]);
      continue;
    }
    const operator = /^(?:\.\.\.|\.\.|==|~=|<=|>=|\/\/|::|<<|>>)/.exec(
      source.slice(i, i + 3),
    );
    const token = operator ? operator[0] : c;
    i += token.length;
    out.push(['op', token]);
  }
  return out;
}
function renameOutsideStrings(source, map) {
  return spans(source)
    .map(([kind, text]) =>
      kind === 'name' && Object.hasOwn(map, text) ? map[text] : text,
    )
    .join('');
}
function compact(source) {
  const tokens = spans(source).filter(
      ([kind]) => kind !== 'space' && kind !== 'comment',
    ),
    out = [];
  let previous;
  for (const token of tokens) {
    const [kind, text] = token;
    if (previous) {
      const [pk, pt] = previous,
        a = pt.at(-1),
        b = text[0];
      const merge =
        (/[A-Za-z_0-9]/.test(a) && /[A-Za-z_0-9]/.test(b)) ||
        (pk === 'number' && b === '.') ||
        (a === '.' && (b === '.' || kind === 'number')) ||
        [
          '--',
          '//',
          '==',
          '~=',
          '<=',
          '>=',
          '::',
          '<<',
          '>>',
          '[[',
          ']]',
        ].includes(a + b);
      if (merge) out.push(' ');
    }
    out.push(text);
    previous = token;
  }
  return out.join('');
}
function makeLocalMap(seed, list, reserved = new Set()) {
  const map = {};
  for (const name of list) {
    let value,
      index = 0;
    do {
      value =
        '_' +
        crypto
          .createHash('sha256')
          .update(String(seed) + '|' + name + '|' + index++)
          .digest('hex')
          .slice(0, 6);
    } while (reserved.has(value));
    reserved.add(value);
    map[name] = value;
  }
  return map;
}
function privateNames(source) {
  const words = [...new Set(source.match(/\bkm[A-Z][A-Za-z0-9]*\b/g) || [])];
  return renameOutsideStrings(
    source,
    makeLocalMap(crypto.randomBytes(16).toString('hex'), words),
  );
}
function buildId() {
  return crypto.randomBytes(8).toString('hex');
}
// Historical metadata tags remain readable. They are not keys/authentication,
// and are no longer embedded as a second verbose banner in generated output.
const TAG_KEY = Buffer.from('kmv|tag|2026|vantlite');
function decodeTag(tag) {
  try {
    const raw = Buffer.from(
      String(tag || '')
        .replace(/^--\s*/, '')
        .trim()
        .replace(/-/g, '+')
        .replace(/_/g, '/'),
      'base64',
    );
    if (raw.length < 7 || raw.length > 2048) return null;
    const salt = raw.subarray(-6),
      key = Buffer.concat([TAG_KEY, salt]),
      body = raw.subarray(0, -6),
      out = Buffer.allocUnsafe(body.length);
    for (let i = 0; i < body.length; i++)
      out[i] =
        body[i] ^
        key[(i + salt[0]) % key.length] ^
        (((i + salt[1]) * 37) & 255);
    return JSON.parse(out.toString('utf8'));
  } catch {
    return null;
  }
}

export { spans };
export { compact };
export { privateNames };
export { renameOutsideStrings };
export { makeLocalMap };
export { buildId };
export { decodeTag };
