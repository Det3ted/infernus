// Pool de constantes: enteros en varint zigzag (tag numerico, sin string alloc).
// Puerto de la tecnica VantLite (tag 6): los enteros van codificados y el runtime
// los decodifica con aritmetica pura.
'use strict';
function zigzagEncode(n) { return (n < 0 ? ((-n) * 2 - 1) : n * 2); }
function zigzagDecode(u) { return (u & 1) ? -((u + 1) >> 1) : (u >> 1); }
function writeVarint(out, u) {
  while (u > 0x7F) { out.push((u & 0x7F) | 0x80); u >>>= 7; }
  out.push(u);
}
function readVarint(buf, pos) {
  let u = 0, shift = 0, b;
  do { b = buf[pos.p++]; u |= (b & 0x7F) << shift; shift += 7; } while (b & 0x80);
  return u >>> 0;
}
module.exports = { zigzagEncode, zigzagDecode, writeVarint, readVarint };
