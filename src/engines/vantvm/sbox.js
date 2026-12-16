// s-box por build: permutacion de 256 bytes derivada de la semilla, mas la inversa.
'use strict';
function buildSbox(seed) {
  const sbox = new Uint8Array(256);
  for (let i = 0; i < 256; i++) sbox[i] = i;
  let s = seed >>> 0;
  const rnd = () => { s = (Math.imul(s ^ (s >>> 15), 2246822519) + 0x9E3779B9) >>> 0; return (s >>> 16) / 65536; };
  for (let i = 255; i > 0; i--) { // Fisher-Yates
    const j = Math.floor(rnd() * (i + 1));
    const t = sbox[i]; sbox[i] = sbox[j]; sbox[j] = t;
  }
  const inv = new Uint8Array(256);
  for (let i = 0; i < 256; i++) inv[sbox[i]] = i;
  return { sbox, inv };
}
module.exports = { buildSbox };
