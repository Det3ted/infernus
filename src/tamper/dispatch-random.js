// Dispatch aleatorizado por build: cada build sale con su propio orden de casos
// del dispatcher y su propio mapeo opcode -> slot, derivados de la semilla.
// Dos builds del mismo script no comparten spec.
'use strict';
function shuffleWithSeed(arr, seed) {
  const a = arr.slice();
  let s = seed >>> 0;
  const rnd = () => { s = (Math.imul(s ^ (s >>> 15), 2246822519) + 0x9E3779B9) >>> 0; return (s >>> 16) / 65536; };
  for (let i = a.length - 1; i > 0; i--) {
    const j = Math.floor(rnd() * (i + 1));
    const t = a[i]; a[i] = a[j]; a[j] = t;
  }
  return a;
}
module.exports = { shuffleWithSeed };
