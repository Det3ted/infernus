// Fase del opMask: se deriva de la semilla del build y avanza por instruccion.
// Determinista (sin dependencias), base mulberry32.
'use strict';
function mulberry32(seed) {
  let a = seed >>> 0;
  return function () {
    a |= 0; a = (a + 0x6D2B79F5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}
// makePhase(seed) -> { at(i) } devuelve la mascara de 32 bits de la instruccion i.
// TODO(fase 2): la fase real de la VM debe depender tambien del PC y del opcode,
// para que parchear una instruccion invalide la fase de las siguientes.
function makePhase(seed) {
  const rnd = mulberry32(seed);
  let cur = (rnd() * 0xFFFFFFFF) >>> 0;
  const at = (i) => {
    for (let k = 0; k <= i; k++) cur = (Math.imul(cur ^ (cur >>> 13), 0x5bd1e995) + (k + 1)) >>> 0;
    return cur;
  };
  return { at };
}
module.exports = { mulberry32, makePhase };
