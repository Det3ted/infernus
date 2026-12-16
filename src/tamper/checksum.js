// Checksum del bytecode YA DESCIFRADO al usarse (anadido nuevo de Infernus).
// El runtime verifica el hash del bloque cada vez que lo decodifica; un parche
// en memoria rompe con reporte (nunca corte silencioso de usuarios legitimos).
'use strict';
function fnv1a32(bytes, seed) {
  let h = (seed || 0x811c9dc5) >>> 0;
  for (let i = 0; i < bytes.length; i++) {
    h ^= bytes[i];
    h = Math.imul(h, 0x01000193) >>> 0;
  }
  return h >>> 0;
}
module.exports = { fnv1a32 };
