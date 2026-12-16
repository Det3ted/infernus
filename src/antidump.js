// Infernus anti-dump: la capa contra dumps del payload.
// NO es auth: esto es un ofuscador. El corte nunca castiga a un usuario
// legitimo ejecutando el script correcto.
//
// Policy (heredada de Hyperium, la mejor de las que existen):
//   1. Reportar primero: toda deteccion se reporta antes de cualquier corte.
//   2. Corte duro SOLO ante dumper_markers (evidencia de dump real).
//   3. Challenge del server para casos dudosos: el server decide, no el cliente.
//   4. Nunca cortar por heuristica.
//
// Anadidos de Infernus:
//   - checksum del bytecode ya descifrado al usarse: el runtime verifica el
//     hash del bloque cada vez que lo decodifica, no solo del blob al cargar.
//     VantLite ya verifica vlHash al cargar; la verificacion por bloque va en
//     el runtime de cada motor.
//   - dispatch aleatorizado por build: cada build lleva su propia semilla, asi
//     el opcode map y el layout no se comparten entre builds. VantLite ya
//     baraja el opcode map por semilla; VantVM deriva todo de la semilla.
import crypto from 'crypto';

export const POLICY = Object.freeze({
  REPORT_FIRST: true,
  HARD_CUT_ONLY: 'dumper_markers',
  SERVER_CHALLENGE: true,
  CHECKSUM_AT_USE: true,
  PER_BUILD_DISPATCH: true,
});

// Semilla por build: numero en [1, 2^31) para VantVM; VantLite la usa como 5
// bytes hex. Misma semilla => mismos bytes; semilla distinta => spec distinta.
export function buildSeed(seed) {
  if (seed !== undefined && seed !== null && Number.isFinite(Number(seed))) {
    const n = Math.floor(Number(seed)) % 2147483647;
    return n > 0 ? n : n + 2147483646;
  }
  return crypto.randomInt(1, 2 ** 31);
}

export default { POLICY, buildSeed };
