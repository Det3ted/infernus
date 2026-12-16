// Policy anti-tamper (heredada de Hyperium, la mejor existente):
//   1. Reportar primero: toda deteccion se reporta al server antes de cortar.
//   2. Corte duro SOLO ante dumper_markers (evidencia de dump real).
//   3. Challenge del server para casos dudosos: el server decide, no el cliente.
//   4. Nunca cortar por heuristica: un usuario legitimo ejecutando el script
//      correcto nunca ve un corte.
'use strict';
const POLICY = { REPORT_FIRST: 1, HARD_CUT_ONLY: 'dumper_markers', SERVER_CHALLENGE: true };
module.exports = { POLICY };
