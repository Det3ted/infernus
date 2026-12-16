// CFF estilo Prometheus: aplastar el control flow en un dispatcher de bloques.
// REGLA: el dispatcher NUNCA queda plano ni legible; vive debajo de opMask y
// lane evolution. Los bloques se numeran por build y el orden de casos va
// aleatorizado (src/tamper/dispatch-random.js).
// Contrato fase 5: flatten(irFunc) -> lista de bloques + tabla de saltos.
module.exports = {};
