// VM de registros compacta (estilo Prometheus): instrucciones con registros
// directos en vez de stack puro, para velocidad. El formato concreto de instruccion
// se define junto con la tabla de opcodes de src/core/opcodes.js.
// Contrato fase 5: encodeInstr(op, a, b, c, k) -> word; execute(frame) -> resultado.
module.exports = {};
