// Tabla de opcodes de la VM Infernus. Se define en fase 1 junto al IR.
// Requisitos que impone el resto del motor:
//  - cada opcode debe poder vivir bajo opMask (operandos mascarados por fase)
//  - el orden de casos del dispatcher se resuelve en runtime (lanes), aqui solo
//    se define el set semantico
module.exports = { OPS: {} };
