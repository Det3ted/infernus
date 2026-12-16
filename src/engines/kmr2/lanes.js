// Lane evolution (KMR2): el dispatch muta mientras corre.
// Plan fase 4:
//  - cada build genera N lanes; cada lane es un mapeo opcode -> slot del dispatcher
//  - el runtime rota de lane a lane cada K instrucciones (o al entrar a un proto),
//    con el paso gobernado por la fase del build
//  - la spec estatica extraida del binario describe solo la lane inicial: queda
//    vieja en cuanto el runtime avanza
// Contrato:
//   makeLanes(seed, opcodes) -> { lanes, at(n) }   n = numero de evolucion
module.exports = {};
