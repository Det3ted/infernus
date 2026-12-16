// opMask: enmascara/des-enmascara un stream de instrucciones con la fase.
// El encoder aplica mask antes de emitir; el runtime aplica la misma antes de leer.
// Contrato fase 2: emitInstruction(instr, i) -> bytes mascarados con phase.at(i)
// y pasada por sbox. decodeStream(bytes) hace la inversa.
'use strict';
const { makePhase } = require('../core/phase');
function maskWord(word, phaseAt) { return (word ^ phaseAt) >>> 0; }
module.exports = { maskWord, makePhase };
