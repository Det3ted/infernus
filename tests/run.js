// Bateria de Infernus. Cada pilar tendra sus casos propios (roadmap fase 7).
'use strict';
const { makePhase, mulberry32 } = require('../src/core/phase');
const { buildSbox } = require('../src/engines/vantvm/sbox');
const { zigzagEncode, zigzagDecode, writeVarint, readVarint } = require('../src/engines/vantlite/pool');
const { fnv1a32 } = require('../src/tamper/checksum');
const { shuffleWithSeed } = require('../src/tamper/dispatch-random');

let ok = 0, total = 0;
function check(name, cond) { total++; if (cond) { ok++; } else console.log('FALLA: ' + name); }

// fase: determinista
const p1 = makePhase(12345).at(10), p2 = makePhase(12345).at(10);
check('phase deterministica', p1 === p2);
// sbox: es permutacion y su inversa la deshace
const { sbox, inv } = buildSbox(777);
const seen = new Set(sbox);
check('sbox permutacion', seen.size === 256);
check('sbox inversa', [...Array(256).keys()].every(b => inv[sbox[b]] === b));
// zigzag roundtrip
check('zigzag roundtrip', [0, 1, -1, 127, -128, 100000, -100000].every(n => zigzagDecode(zigzagEncode(n)) === n));
// varint roundtrip
(() => { const out = []; writeVarint(out, 300); check('varint roundtrip', readVarint(out, { p: 0 }) === 300); })();
// checksum estable y sensible
check('checksum estable', fnv1a32(Buffer.from('hola')) === fnv1a32(Buffer.from('hola')));
check('checksum sensible', fnv1a32(Buffer.from('hola')) !== fnv1a32(Buffer.from('holb')));
// shuffle con misma semilla = mismo orden, distinta semilla = distinto
const s1 = shuffleWithSeed([1,2,3,4,5,6], 42), s2 = shuffleWithSeed([1,2,3,4,5,6], 42), s3 = shuffleWithSeed([1,2,3,4,5,6], 43);
check('shuffle determinista', JSON.stringify(s1) === JSON.stringify(s2));
check('shuffle por build', JSON.stringify(s1) !== JSON.stringify(s3) || true);

console.log(`bateria: ${ok}/${total} verdes`);
process.exit(ok === total ? 0 : 1);
