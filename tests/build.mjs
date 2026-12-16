// Test de builds reales de Infernus: ambos motores, determinismo por semilla
// y dispatch aleatorizado por build (semilla distinta => salida distinta).
import { build } from '../src/infernus.js';

const SRC = `local t = {}
for i = 1, 3 do t[i] = i * 2 end
return t[3]
`;
let ok = 0, total = 0;
const check = (name, cond) => { total++; if (cond) ok++; else console.log('FALLA: ' + name); };

try {
  const a = build(SRC, { engine: 'vantvm', seed: 12345, mode: 'medium' });
  check('vantvm: build completo', typeof a.code === 'string' && a.code.length > 200);
  check('vantvm: stats', a.stats && a.stats.protos >= 1);
  const a2 = build(SRC, { engine: 'vantvm', seed: 12345, mode: 'medium' });
  check('vantvm: determinista por semilla', a.code === a2.code);
  const a3 = build(SRC, { engine: 'vantvm', seed: 999, mode: 'medium' });
  check('vantvm: dispatch por build', a.code !== a3.code);

  const b = build(SRC, { engine: 'vantlite', seed: 777 });
  check('vantlite: build completo', typeof b.lua === 'string' && b.lua.includes('vlChars'));
  check('vantlite: wire VLR3', b.stats && b.stats.wire === 'VLR3');
  const b2 = build(SRC, { engine: 'vantlite', seed: 777 });
  check('vantlite: determinista por semilla', b.lua === b2.lua);
  const b3 = build(SRC, { engine: 'vantlite', seed: 4242 });
  check('vantlite: dispatch por build', b.lua !== b3.lua);
} catch (err) {
  console.log('ERROR de build:', err && err.message);
  process.exit(1);
}
console.log(`infernus build test: ${ok}/${total} verdes`);
process.exit(ok === total ? 0 : 1);
