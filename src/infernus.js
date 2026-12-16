// Infernus: driver unificado del obfuscador.
// Motores portados y operativos:
//   vantvm   - motor arbol con opMask (operandos enmascarados por fase) + sbox
//              inverso; split opcional (motor aparte para el loader, datos vm7).
//   vantlite - pool varint zigzag + lazy decode de protos (wire VLR3); el
//              opcode map se baraja por build y el hash se verifica al cargar.
// La capa anti-dump vive en src/antidump.js. KMR2 (lane evolution) y el CFF
// portado de kingmor estan en src/kingmor/ para integrarse al dispatch.
import crypto from 'crypto';
import { buildVantObf, BuildError } from './vantobf/build.js';
import { build as buildVantLite } from './vantlite/engine.js';
import { POLICY, buildSeed } from './antidump.js';

export { POLICY };

export function build(source, opts = {}) {
  const engine = opts.engine || 'vantvm';
  const seed = buildSeed(opts.seed);
  if (engine === 'vantvm') {
    const r = buildVantObf(String(source), seed, {
      mode: opts.mode || 'medium',
      split: !!opts.split,
      engine: opts.vmEngine || 3,
      guard: opts.guard,
      loaderPrelude: opts.loaderPrelude,
    });
    return { engine: 'vantvm', seed, ...r };
  }
  if (engine === 'vantlite') {
    const seedHex = seed.toString(16).padStart(10, '0').slice(-10);
    const r = buildVantLite(String(source), { seedHex, nativeFactories: !!opts.nativeFactories });
    return { engine: 'vantlite', seed, lua: r.lua, stats: r.stats };
  }
  throw new Error('Infernus: motor desconocido: ' + engine);
}

export default { build, POLICY };
