// Infernus: obfuscador unificado. UN SOLO ENGINE: la base VantLite (pool
// varint zigzag, lazy decode de protos, wire VLR5.1 con schedule de claves
// derivada en cadena, lanes KMR2, CFF estilo Prometheus, runtime en piezas
// STRK) + opMask de VantVM en los operandos + capa anti-dump. Los motores
// viejos ya no son seleccionables: no hay selector de engine.
import { build as buildInfernus } from './vantlite/engine.js';
import { POLICY, buildSeed } from './antidump.js';

export { POLICY };

export function build(source, opts = {}) {
  const seed = buildSeed(opts.seed);
  const seedHex = seed.toString(16).padStart(10, '0').slice(-10);
  const r = buildInfernus(String(source), { seedHex, nativeFactories: !!opts.nativeFactories });
  return { engine: 'infernus', seed, lua: r.lua, stats: r.stats, dbg: r.dbg };
}

export default { build, POLICY };
