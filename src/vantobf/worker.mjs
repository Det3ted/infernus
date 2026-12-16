// Worker de builds para VantObf: proceso hijo que carga SOLO el motor.
// El servidor escribe el pedido (fuente, semilla, opciones) en un .json y lee el
// resultado de otro, asi la memoria de una build grande se libera entera al salir
// del proceso y un crash de build no tira el servidor. El motor corre igual que
// en el proceso padre: misma semilla -> mismos bytes.
import fs from 'fs';
import { buildVantObf, BuildError } from './build.js';

const inPath = process.argv[2];
const outPath = process.argv[3];
let out;
try {
  const req = JSON.parse(fs.readFileSync(inPath, 'utf8'));
  const r = buildVantObf(String(req.source || ''), Number(req.seed) || 1, req.opts || {});
  out = { ok: true, result: r };
} catch (err) {
  out = {
    ok: false,
    buildError: err instanceof BuildError,
    message: (err && err.message) || String(err),
  };
} finally {
  try { fs.writeFileSync(outPath, JSON.stringify(out)); }
  catch (e) { console.error('[vanto-worker] no pude escribir el resultado:', e && e.message); process.exitCode = 1; }
}
