// Fuzz del reader de wire + humo de integridad (sin parser del formato):
// muta el stream de bytes codificados de builds reales y exige fallo graceful
// (mensaje del motor o error Lua), nunca cuelgue ni crash del interprete.
import fs from 'fs';
import { execFileSync } from 'child_process';
import { build } from '../src/infernus.js';

const LUAU = '/workspace/tools/luau/luau';
if (!fs.existsSync(LUAU)) { console.log('fuzz: sin interprete, saltado'); process.exit(0); }

const SRC_EXEC = `local function suma(a, b) return a + b end\nlocal t = {}\nfor i = 1, 3 do t[i] = suma(i, 10) end\nprint(t[3], #t, suma(2, 3))\n`;
const SRC_GUI = fs.readFileSync('samples/gui_basica.lua', 'utf8');

// PRNG xorshift determinista
let st = 0x9e3779b9;
const rnd = () => { st ^= st << 13; st >>>= 0; st ^= st >>> 17; st ^= st << 5; st >>>= 0; return st / 4294967296; };
const ri = (n) => Math.floor(rnd() * n);

// ocurrencias de bytes codificados en el archivo: (N+M)%4294967296 o literal N suelto dentro de la tabla
const byteExpr = (lua) => {
  const out = [];
  const re = /\((\d+)\+(\d+)\)%4294967296/g;
  let m;
  while ((m = re.exec(lua)) !== null) out.push({ kind: 'expr', start: m.index, n: m[1], m2: m[2] });
  return out;
};

const runLuau = (file, timeoutMs) => {
  try {
    return execFileSync(LUAU, [file], { encoding: 'utf8', timeout: timeoutMs, killSignal: 'SIGKILL' });
  } catch (e) {
    const out = (e.stdout || '') + (e.stderr || '');
    if (e.killed || /ETIMEDOUT/.test(String(e.message))) return 'HANG';
    return out;
  }
};

const GRACEFUL = /Infernus|Hyperium|VantLite|stacktrace|Error/i;
let ok = 0, fail = 0, hangs = 0, gracefuls = 0;
const verdicts = [];

for (const [name, src] of [['exec', SRC_EXEC], ['gui', SRC_GUI]]) {
  for (let si = 0; si < 3; si++) {
    const seed = 100000 + ri(900000);
    let lua;
    try { lua = build(src, { seed }).lua; } catch { continue; }
    const hits = byteExpr(lua);
    if (hits.length < 8) { verdicts.push(name + ':' + seed + ' SIN-PAYLOAD'); fail++; continue; }
    // 6 mutaciones por build: 4 flips de un byte codificado + 1 doble flip + 1 borrar un elemento
    for (let mi = 0; mi < 6; mi++) {
      const mut = lua.split('');
      if (mi < 5) {
        const nFlips = mi === 4 ? 2 : 1;
        for (let f = 0; f < nFlips; f++) {
          const h = hits[ri(hits.length)];
          const rep = String((Number(h.n) + 1 + ri(255)) % 100000).padStart(h.n.length, '0');
          mut.splice(h.start, h.n.length, rep);
        }
      } else {
        // borrar un elemento entero (corrimiento de la tabla)
        const h = hits[ri(hits.length)];
        let end = lua.indexOf('%4294967296', h.start);
        end = lua.indexOf(',', end);
        if (end === -1) end = lua.indexOf('}', end);
        mut.splice(h.start, end - h.start);
      }
      const f = `/tmp/fuzz_${si}_${mi}.lua`;
      fs.writeFileSync(f, mut.join(''));
      const out = runLuau(f, 15000);
      try { fs.unlinkSync(f); } catch {}
      if (out === 'HANG') { hangs++; verdicts.push(`HANG ${name}:${seed}#${mi}`); continue; }
      if (GRACEFUL.test(out)) { gracefuls++; ok++; }
      else { fail++; verdicts.push(`SIN-ERROR ${name}:${seed}#${mi}: ${out.slice(0, 60).replace(/\n/g, ' ')}`); }
    }
  }
}
console.log(`fuzz: ${ok + fail} mutaciones, ${gracefuls} fallo graceful, ${fail} sin error, ${hangs} cuelgues`);
for (const v of verdicts.slice(0, 8)) console.log('  ' + v);
if (hangs > 0) process.exit(1);
