// Metricas Collberg automatizadas sobre el corpus del checklist (Fase 16, tramo measure).
// Corre: node backend/lib/vantobf/metrics/metrics.mjs [--seed N]
// Potencia: literales y identificadores del original que sobreviven en claro en el ofuscado.
// Resiliencia: capas activas del build (cifrado, VM exterior, macros, shield, noval).
// Costo: ratio de bytes y de tiempo de ejecucion ofuscado vs original.
import { buildVantObf } from '../build.js';
import fs from 'fs';
import { execFileSync } from 'child_process';
const LUAU = '/tmp/luau-bin/luau';
const dir = new URL('../tests/checklist/', import.meta.url).pathname;
const outDir = new URL('.', import.meta.url).pathname;
let seedArg = 777001;
const si = process.argv.indexOf('--seed');
if (si > 0 && process.argv[si + 1]) seedArg = parseInt(process.argv[si + 1], 10) || seedArg;
const PRELUDE = "local __g = {}\ngame = __g workspace = __g task = __g\nwait = function() end getgenv = function() return setmetatable({}, {__index = _G}) end\nidentifyexecutor = function() return 'testenv' end\nhookmetamethod = function() end gethui = function() return __g end\n";
const KW = new Set(['and','break','do','else','elseif','end','false','for','function','if','in','local','nil','not','or','repeat','return','then','true','until','while','continue','self']);
const LIB = new Set(['game','workspace','print','pairs','ipairs','tostring','tonumber','type','typeof','select','unpack','string','table','math','os','io','pcall','xpcall','error','assert','setmetatable','getmetatable','rawget','rawset','rawequal','rawlen','next','require','getfenv','setfenv','coroutine','bit32','wait','task','tick','time','warn','settings','shared','_G','script','string','loadstring','debug','collectgarbage','newproxy','utf8','datetime','vector','cframe']);
const identifiersOf = (src) => {
  const out = new Set();
  for (const m of src.matchAll(/[A-Za-z_]\w*/g)) {
    const w = m[0];
    if (!KW.has(w) && !LIB.has(w)) out.add(w);
  }
  return out;
};
const literalsOf = (src) => {
  const out = [];
  for (const m of src.matchAll(/"((?:[^"\\]|\\.)*)"|'((?:[^'\\]|\\.)*)'/g)) {
    const raw = m[1] !== undefined ? m[1] : m[2];
    if (raw && raw.length >= 2 && raw.length <= 160) out.push(raw.replace(/\\(.)/g, '$1'));
  }
  return out;
};
const timed = (file) => {
  let best = Infinity, err = '';
  for (let i = 0; i < 2; i++) {
    const t0 = Date.now();
    try { execFileSync(LUAU, [file], { encoding: 'utf8', timeout: 120000 }); }
    catch (e) { err = ((e.stdout || '') + (e.stderr || '')).split('\n')[0] || 'error'; break; }
    const dt = Date.now() - t0;
    if (dt < best) best = dt;
  }
  return { ms: best === Infinity ? null : best, err };
};
const files = fs.readdirSync(dir).filter((f) => /^t\d+_.*\.lua$/.test(f)).sort();
const rows = [];
for (const f of files) {
  const src = fs.readFileSync(`${dir}/${f}`, 'utf8');
  const skipOrig = f === 't01b_bitwise.lua';
  let out;
  try { out = buildVantObf(src, seedArg, { style: 'aegis', mode: 'high' }); }
  catch (e) { rows.push({ test: f, error: 'build: ' + e.message }); continue; }
  const code = out.code, st = out.stats || {};
  const orig = `${outDir}_m_orig.lua`, obfF = `${outDir}_m_obf.lua`;
  fs.writeFileSync(orig, src);
  fs.writeFileSync(obfF, PRELUDE + code);
  const rO = skipOrig ? { ms: null, err: '' } : timed(orig);
  const rB = timed(obfF);
  const norm = (e) => (e.split('\n')[0] || '').replace(/_m_(orig|obf)\.lua:\d+:\s*/, '').trim();
  const sameErr = rB.err && !skipOrig && rO.err && norm(rB.err) === norm(rO.err);
  if (rB.err && !sameErr) { rows.push({ test: f, error: 'run: ' + rB.err }); continue; }
  if (!rB.err && !skipOrig && rO.err) { rows.push({ test: f, error: 'orig: ' + rO.err }); continue; }
  const body = code.replace(/^--[^\n]*\n/, '');
  const ids = [...identifiersOf(src)];
  const idLeak = ids.filter((w) => new RegExp('\\b' + w + '\\b').test(body)).length;
  const lits = literalsOf(src);
  const litLeak = lits.filter((s) => body.includes(s)).length;
  rows.push({
    test: f,
    bytes_in: src.length,
    bytes_out: code.length,
    size_ratio: +(code.length / Math.max(1, src.length)).toFixed(2),
    time_ratio: (rO.ms && rB.ms) ? +(rB.ms / Math.max(1, rO.ms)).toFixed(1) : null,
    id_mangle: ids.length ? +(((ids.length - idLeak) / ids.length) * 100).toFixed(1) : null,
    str_cipher: lits.length ? +(((lits.length - litLeak) / lits.length) * 100).toFixed(1) : null,
    protos: st.protos, instrs: st.instrs, macros: st.macros, shield: st.shield, noval: st.noval
  });
}
const ok = rows.filter((r) => !r.error);
const avg = (k) => ok.length ? +(ok.reduce((a, r) => a + (r[k] || 0), 0) / ok.length).toFixed(2) : null;
const layers = ok.length ? [...new Set(ok.flatMap((r) => ['cifrado_lcg', 'vm_exterior', r.macros > 0 ? 'macros' : null, r.shield > 0 ? 'shield' : null, r.noval > 0 ? 'noval' : null].filter(Boolean)))] : [];
const summary = {
  seed: seedArg,
  corpus: files.length,
  builds_ok: ok.length,
  fallos: rows.filter((r) => r.error).length,
  potencia: { id_mangle_pct: avg('id_mangle'), str_cipher_pct: avg('str_cipher') },
  costo: { size_ratio: avg('size_ratio'), time_ratio: avg('time_ratio') },
  resiliencia: { capas: layers, shield_promedio: avg('shield') },
  generado: new Date().toISOString(),
  rows
};
fs.writeFileSync(outDir + 'baseline.json', JSON.stringify(summary, null, 2));
console.log(JSON.stringify({ seed: summary.seed, builds_ok: summary.builds_ok, fallos: summary.fallos, potencia: summary.potencia, costo: summary.costo, resiliencia: summary.resiliencia }, null, 2));
