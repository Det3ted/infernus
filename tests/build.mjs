// Tests de Infernus: builds reales de ambos motores, determinismo por semilla,
// dispatch aleatorizado por build y ejecucion comparada raw vs ofuscado bajo luau.
import fs from 'fs';
import { execFileSync } from 'child_process';
import { build } from '../src/infernus.js';

const SRC = `local t = {}
for i = 1, 3 do t[i] = i * 2 end
return t[3]
`;
// Con funcion anidada: ejercita lazy decode (vlEnsure) y checksum por bloque.
const SRC_EXEC = `local function suma(a, b) return a + b end
local t = {}
for i = 1, 3 do t[i] = suma(i, 10) end
print(t[3], #t, suma(2, 3))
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
  check('vantlite: build completo', typeof b.lua === 'string' && b.lua.length > 1000);
  check('vantlite: wire VLR5 (lanes + bloques cifrados)', b.stats && b.stats.wire === 'VLR5' && b.stats.lanes === true && b.stats.blocks === true);
  const b2 = build(SRC, { engine: 'vantlite', seed: 777 });
  check('vantlite: determinista por semilla', b.lua === b2.lua);
  const b3 = build(SRC, { engine: 'vantlite', seed: 4242 });
  check('vantlite: dispatch por build', b.lua !== b3.lua);
  check('cabecera: linea 1 exacta', b.lua.split('\n')[0] === '-- this file is Protect by Infernus');
  check('cff: maquina de estados en el dispatch', b.stats && b.stats.cff === true);
  check('runtime cifrado: sin fragmentos del VM en el output', !b.lua.includes('maxRegs') && !b.lua.includes('vlNewClosure') && !b.lua.includes('local st=o') && !b.lua.includes('R[a]='));
  check('runtime cifrado: piezas del chunk', b.stats && b.stats.runtimePieces >= 2);
  check('cff: nada de cadena plana con opcodes visibles', !b.lua.includes('elseif o=='));
  const leaks = ['Hyperium', 'Infernus', 'VantLite', 'imagen daniada', 'error de ejecucion',
    'bloque alterado', 'REPORT', 'VLR5', 'Damaged image', 'integrity'];
  const bodyLeak = b.lua.slice(b.lua.indexOf('\n') + 1);
  const found = leaks.filter((w) => bodyLeak.includes(w));
  check('anti-leak: sin strings legibles del motor en el output', found.length === 0 && JSON.stringify(found));
  const idLeaks = b.lua.match(/\bvl[A-Z][A-Za-z0-9]*/g) || [];
  check('anti-leak ids: rename lexico completo (ningun vl*)', idLeaks.length === 0 && JSON.stringify(idLeaks));
  // Escaneo real de literales: un regex apareja la comilla de cierre de un
  // string corto con la de apertura del siguiente. Scanner por pares.
  const luaLits = (() => {
    const out = [];
    let cur = null;
    for (let i = 0; i < b.lua.length; i++) {
      const c = b.lua[i];
      if (cur === null) { if (c === '"') cur = { at: i, len: 0 }; continue; }
      if (c === '\\') { i++; cur.len++; continue; }
      if (c === '"') { out.push(cur); cur = null; continue; }
      cur.len++;
    }
    return out;
  })();
  const longLits = luaLits.filter((l) => l.len >= 17);
  check('anti-leak: ninguna cadena larga en el output salvo el payload', longLits.length === 1 && JSON.stringify(longLits.map((l) => l.len)));
  const ids2 = (build(SRC, { engine: 'vantlite', seed: 4242 }).lua.match(/_[0-9a-f]{6}\b/g) || []).filter((v, i, a) => a.indexOf(v) === i);
  const idsB = (b.lua.match(/_[0-9a-f]{6}\b/g) || []).filter((v, i, a) => a.indexOf(v) === i);
  check('rename por build: nombres distintos por semilla', idsB.length > 5 && idsB.join() !== ids2.join());

  const LUAU = '/workspace/tools/luau/luau';
  if (fs.existsSync(LUAU)) {
    const runCase = (script) => {
      const wrapped = `local __out = {}
local __p = print
print = function(...) local t = {} for i = 1, select('#', ...) do t[i] = tostring(select(i, ...)) end __out[#__out + 1] = table.concat(t, "\\t") end
local __f = function(...)
${script}
end
local okf, errf = pcall(__f)
if okf then __p("__OUT|" .. table.concat(__out, "||")) else __p("__ERR|" .. tostring(errf)) end
`;
      const f = `/tmp/infer_case_${Math.random().toString(36).slice(2)}.lua`;
      fs.writeFileSync(f, wrapped);
      try {
        return execFileSync(LUAU, [f], { encoding: 'utf8' }).trim();
      } catch (e) {
        return 'EXECFAIL|' + String((e && e.stderr) || (e && e.message) || e);
      } finally { try { fs.unlinkSync(f); } catch {} }
    };
    const raw = runCase(SRC_EXEC);
    const obf = runCase(build(SRC_EXEC, { engine: 'vantlite', seed: 31415 }).lua);
    check('ejecucion: raw produce salida', raw.startsWith('__OUT|13') && raw.includes('5'));
    check('ejecucion: ofuscado == raw (lanes + lazy + checksum al usarse)', raw === obf && raw.length > 0);
    const COMPILE = '/workspace/tools/luau/luau-compile';
    if (fs.existsSync(COMPILE)) {
      const cf = '/tmp/infer_compile_' + Math.random().toString(36).slice(2) + '.lua';
      fs.writeFileSync(cf, build(SRC_EXEC, { engine: 'vantlite', seed: 2718 }).lua);
      try { execFileSync(COMPILE, [cf], { encoding: 'utf8' }); check('luau-compile: output compila limpio', true); }
      catch (e) { check('luau-compile: output compila limpio', false); }
      finally { try { fs.unlinkSync(cf); } catch {} }
    }
  }
} catch (err) {
  console.log('ERROR de build:', err && err.message);
  process.exit(1);
}
console.log(`infernus build test: ${ok}/${total} verdes`);
process.exit(ok === total ? 0 : 1);
