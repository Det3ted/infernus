import { buildVantObf } from '/workspace/Protegetuscriptlua/backend/lib/vantobf/build.js';
import fs from 'fs';
import { execFileSync } from 'child_process';
const LUAU = '/tmp/lunebin/lune';
const dir = '/workspace/Protegetuscriptlua/backend/lib/vantobf/tests/checklist';
const files = fs.readdirSync(dir).filter(f => /^t\d+_.*\.lua$/.test(f)).sort();
let pass = 0, fail = 0;
for (const f of files) {
  const src = fs.readFileSync(`${dir}/${f}`, 'utf8');
  let out;
  try { out = buildVantObf(src, 777001, { style: 'aegis', mode: 'high' }).code; }
  catch (e) { console.log(`BUILD ${f}: FAIL ${e.message}`); fail++; continue; }
  fs.writeFileSync('/tmp/_chk_orig.lua', src);
  const PRELUDE = "local __g = {}\ngame = __g workspace = __g task = {spawn = function() end, defer = function() end, delay = function() end, cancel = function() end}\nwait = function() end getgenv = function() return setmetatable({}, {__index = _G}) end\nidentifyexecutor = function() return 'testenv' end\nhookmetamethod = function() end gethui = function() return __g end\n";
  fs.writeFileSync('/tmp/_chk_obf.lua', PRELUDE + out);
  const normErr = (e) => (e.split('\n')[0] || '').replace(/^\/tmp\/_chk_(orig|obf)\.lua:\d+:\s*/, '').trim();
  let o1, o2, e1 = '', e2 = '';
  const skipOrig = f === 't01b_bitwise.lua'; // el CLI local no tokeniza & | ~ << >>; el VM si
  if (skipOrig) { o1 = '(skip)'; e1 = ''; }
  else {
    try { o1 = execFileSync(LUAU, ['run', '/tmp/_chk_orig.lua'], { encoding: 'utf8', timeout: 120000 }); }
    catch (e) { o1 = ''; e1 = (e.stdout || '') + (e.stderr || ''); }
  }
  try { o2 = execFileSync(LUAU, ['run', '/tmp/_chk_obf.lua'], { encoding: 'utf8', timeout: 120000 }); }
  catch (e) { o2 = ''; e2 = (e.stdout || '') + (e.stderr || ''); }
  const n1 = normErr(e1), n2 = normErr(e2);
  const ok = skipOrig ? (!n2 && o2.trim().length > 0) : (o1 === o2 && n1 === n2);
  if (ok) { console.log(`${f}: PASS`); pass++; }
  else {
    console.log(`${f}: FAIL`);
    console.log(`  orig stdout: ${JSON.stringify(o1)} err: ${JSON.stringify(n1.slice(0, 200))}`);
    console.log(`  obf  stdout: ${JSON.stringify(o2)} err: ${JSON.stringify(n2.slice(0, 300))}`);
    fail++;
  }
}
console.log(`\n${pass} pass, ${fail} fail de ${files.length}`);
