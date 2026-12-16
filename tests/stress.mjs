// Stress de ejecucion real: compara raw vs ofuscado bajo un interprete Lua de
// verdad para un set amplio de programas (closures, varargs, metatablas,
// coroutines, recursion, multi-retorno, string lib, aritmetica). Usa `texlua`
// (el Lua embebido en TeX Live, API compatible con 5.1 en todo lo que el
// motor toca) si esta disponible; si no, el test se salta sin fallar, igual
// que build.mjs hace con `luau`.
//
// Nota sobre tostring de numeros: el motor representa todos los numeros como
// double (igual que Lua 5.1 y Luau, que no tienen subtipo entero). Lua 5.3+
// SI distingue entero/float y le agrega ".0" a los floats que lucen enteros
// (tostring(1.0) -> "1.0" en 5.3, pero "1" en 5.1/Luau). Si el interprete de
// prueba es 5.3+, eso produce diffs cosmeticos que NO existen en el runtime
// real objetivo (5.1/Luau). Por eso forzamos aqui un tostring con formato
// "%.14g" (el mismo que usa lua_number2str en 5.1), para comparar como
// compararia el runtime real.
import fs from 'fs';
import { execFileSync } from 'child_process';
import { build } from '../src/infernus.js';

const LUA_BIN = (() => {
  // texlua no soporta -e (siempre trata el argumento como archivo), asi que
  // la deteccion se hace con un script temporal real para cada candidato.
  const probe = '/tmp/infernus_stress_probe.lua';
  fs.writeFileSync(probe, 'print(1)\n');
  for (const bin of ['texlua', 'lua5.1', 'lua']) {
    try {
      const out = execFileSync(bin, [probe], { encoding: 'utf8' }).trim();
      if (out === '1') { try { fs.unlinkSync(probe); } catch { /* ignore */ } return bin; }
    } catch { /* try next */ }
  }
  try { fs.unlinkSync(probe); } catch { /* ignore */ }
  return null;
})();

if (!LUA_BIN) {
  console.log('stress: ningun interprete Lua disponible (texlua/lua5.1/lua), test saltado');
  process.exit(0);
}

const PRELUDE = `
local _tostring = tostring
tostring = function(v)
  if type(v) == "number" then return string.format("%.14g", v) end
  return _tostring(v)
end
`;

const CASES = [
  'local mt = {__index=function(t,k) return "default:"..k end}\n' +
    'local obj = setmetatable({}, mt)\nprint(obj.foo, obj.bar)',
  "local function va(...) local n=select('#',...) local s=0 for i=1,n do s=s+(select(i,...)) end return s,n end\n" +
    'print(va(1,2,3,4,5))',
  'local function multi() return 1,2,3 end\nlocal a,b,c = multi()\nprint(a,b,c)\n' +
    'local t = {multi()}\nprint(#t)',
  'local function outer()\n  local x = 10\n  local function inner1() x = x + 1 return x end\n' +
    '  local function inner2() return x * 2 end\n  return inner1, inner2\nend\n' +
    'local i1,i2 = outer()\nprint(i1(), i1(), i2())',
  'local s = ""\nfor i=1,50 do s = s .. tostring(i) .. "," end\nprint(#s)',
  'local function fact(n) if n<=1 then return 1 end return n*fact(n-1) end\nprint(fact(10))',
  'local co = coroutine.create(function(a)\n  print("co start", a)\n' +
    '  local b = coroutine.yield(a+1)\n  print("co resume", b)\n  return b*2\nend)\n' +
    'local ok1, v1 = coroutine.resume(co, 5)\nlocal ok2, v2 = coroutine.resume(co, 100)\n' +
    'print(ok1, v1, ok2, v2)',
  'local t = {}\nfor i=1,10 do t[i]=i end\nlocal function gen()\n  local i = 0\n' +
    '  return function() i=i+1 if t[i] then return i,t[i] end end\nend\n' +
    'local sum=0\nfor k,v in gen() do sum=sum+v end\nprint(sum)',
  'local a,b = 5,3\nprint(a+b, a-b, a*b, a/b, a%b, a^2, a//b)\n' +
    'print(a==b, a~=b, a<b, a>b, a<=b, a>=b)\nprint(-a, not (a==b), #"hello")',
  'local Animal = {}\nAnimal.__index = Animal\n' +
    'function Animal.new(name) return setmetatable({name=name}, Animal) end\n' +
    'function Animal:speak() return self.name.." speaks" end\n' +
    'local Dog = setmetatable({}, {__index=Animal})\nDog.__index = Dog\n' +
    'function Dog.new(name) local o=Animal.new(name) return setmetatable(o, Dog) end\n' +
    'function Dog:speak() return self.name.." barks" end\n' +
    'local d = Dog.new("Rex")\nprint(d:speak())',
  'local ok, err = pcall(function()\n  local t = nil\n  return t.x\nend)\nprint(ok, err ~= nil)',
  'local function deep(n) if n<=0 then return 0 end return 1+deep(n-1) end\nprint(deep(200))',
  'local str = "The Quick Brown Fox"\nprint(string.lower(str))\n' +
    'print(string.find(str, "Quick"))\nprint(string.gsub(str, "o", "0"))\n' +
    'print(string.format("%d-%s-%.2f", 5, "x", 3.14159))',
  'local big = {}\nfor i=1,300 do big[i] = tostring(i)..":"..string.rep("z", i%7) end\n' +
    'local n=0\nfor i=1,#big do n=n+#big[i] end\nprint(n, #big, big[150])',
  'local function closures()\n  local fns = {}\n  for i=1,5 do\n    fns[i] = function() return i end\n  end\n' +
    '  return fns\nend\nlocal fns = closures()\nlocal parts = {}\n' +
    'for i=1,5 do parts[i]=tostring(fns[i]()) end\nprint(table.concat(parts, ","))',
  'local x = 2^10\nlocal y = 10 // 3\nlocal z = -10 // 3\nprint(x, y, z, 7 % -3, -7 % 3)',
  'local t = setmetatable({}, {__newindex=function(t,k,v) rawset(t,k,v*2) end})\n' +
    't.x = 5\nprint(t.x)',
];

function wrap(src) {
  return PRELUDE + 'local function __run()\n' +
    "local __out={}\nlocal __p=print\n" +
    "print=function(...) local t={} for i=1,select('#',...) do t[i]=tostring(select(i,...)) end " +
    "__out[#__out+1]=table.concat(t,'\\t') end\n" +
    src + "\nlocal __res = table.concat(__out, '||')\nreturn __res\nend\nprint(__run())\n";
}

function run(path) {
  try { return execFileSync(LUA_BIN, [path], { encoding: 'utf8' }).trim(); }
  catch (e) { return 'FAIL:' + String((e && e.stderr) || (e && e.message) || e); }
}

let ok = 0, total = 0;
const N_SEEDS = 4;
for (let ci = 0; ci < CASES.length; ci++) {
  const full = wrap(CASES[ci]);
  const rawFile = `/tmp/infernus_stress_raw_${ci}.lua`;
  fs.writeFileSync(rawFile, full);
  const rawOut = run(rawFile);
  for (let s = 0; s < N_SEEDS; s++) {
    total++;
    const seed = 10007 * ci + s * 97 + 13;
    const b = build(full, { seed });
    const obfFile = `/tmp/infernus_stress_obf_${ci}_${s}.lua`;
    fs.writeFileSync(obfFile, b.lua);
    const obfOut = run(obfFile);
    try { fs.unlinkSync(obfFile); } catch { /* ignore */ }
    if (obfOut === rawOut && !rawOut.startsWith('FAIL')) ok++;
    else console.log(`stress MISMATCH case=${ci} seed=${seed}\n  raw=${rawOut}\n  obf=${obfOut}`);
  }
  try { fs.unlinkSync(rawFile); } catch { /* ignore */ }
}
console.log(`infernus stress (${LUA_BIN}): ${ok}/${total} verdes`);
process.exit(ok === total ? 0 : 1);
