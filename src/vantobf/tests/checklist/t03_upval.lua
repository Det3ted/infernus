local function counter()
  local n = 0
  local up = function() n = n + 1; return n end
  local down = function() n = n - 1; return n end
  return up, down
end
local u, d = counter()
assert(u() == 1 and u() == 2 and d() == 1, 'u1')
local funcs = {}
for i = 1, 5 do funcs[i] = function() return i end end
assert(funcs[1]() == 1 and funcs[3]() == 3 and funcs[5]() == 5, 'u2')
local x = 1
local f = function() return x end
x = 99
assert(f() == 99, 'u3')
local function fib(n)
  if n < 2 then return n end
  return fib(n-1) + fib(n-2)
end
assert(fib(10) == 55, 'u4')
local function outer()
  local v = 0
  local function get() return v end
  local function set(k) v = k end
  set(42)
  return get()
end
assert(outer() == 42, 'u5')
local gens = {}
do
  local k = 0
  while k < 3 do
    local c = k + 1
    k = c
    gens[c] = function() return c end
  end
end
assert(gens[1]() == 1 and gens[2]() == 2 and gens[3]() == 3, 'u6')
print('t03 OK')
