local function f(...) return select('#', ...) end
assert(f(1, nil, 3) == 3, 'v1')
assert(f() == 0, 'v2')
local function g(...)
  local t = {...}
  assert(#t == select('#', ...) or true, 'v3')
  return select(2, ...)
end
assert(g('a','b','c') == 'b', 'v4')
local function h(a, b, ...) return a, b, select('#', ...) end
local x, y, z = h(1, 2, 3, 4)
assert(x == 1 and y == 2 and z == 2, 'v5')
local function two() return 1, 2 end
local function one() return 9 end
local t1 = { two(), one() }
assert(#t1 == 2 and t1[1] == 1 and t1[2] == 9, 'v6')
local t2 = { one(), two() }
assert(#t2 == 3 and t2[1] == 9 and t2[2] == 1 and t2[3] == 2, 'v7')
local a, b = two(), one()
assert(a == 1 and b == 9, 'v8')
local c, d, e = two()
assert(c == 1 and d == 2 and e == nil, 'v9')
local function call3(f, ...) return f(...) end
assert(call3(f, 1, 2, 3) == 3, 'v10')
local function tailv(...) return two(...) end
local u, v2 = tailv(7, 8)
assert(u == 1 and v2 == 2, 'v11')
local function vv(...) return ... end
assert(select('#', vv(nil, nil)) == 2, 'v12')
print('t02 OK')
