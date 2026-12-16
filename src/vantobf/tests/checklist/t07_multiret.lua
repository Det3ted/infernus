local function swap(a, b) return b, a end
local x, y = swap(1, 2)
assert(x == 2 and y == 1, 'm1')
local a = swap(1, 2)
assert(a == 2, 'm2')
local p, q, r = swap(1, 2)
assert(p == 2 and q == 1 and r == nil, 'm3')
local t1 = { swap(1, 2) }
assert(#t1 == 2 and t1[1] == 2 and t1[2] == 1, 'm4')
local t2 = { swap(1, 2), 99 }
assert(#t2 == 2 and t2[1] == 2 and t2[2] == 99, 'm5')
local t3 = { 99, swap(1, 2) }
assert(#t3 == 3 and t3[1] == 99 and t3[2] == 2 and t3[3] == 1, 'm6')
local function g() return 1, 2, 3 end
local t4 = { g(), 99 }
assert(#t4 == 2 and t4[1] == 1 and t4[2] == 99, 'm7')
local ok, ra, rb = pcall(swap, 1, 2)
assert(ok == true and ra == 2 and rb == 1, 'm8')
assert(select('#', g()) == 3, 'm9')
assert((select(2, g())) == 2, 'm10')
local function chain() return g() end
assert(select('#', chain()) == 3, 'm11')
print(swap(1, 2), 99)
local function pick() return g(), 10 end
local pv, qv = pick()
assert(pv == 1 and qv == 10, 'm12')
print('t07 OK')
