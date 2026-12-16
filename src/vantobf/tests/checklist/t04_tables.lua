local xf = 3
local t = { 1, 2, x = xf, [10] = 4, 5 }
assert(t[1] == 1 and t[2] == 2 and t[3] == 5 and t.x == 3 and t[10] == 4, 'tb1')
local function three() return 1, 2, 3 end
local tl = { three(), 99 }
assert(#tl == 2 and tl[1] == 1 and tl[2] == 99, 'tb2')
local tf = { three() }
assert(#tf == 3, 'tb3')
local A = { foo = 1 }
local B = setmetatable({}, { __index = A })
local C = setmetatable({}, { __index = B })
assert(C.foo == 1, 'tb4')
local n = 0
local D = setmetatable({}, { __newindex = function(tbl, k, v) n = n + v; rawset(tbl, k, v * 2) end })
D.x = 5
assert(n == 5 and rawget(D, 'x') == 10, 'tb5')
local E = { 1, nil, 3 }
local len = #E
assert(len == 1 or len == 3, 'tb6')
rawset(E, 2, 2)
assert(#E == 3, 'tb7')
local F = setmetatable({ name = 'Ana' }, { __index = { greet = function(self) return 'hi ' .. self.name end } })
assert(F:greet() == 'hi Ana', 'tb8')
local G = setmetatable({}, { __index = function(tbl, k) return k .. '!' end })
assert(G.hello == 'hello!', 'tb9')
assert(next({}) == nil, 'tb10')
local cnt = 0
for _ in pairs({a=1,b=2,c=3}) do cnt = cnt + 1 end
assert(cnt == 3, 'tb11')
local arr = {10,20,30}
local s = 0
for i, v in ipairs(arr) do s = s + v end
assert(s == 60, 'tb12')
assert(table.concat({'a','b','c'}, '-') == 'a-b-c', 'tb13')
table.insert(arr, 40)
assert(#arr == 4 and arr[4] == 40, 'tb14')
assert(table.remove(arr) == 40, 'tb15')
local tt = table.unpack({1,2,3})
assert(tt == 1, 'tb16')
print('t04 OK')
