local a, b = 7, 2
assert(a // b == 3, 'f1')
assert(-7 // 2 == -4, 'f2')
assert(7 // -2 == -4, 'f3')
assert(7.5 // 2 == 3.0, 'f4')
assert(-1 % 5 == 4, 'f5')
assert(5 % -3 == -1, 'f6')
assert(0 % 5 == 0, 'f7')
assert((0/0) ~= (0/0), 'f8')
assert(1/0 == math.huge, 'f9')
assert(-1/0 == -math.huge, 'f10')
assert(2^10 == 1024, 'f11')
assert(-(-5) == 5, 'f12')
local x = 10
x //= 3
assert(x == 3, 'f13')
x %= 2
assert(x == 1, 'f14')
local y = 5
y += 2; y -= 1; y *= 3; y /= 2; y ^= 2
assert(y == 81, 'f15')
local s = 'a'
s ..= 'b'
assert(s == 'ab', 'f16')
local p, q = 12, 10
assert(math.huge % 1 ~= math.huge % 1, 'f23')
local nn
local function f23b() end
local ok = pcall(function() local r = f23b() % 10 end)
assert(not ok, 'f24')
print('t01 OK')
