local p, q = 12, 10
assert((p & q) == 8, 'w1')
assert((p | q) == 14, 'w2')
assert((p ~ q) == 6, 'w3')
assert((~0) == -1, 'w4')
assert((1 << 4) == 16, 'w5')
assert((32 >> 2) == 8, 'w6')
local x = 12
x &= 10
assert(x == 8, 'w7')
local y = 12
y |= 10
assert(y == 14, 'w8')
local z = 12
z ~= 10
assert(z == 6, 'w9')
local s1 = 1
s1 <<= 4
assert(s1 == 16, 'w10')
local s2 = 32
s2 >>= 2
assert(s2 == 8, 'w11')
print('t01b OK')
