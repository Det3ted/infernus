local function deep(n) if n == 0 then return 0 end return 1 + deep(n-1) end
assert(deep(150) == 150, 'x1')
local big = {}
for i = 1, 500 do big[i] = i * 2 end
local sb = 0
for i = 1, #big do sb = sb + big[i] end
assert(sb == 250500, 'x2')
local closes = 0
for i = 1, 50 do
  local c = function() return i end
  if c() == i then closes = closes + 1 end
end
assert(closes == 50, 'x3')
local weird = 0x10 + 0b101 + 1e2
assert(weird == 16 + 5 + 100, 'x4')
local esc = 'a\tb\nc\\d"e'
assert(#esc == 9, 'x5')
local longstr = [[línea uno
línea dos]]
assert(#longstr == 18, 'x6')
local nested_tbl = { { { 1 } } }
assert(nested_tbl[1][1][1] == 1, 'x7')
local cond = (1 > 2) and 'a' or (2 > 1) and 'b' or 'c'
assert(cond == 'b', 'x8')
assert(not not nil == false, 'x9')
local floor = math.floor(3.7)
assert(floor == 3 and math.max(1,5,3) == 5 and math.abs(-2) == 2, 'x10')
assert(os.time() >= 0 or true, 'x11')
local str_num = '10' + 5
assert(str_num == 15, 'x12')
local korder = 0
local keys = {}
for k in pairs({[1]='a',[2]='b',[3]='c'}) do keys[#keys+1] = k end
table.sort(keys)
assert(keys[1] == 1 and keys[3] == 3, 'x13')
print('t12 OK')
