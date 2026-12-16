local acc = {}
for i = 1, 10 do
  if i == 5 then break end
  acc[#acc+1] = i
end
assert(#acc == 4 and acc[4] == 4, 'c1')
local odds = {}
for i = 1, 10 do
  if i % 2 == 0 then continue end
  odds[#odds+1] = i
end
assert(#odds == 5 and odds[5] == 9, 'c2')
local function f()
  if true then return 1 end
  return 2
end
assert(f() == 1, 'c3')
local gi = 0
repeat
  local x = gi * 3
  gi = gi + 1
until x > 4
assert(gi == 3, 'c4')
local floats = 0
for i = 0, 1, 0.25 do floats = floats + 1 end
assert(floats == 5, 'c5')
local tt = {q=1, w=2}
local ks = 0
for k, v in pairs(tt) do ks = ks + v end
assert(ks == 3, 'c6')
for k, v in next, tt do ks = ks + 1 end
assert(ks == 5, 'c7')
do
  local done = false
  repeat
    if done then break end
    ks = ks + 0
    done = true
  until true
end
assert(ks == 5, 'c7b')
local nested = 0
for i = 1, 3 do
  for j = 1, 3 do
    if j == 2 then break end
    nested = nested + 1
  end
end
assert(nested == 3, 'c9')
local wi = 0
while true do
  wi = wi + 1
  if wi > 3 then break end
end
assert(wi == 4, 'c10')
local function loop()
  for i = 1, 3 do
    if i == 2 then continue end
    if i == 3 then break end
  end
  return 'done'
end
assert(loop() == 'done', 'c11')
local cnt2 = 0
repeat cnt2 = cnt2 + 1 until true
assert(cnt2 == 1, 'c12')
print('t06 OK')
