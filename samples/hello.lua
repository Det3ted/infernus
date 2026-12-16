-- hello.lua: ejemplo minimo para Infernus
local function greet(name)
  return "Hola, " .. name .. "!"
end
print(greet("mundo"))
for i = 1, 3 do
  print(i, greet("iteracion " .. i))
end
