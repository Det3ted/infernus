-- stub minimo de Roblox para correr el output ofuscado en luau CLI
local creadas = 0
local function EventObj() return { Connect = function() return { Disconnect = function() end } end } end
local clickEvents = { MouseButton1Click = true, MouseButton1Down = true, MouseButton2Click = true, Touched = true }
local Object = {}
Object.__index = function(_, k)
	if clickEvents[k] then return EventObj() end
	return nil
end
Instance = { new = function(class) creadas = creadas + 1; return setmetatable({}, Object) end }
UDim2 = { new = function(a, b, c, d) return { a = a, b = b, c = c, d = d } end }
UDim = { new = function(s, o) return { s = s, o = o } end }
Color3 = { fromRGB = function(r, g, b) return { r = r, g = g, b = b } end }
Enum = setmetatable({}, { __index = function(_, k)
	return setmetatable({}, { __index = function(_, n) return k .. "." .. n end })
end })
local Players = { LocalPlayer = { WaitForChild = function(_, name) return {} end } }
game = { GetService = function(_, name) if name == "Players" then return Players end return {} end }
print("stub listo")
