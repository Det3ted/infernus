-- GUI basica de prueba para el ofuscador
local Players = game:GetService("Players")
local lp = Players.LocalPlayer
local pg = lp:WaitForChild("PlayerGui")

local gui = Instance.new("ScreenGui")
gui.Name = "InfernusGui"
gui.ResetOnSpawn = false
gui.ZIndexBehavior = Enum.ZIndexBehavior.Sibling
gui.Parent = pg

local frame = Instance.new("Frame")
frame.Size = UDim2.new(0, 240, 0, 140)
frame.Position = UDim2.new(0.5, -120, 0.5, -70)
frame.BackgroundColor3 = Color3.fromRGB(18, 18, 24)
frame.BorderSizePixel = 0
frame.Active = true
frame.Draggable = true
frame.Parent = gui

local corner = Instance.new("UICorner")
corner.CornerRadius = UDim.new(0, 10)
corner.Parent = frame

local titulo = Instance.new("TextLabel")
titulo.Size = UDim2.new(1, 0, 0, 34)
titulo.BackgroundTransparency = 1
titulo.Text = "Infernus"
titulo.TextColor3 = Color3.fromRGB(120, 200, 255)
titulo.TextSize = 18
titulo.Font = Enum.Font.GothamBold
titulo.Parent = frame

local abierto = true

local boton = Instance.new("TextButton")
boton.Size = UDim2.new(0, 120, 0, 32)
boton.Position = UDim2.new(0.5, -60, 0, 60)
boton.BackgroundColor3 = Color3.fromRGB(60, 120, 255)
boton.Text = "Ocultar"
boton.TextColor3 = Color3.fromRGB(255, 255, 255)
boton.TextSize = 14
boton.Font = Enum.Font.Gotham
boton.BorderSizePixel = 0
boton.Parent = frame

local btnCorner = Instance.new("UICorner")
btnCorner.CornerRadius = UDim.new(0, 8)
btnCorner.Parent = boton

boton.MouseButton1Click:Connect(function()
	abierto = not abierto
	frame.Visible = abierto
	boton.Text = abierto and "Ocultar" or "Mostrar"
end)

print("gui lista")
