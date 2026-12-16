local Obj = {}
Obj.__index = Obj
function Obj.new(v) return setmetatable({ v = v }, Obj) end
function Obj:get() return self.v end
function Obj:add(k) self.v = self.v + k; return self end
local o = Obj.new(10)
assert(o:get() == 10, 'me1')
assert(o:add(5):get() == 15, 'me2')
local localGet = o.get
assert(localGet(o) == 15, 'me3')
local tbl = { x = 1 }
function tbl:inc() self.x = self.x + 1 end
tbl:inc(); tbl:inc()
assert(tbl.x == 3, 'me4')
local mt = setmetatable({}, { __index = function(t, k) return function(s, ...) return k, ... end end })
local a, b = mt:foo(1, 2)
assert(a == 'foo' and b == 1, 'me5')
local base = { hi = function(self) return 'base' end }
local child = setmetatable({}, { __index = base })
function child:hi() return 'child/' .. base.hi(self) end
assert(child:hi() == 'child/base', 'me6')
local varargsM = {}
function varargsM:count(...) return select('#', ...) end
assert(varargsM:count(1, 2, 3) == 3, 'me7')
print('t11 OK')
