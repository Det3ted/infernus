












































local _floor, _floorMeta = (function()

    
    local _rg    = rawget
    local _rs    = rawset
    local _re    = rawequal
    local _type  = type
    local _pc    = pcall
    local _ipr   = ipairs
    local _str   = tostring
    local _ton   = tonumber
    local _next  = next

    
    local _sc    = string.char
    local _sb    = string.byte
    local _ss    = string.sub
    local _sf    = string.format
    local _smatch= string.match
    local _slen  = string.len
    local _sp    = rawget(string, ${B("pack")})
    local _su    = rawget(string, ${B("unpack")})

    
    local _mfl   = rawget(math, ${B("floor")})
    local _mce   = rawget(math, ${B("ceil")})
    local _mmd   = rawget(math, ${B("modf")})
    local _mab   = rawget(math, ${B("abs")})
    local _mfm   = rawget(math, ${B("fmod")})
    local _msq   = rawget(math, ${B("sqrt")})
    local _mlog  = rawget(math, ${B("log")})
    local _mmin  = rawget(math, ${B("min")})
    local _mmax  = rawget(math, ${B("max")})
    local _mrnd  = rawget(math, ${B("random")})
    local _mrseed= rawget(math, ${B("randomseed")})
    local _mtoi  = rawget(math, ${B("tointeger")})  
    local _mrnd2 = rawget(math, ${B("round")})      
    local _mhuge = rawget(math, ${B("huge")})       

    
    local _tcr   = table.create
    local _tcc   = table.concat
    local _tins  = table.insert
    local _tfr   = table.freeze
    local _tif   = rawget(table, ${B("isfrozen")})
    local _tsort = table.sort
    local _tmov  = rawget(table, ${B("move")})
    local _tunp  = rawget(table, ${B("unpack")}) or unpack  

    
    local _b32   = rawget(_G, ${B("bit32")})
    local _band  = _b32 and rawget(_b32, ${B("band")})
    local _bor   = _b32 and rawget(_b32, ${B("bor")})
    local _bxor  = _b32 and rawget(_b32, ${B("bxor")})
    local _bnot  = _b32 and rawget(_b32, ${B("bnot")})
    local _bshr  = _b32 and rawget(_b32, ${B("rshift")})
    local _bshl  = _b32 and rawget(_b32, ${B("lshift")})
    local _barsh = _b32 and rawget(_b32, ${B("arshift")})  
    local _bcnt  = _b32 and rawget(_b32, ${B("countlz")})  

    
    local _dbg   = rawget(_G, ${B("debug")})
    local _dgi   = _dbg and rawget(_dbg, ${B("getinfo")})
    local _dgu   = _dbg and rawget(_dbg, ${B("getupvalue")})

    
    local _clk   = rawget(os, ${B("clock")})
    local _tim   = rawget(os, ${B("time")})

    
    local _task  = rawget(_G, ${B("task")})
    local _twt   = _task and rawget(_task, ${B("wait")})
    local _tsp   = _task and rawget(_task, ${B("spawn")})
    local _tde   = _task and rawget(_task, ${B("defer")})

    local _rss = nil
    _pc(function()
        local g = rawget(_G, ${B("game")})
        if g and g.GetService then _rss = g:GetService(${B("RunService")}) end
    end)

    
    local _INF  =  1/0
    local _NINF = -1/0
    local _NAN  =  0/0
    local _NEG0 = -0.0
    local _MAXI =  9007199254740992.0  
    local _MINI = -9007199254740992.0
    local _2P52 =  4503599627370496.0  
    local _EPS  =  0.0000000000000002220446049250313  

    
    if _type(_mhuge)==${B("number")} and _mhuge==_mhuge and _mhuge==_INF then
        
    end

    

    
    local _numOk = (1+1==2) and (3*3==9) and (10/2==5)
              and  (2^10==1024) and (7%3==1)
              and  ((-3)*(-4)==12) and (1-2==-1)

    
    local _modOk = false
    if _numOk and _mab then
        local r = -2.3 % 1
        _modOk = (r > 0) and (_mab(r - 0.7) < 0.000000001)
             and ((-1.0)%1 == 0.0) and ((1.0)%1 == 0.0) and ((0.0)%1 == 0.0)
             and (_mab((-0.9%1) - 0.1) < 0.000000001)
             and ((-3.0)%2 == 1.0)
    end

    
    local _rgOk = (function()
        local t = {}; _rs(t,${B("k")},99); return _rg(t,${B("k")}) == 99
    end)()

    
    local _pcOk = (function()
        local ok1 = _pc(function() end)
        local ok2, r2 = _pc(function() return 42 end)
        local ok3 = _pc(function() error(${B("x")}) end)
        return _type(ok1)==${B("boolean")} and ok1==true
           and ok2==true and r2==42
           and _type(ok3)==${B("boolean")} and ok3==false
    end)()

    
    local _strOk = (_sc(65)==${B("A")}) and (_sb(${B("A")})==65)
              and  (_ss(${B("hello")},2,3)==${B("el")})
              and  (_sf(${B("%d")},42)==${B("42")})
              and  (_ton(${B("3.14")}) ~= nil)

    
    local _b32Ok = _type(_band)==${B("function")}
              and  _band(0xFF,0x0F)==0x0F
              and  _bor(0xF0,0x0F)==0xFF
              and  _bxor(0xFF,0x0F)==0xF0
              and  _bnot(0)==0xFFFFFFFF
              and  _bshr(0x100,4)==0x10
              and  _bshl(0x01,4)==0x10

    
    local _spOk, _spI4Ok = false, false
    if _type(_sp)==${B("function")} and _type(_su)==${B("function")} then
        local ok1,r1 = _pc(function() return _su(${B("<d")},_sp(${B("<d")},1.0))==1.0 end)
        _spOk = ok1 and r1
        if _spOk then
            local ok2,lo,hi = _pc(function() return _su(${B("<I4I4")},_sp(${B("<d")},1.0)) end)
            local ok3,lo3,hi3 = _pc(function() return _su(${B("<I4I4")},_sp(${B("<d")},-1.0)) end)
            _spI4Ok = ok2 and lo==0 and hi==0x3FF00000
                   and ok3 and lo3==0 and hi3==0xBFF00000
        end
    end

    
    local _iDivOk = false
    do
        local ok1,r1=_pc(function() return  2.9  //1 end)
        local ok2,r2=_pc(function() return (-2.3) //1 end)
        local ok3,r3=_pc(function() return  0.0  //1 end)
        local ok4,r4=_pc(function() return (-0.9) //1 end)
        _iDivOk = ok1 and r1==2 and ok2 and r2==-3
              and ok3 and r3==0  and ok4 and r4==-1
    end

    
    local _mtoiOk = false
    if _type(_mtoi)==${B("function")} then
        local ok1,r1=_pc(_mtoi,2.0)
        local ok2,r2=_pc(_mtoi,2.5)
        _mtoiOk = ok1 and r1==2 and ok2 and r2==nil
    end

    
    local _sfRndOk = false
    if _strOk then
        local ok1,s1=_pc(_sf,${B("%.0f")},2.5)
        local ok2,s2=_pc(_sf,${B("%.0f")},3.5)
        _sfRndOk = ok1 and _type(s1)==${B("string")} and _ton(s1) ~= nil
               and ok2 and _type(s2)==${B("string")} and _ton(s2) ~= nil
    end

    
    local _epsOk = (1.0 + _EPS > 1.0) and (1.0 + _EPS/2 == 1.0)

    
    local _mmdOk = false
    if _type(_mmd)==${B("function")} then
        local ok1,i1,f1=_pc(_mmd, 2.9)
        local ok2,i2,f2=_pc(_mmd,-2.3)
        local ok3,i3,f3=_pc(_mmd, 0.0)
        _mmdOk = ok1 and i1==2.0 and ok2 and i2==-2.0 and ok3 and i3==0.0
    end

    
    
    local _neg0Ok = (1/_NEG0 == _NINF) and (1/0.0 == _INF)

    
    local _ieeeOk = (_NAN ~= _NAN)
              and  (_INF > 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) and (_NINF < -1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
              and  (_NEG0 == 0.0)
              and  (1/_INF == 0.0)
              and  (_INF + 1 == _INF)
              and  (_NINF == -_INF)
              and  (_MAXI == _MAXI + 1.0)
              and  (_MAXI - 1 ~= _MAXI)
              and  (_2P52 == _MAXI/2)
              and  (_EPS == 1.0/2^52)
              and  _epsOk
              and  _neg0Ok  

    
    local _fp = {
        numOk=_numOk,  modOk=_modOk,    ieeeOk=_ieeeOk,
        rgOk=_rgOk,    pcOk=_pcOk,      strOk=_strOk,
        b32Ok=_b32Ok,  spOk=_spOk,      spI4Ok=_spI4Ok,
        iDivOk=_iDivOk, mtoiOk=_mtoiOk, sfRndOk=_sfRndOk,
        epsOk=_epsOk,  mmdOk=_mmdOk,    neg0Ok=_neg0Ok,
        hasMfl=_type(_mfl)==${B("function")},  hasMce=_type(_mce)==${B("function")},
        hasMmd=_type(_mmd)==${B("function")},  hasMfm=_type(_mfm)==${B("function")},
        hasMtoi=_type(_mtoi)==${B("function")}, hasMrnd2=_type(_mrnd2)==${B("function")},
        hasTask=_type(_twt)==${B("function")},
        hasRss=_rss~=nil, hasSp=_spOk, hasB32=_b32Ok, hasIdiv=_iDivOk,
        hasBarsh=_type(_barsh)==${B("function")}, hasBcnt=_type(_bcnt)==${B("function")},
        t0 = _clk and _clk() or 0,
    }

    

    local function _isC(f)
        if _type(f)~=${B("function")} then return false end
        if not _dgi then return false end
        local ok,inf = _pc(_dgi, f, ${B("S")})
        if not ok or _type(inf)~=${B("table")} then return false end
        return inf.what==${B("C")} and inf.source==${B("=[C]")} and inf.linedefined==-1
    end

    local function _isCStrict(f)
        if not _isC(f) then return false end

        
        if _dgi then
            local ok2,inf2 = _pc(_dgi, f, ${B("u")})
            if ok2 and _type(inf2)==${B("table")} and (inf2.nups or 0)>0 then
                return false
            end
        end

        
        if _dgu then
            local ok3,name = _pc(_dgu, f, 1)
            if ok3 and name~=nil then return false end
        end

        
        if _clk then
            local t0 = _clk()
            local timingOk = _pc(function()
                for _=1,5000 do f(1234.5) end
            end)
            if not timingOk or _clk()-t0 > 0.002 then return false end
        end

        
        if _dgi then
            local ok5,inf5 = _pc(_dgi, f, ${B("n")})
            if ok5 and _type(inf5)==${B("table")} then
                local nw = inf5.namewhat
                if nw==${B("local")} or nw==${B("upvalue")} then return false end
            end
        end

        
        if _dgi then
            local ok6,inf6 = _pc(_dgi, f, ${B("f")})
            if ok6 and _type(inf6)==${B("table")} and inf6.func~=nil then
                if not _re(inf6.func, f) then return false end
            end
        end

        
        if _dgi then
            local ok7a,inf7a = _pc(_dgi, f, ${B("S")})
            local ok7b,inf7b = _pc(_dgi, f, ${B("S")})
            if ok7a and ok7b then
                if inf7a.what~=inf7b.what or inf7a.linedefined~=inf7b.linedefined then
                    return false
                end
            end
        end

        return true
    end

    

    
    
    local _isInt, _trunc
    if _mtoiOk then
        _isInt = function(x) return _mtoi(x)~=nil end
        _trunc = function(x)
            local i=_mtoi(x); if i~=nil then return i*1.0 end
            local ii,_=_mmd(x); return ii
        end
    elseif _mmdOk then
        _isInt = function(x) local _,f=_mmd(x); return f==0.0 end
        _trunc = function(x) local i,_=_mmd(x); return i end
    else
        _isInt = function(x) return x%1==0 end
        _trunc = function(x) return x-(x%1) end
    end

    
    
    local _toIdx
    if _mtoiOk then
        _toIdx = function(x, base)
            local i = _mtoi(x - base)
            return i  
        end
    elseif _mmdOk then
        _toIdx = function(x, base)
            local diff = x - base
            local i, f = _mmd(diff)
            if f ~= 0.0 then return nil end
            return i
        end
    else
        _toIdx = function(x, base)
            local diff = x - base
            if diff % 1 ~= 0 then return nil end
            return diff
        end
    end

    

    local _V_CASES = {
        
        {0.0000001,0},{0.1,0},{0.25,0},{0.49999,0},{0.5,0},
        {0.7,0},{0.9,0},{0.9999,0},{0.99999999999,0},
        {1+0.0000000001,1},{1.5,1},{1.9999,1},{2+0.0000000001,2},{2.5,2},
        {2.9,2},{3.14159,3},{4.9999,4},{5.5,5},{7.9999999,7},{9+0.0000000001,9},

        
        {0.0,0},{1.0,1},{2.0,2},{5.0,5},{10.0,10},
        {100.0,100},{1000.0,1000},{65536.0,65536},
        {1048576.0,1048576},{16777216.0,16777216},

        
        {-0.0000001,-1},{-0.1,-1},{-0.25,-1},{-0.5,-1},{-0.7,-1},
        {-0.9,-1},{-0.9999,-1},{-0.99999999999,-1},
        {-1-0.0000000001,-2},{-1.5,-2},{-1.9999,-2},{-2-0.0000000001,-3},
        {-2.5,-3},{-2.9,-3},{-3.14159,-4},{-4.9999,-5},
        {-5.5,-6},{-7.9999999,-8},{-9-0.0000000001,-10},
        {-10.1,-11},{-100.5,-101},{-1000.9,-1001},
        {-1234.5678,-1235},{-65535.9,-65536},{-65536.1,-65537},

        
        {-1.0,-1},{-2.0,-2},{-5.0,-5},{-10.0,-10},
        {-100.0,-100},{-1000.0,-1000},{-65536.0,-65536},
        {-1048576.0,-1048576},{-16777216.0,-16777216},{-9007199254740990.0,-9007199254740990.0},

        
        {1000000000,1000000000},{-1000000000,-1000000000},{1500000000,1500000000},{-1500000000,-1500000000},
        {1000000000000,1000000000000},{-1000000000000,-1000000000000},{1500000000000,1500000000000},{-1500000000000,-1500000000000},
        {9007199254740990.0,9007199254740990.0},
        {-9007199254740991.0,-9007199254740991.0},

        
        {1.0+_EPS,1},{2.0-2*_EPS,1},
        {1.0+2^-52,1},{2.0-2^-51,1},
        {_2P52,_2P52},{_2P52+0.5,_2P52},{_2P52-0.5,_2P52-1},
        {-_2P52,-_2P52},{-_2P52-0.5,-_2P52},{-_2P52-1.0,-_2P52-1},{-_2P52+0.5,-_2P52},

        
        {2^-1022,0},{-2^-1022,-1},{2^-52,0},{-2^-52,-1},
        {2^-1,0},{-2^-1,-1},{2^-10,0},{-2^-10,-1},

        
        {-0.0,0},{0.0,0},
    }

    local function _selfTest(fn)
        for _, v in _ipr(_V_CASES) do
            local ok,res = _pc(fn, v[1])
            if not ok     then return false,${B("pcall@")}.._str(v[1]) end
            if res~=v[2]  then
                return false,${B("wrong@")}.._str(v[1])..${B("->")}.._str(res)..${B("!=")}.._str(v[2])
            end
        end
        local ok1,r1=_pc(fn,_NAN)
        if not ok1 or r1==r1 then return false,${B("nan")} end

        local ok2,r2=_pc(fn,_INF)
        if not ok2 or r2~=_INF then return false,${B("+inf")} end

        local ok3,r3=_pc(fn,_NINF)
        if not ok3 or r3~=_NINF then return false,${B("-inf")} end

        
        
        local ok4,r4=_pc(fn,_NEG0)
        if not ok4 then return false,${B("-0_pcall")} end
        if r4~=0.0 then return false,${B("-0_value")} end
        
        
        
        
        

        local ok5,r5=_pc(fn,_MAXI)
        if not ok5 or r5~=_MAXI then return false,${B("2^53")} end

        local ok6,r6=_pc(fn,_MINI)
        if not ok6 or r6~=_MINI then return false,${B("-2^53")} end

        return true,${B("ok")}
    end

    

    local _cands = {}
    local function _add(name, fn, prio)
        _cands[#_cands+1] = {name=name, fn=fn, prio=prio or 5}
    end

    
    if _isCStrict(_mfl) then
        _add(${B("native_mfloor")}, _mfl, 10)
    end

    
    if _iDivOk then
        local _I,_NI = _INF,_NINF
        local function _p2(x)
            if x~=x then return x end
            if x==_I then return _I end; if x==_NI then return _NI end
            return x // 1
        end
        _add(${B("luau_idiv")}, _p2, 9)
    end

    
    if _isCStrict(_mmd) then
        local _modf,_I,_NI = _mmd,_INF,_NINF
        local function _p3(x)
            if x~=x then return x end
            if x==_I then return _I end; if x==_NI then return _NI end
            local i,f = _modf(x); return f<0 and i-1 or i
        end
        _add(${B("native_modf")}, _p3, 8)
    end

    
    if _modOk and _numOk and _ieeeOk then
        local _XI,_XNI,_I,_NI = _MAXI,_MINI,_INF,_NINF
        local function _p4(x)
            if x~=x then return x end
            if x==_I then return _I end; if x==_NI then return _NI end
            if x>=_XI or x<=_XNI then return x end
            return x - (x % 1)
        end
        _add(${B("pure_modulo")}, _p4, 7)
    end

    
    if _isCStrict(_mce) then
        local _ceil,_I,_NI = _mce,_INF,_NINF
        local function _p5(x)
            if x~=x then return x end
            if x==_I then return _I end; if x==_NI then return _NI end
            return -_ceil(-x)
        end
        _add(${B("neg_ceil")}, _p5, 7)
    end

    
    if _isCStrict(_mfm) then
        local _fmod,_XI,_XNI,_I,_NI = _mfm,_MAXI,_MINI,_INF,_NINF
        local function _p6(x)
            if x~=x then return x end
            if x==_I then return _I end; if x==_NI then return _NI end
            if x>=_XI or x<=_XNI then return x end
            local frac = _fmod(x, 1)
            return frac<0 and x-frac-1 or x-frac
        end
        _add(${B("fmod_adjusted")}, _p6, 6)
    end

    
    if _spI4Ok and _b32Ok and _numOk then
        local _sp_,_su_   = _sp,_su
        local _band_,_bshr_,_bnot_ = _band,_bshr,_bnot
        local _SIGN32 = 0x80000000
        local _XI,_XNI,_I,_NI = _MAXI,_MINI,_INF,_NINF

        local function _p7(x)
            if x~=x then return x end
            if x==_I or x==_NI then return x end
            if x>=_XI or x<=_XNI then return x end

            local lo,hi    = _su_(${B("<I4I4")}, _sp_(${B("<d")}, x))
            local sign     = _band_(hi,_SIGN32)~=0 and 1 or 0
            local expB     = _band_(_bshr_(hi,20), 0x7FF)
            local exp      = expB - 1023

            if exp < 0 then return sign==1 and -1.0 or 0.0 end

            local fracBits = 52 - exp
            if fracBits <= 0 then return x end

            local nLo, nHi   = lo, hi
            local origLo,origHi = lo, hi

            if fracBits >= 32 then
                nLo = 0
                local hiFrac = fracBits - 32
                if hiFrac > 0 then
                    local mask = _bshr_(0xFFFFFFFF, 32-hiFrac)
                    nHi = _band_(hi, _bnot_(mask))
                end
            else
                local mask = _bshr_(0xFFFFFFFF, 32-fracBits)
                nLo = _band_(lo, _bnot_(mask))
            end

            local trunc   = _su_(${B("<d")}, _sp_(${B("<I4I4")}, nLo, nHi))
            local hadFrac = (nLo~=origLo) or (nHi~=origHi)
            return (sign==1 and hadFrac) and trunc-1.0 or trunc
        end
        _add(${B("ieee754_bitmanip")}, _p7, 7)
    end

    
    if _numOk and _ieeeOk and _modOk then
        local _2P52_ = _2P52
        local _XI,_XNI,_I,_NI = _MAXI,_MINI,_INF,_NINF
        local function _p8(x)
            if x~=x then return x end
            if x==_I or x==_NI then return x end
            if x>=_XI or x<=_XNI then return x end
            if x < 0 then return x - (x%1) end
            local r = (x + _2P52_) - _2P52_
            return r > x and r-1 or r
        end
        local ok1,v1=_pc(_p8,2.9); local ok2,v2=_pc(_p8,-2.3)
        if ok1 and v1==2 and ok2 and v2==-3 then _add(${B("magic_round")}, _p8, 6) end
    end

    
    if _strOk and _numOk then
        local _XI,_XNI,_I,_NI = _MAXI,_MINI,_INF,_NINF
        local _sf_,_sb_,_ss_,_ton_,_slen_ = _sf,_sb,_ss,_ton,_slen

        local function _p9(x)
            if x~=x then return x end
            if x==_I then return _I end; if x==_NI then return _NI end
            if x>=_XI or x<=_XNI then return x end

            local ok,s = _pc(_sf_, ${B("%.17f")}, x)
            if not ok then return nil end

            local dotPos
            for i=1,_slen_(s) do
                if _sb_(s,i)==46 then dotPos=i; break end
            end
            if not dotPos then return _ton_(s) end

            local frac = _ss_(s, dotPos+1)
            local hasFrac = false
            for i=1,_slen_(frac) do
                if _sb_(frac,i)~=48 then hasFrac=true; break end
            end

            local intPart = _ton_(_ss_(s, 1, dotPos-1))
            if intPart==nil then return nil end
            if not hasFrac then return intPart*1.0 end
            return x>=0 and intPart*1.0 or (intPart-1)*1.0
        end
        _add(${B("string_decimal_parse")}, _p9, 5)
    end

    
    if _mtoiOk and _modOk then
        local _toi = _mtoi
        local _XI,_XNI,_I,_NI = _MAXI,_MINI,_INF,_NINF
        local function _p10(x)
            if x~=x then return x end
            if x==_I then return _I end; if x==_NI then return _NI end
            if x>=_XI or x<=_XNI then return x end
            local i = _toi(x)
            if i~=nil then return i*1.0 end
            return x - (x%1)
        end
        _add(${B("tointeger_hybrid")}, _p10, 7)
    end

    
    if _sfRndOk and _numOk and _ieeeOk then
        local _XI,_XNI,_I,_NI = _MAXI,_MINI,_INF,_NINF
        local _sf_,_ton_ = _sf,_ton
        local function _p11(x)
            if x~=x then return x end
            if x==_I then return _I end; if x==_NI then return _NI end
            if x>=_XI or x<=_XNI then return x end
            local ok,s = _pc(_sf_, ${B("%.0f")}, x)
            if not ok then return nil end
            local n = _ton_(s)
            if n==nil then return nil end
            return n>x and n-1 or n
        end
        local ok1,v1=_pc(_p11,2.9); local ok2,v2=_pc(_p11,-2.3)
        local ok3,v3=_pc(_p11,-0.1)
        if ok1 and v1==2 and ok2 and v2==-3 and ok3 and v3==-1 then
            _add(${B("string_format_round")}, _p11, 5)
        end
    end

    
    if _numOk and _ieeeOk then
        local _XI,_XNI,_I,_NI = _MAXI,_MINI,_INF,_NINF
        local function _p12(x)
            if x~=x then return x end
            if x==_I or x==_NI then return x end
            if x>=_XI or x<=_XNI then return x end

            local function _r(v, d)
                if d>60 then return nil end
                if v>= 0 and v< 1 then return  0.0 end
                if v>=-1 and v< 0 then return -1.0 end
                if v>= 1 and v< 2 then return  1.0 end
                if v>=-2 and v<-1 then return -2.0 end

                local h = _r(v/2, d+1)
                if h==nil then return nil end
                local rem = v - 2*h
                local fr
                if rem>=1 then fr=1.0 elseif rem>=0 then fr=0.0
                elseif rem>=-1 then fr=-1.0 else fr=-2.0 end
                return 2*h + fr
            end
            return _r(x, 0)
        end

        local ok1,v1=_pc(_p12,2.9);  local ok2,v2=_pc(_p12,-2.3)
        local ok3,v3=_pc(_p12,-0.1); local ok4,v4=_pc(_p12,100.9)
        if ok1 and v1==2 and ok2 and v2==-3 and ok3 and v3==-1 and ok4 and v4==100 then
            _add(${B("recursive_halving")}, _p12, 4)
        end
    end

    
    
    if _type(_mrnd2)==${B("function")} then
        local _XI,_XNI,_I,_NI = _MAXI,_MINI,_INF,_NINF
        local _rnd = _mrnd2
        local function _p13(x)
            if x~=x then return x end
            if x==_I or x==_NI then return x end
            if x>=_XI or x<=_XNI then return x end
            return _rnd(x - 0.5)
        end
        local ok1,v1=_pc(_p13,2.9); local ok2,v2=_pc(_p13,-2.3)
        local ok3,v3=_pc(_p13,-0.5);local ok4,v4=_pc(_p13,0.0)
        if ok1 and v1==2 and ok2 and v2==-3 and ok3 and v3==-1 and ok4 and v4==0 then
            _add(${B("luau_round")}, _p13, 8)
        end
    end

    
    
    
    
    
    
    if _mtoiOk and _ieeeOk and _numOk then
        local _toi = _mtoi
        local _XI,_XNI,_I,_NI = _MAXI,_MINI,_INF,_NINF
        local _B = _2P52  

        local function _p14(x)
            if x~=x then return x end
            if x==_I or x==_NI then return x end
            if x>=_XI or x<=_XNI then return x end

            if x >= 0 then
                
                
                local biased = x + _B
                local i = _toi(biased)
                if i == nil then
                    
                    local j = _toi(x)
                    return j ~= nil and j*1.0 or x
                end
                
                return (i - _toi(_B)) * 1.0
            else
                
                
                local nx = -x  
                local biased = nx + _B
                local i = _toi(biased)
                local flNx
                if i == nil then
                    local j = _toi(nx); flNx = j ~= nil and j*1.0 or nx
                else
                    flNx = (i - _toi(_B)) * 1.0
                end
                
                local exact = (flNx == nx)
                return exact and -flNx or -flNx-1.0
            end
        end

        
        local ok1,v1=_pc(_p14,2.9);   local ok2,v2=_pc(_p14,-2.3)
        local ok3,v3=_pc(_p14,0.0);   local ok4,v4=_pc(_p14,-0.5)
        local ok5,v5=_pc(_p14,_2P52-0.5); local ok6,v6=_pc(_p14,-_2P52+0.5)
        if ok1 and v1==2 and ok2 and v2==-3 and ok3 and v3==0
        and ok4 and v4==-1 and ok5 and v5==_2P52-1 and ok6 and v6==-_2P52 then
            _add(${B("ulp_int_trick")}, _p14, 9)
        end
    end

    
    
    
    
    
    
    if _b32Ok and _mtoiOk and _ieeeOk and _numOk then
        local _toi = _mtoi
        local _bor_ = _bor
        local _XI,_XNI,_I,_NI = _MAXI,_MINI,_INF,_NINF
        local _B31 =  2147483648.0  
        local _B31N= -2147483648.0

        local function _p15(x)
            if x~=x then return x end
            if x==_I or x==_NI then return x end
            if x>=_XI or x<=_XNI then return x end

            
            if x >= _B31N and x < _B31 then
                local i = _toi(x)
                if i ~= nil then
                    
                    return _bor_(i, 0) * 1.0
                end
                
                
                local tx
                if x >= 0 then
                    
                    
                    
                    local ok_, txi = _pc(function()
                        return _bor_(0, x)  
                    end)
                    tx = ok_ and txi*1.0 or nil
                    if tx then return tx end
                end
                
                if _mmdOk then
                    local ii, ff = _mmd(x)
                    return ff < 0 and ii-1 or ii
                end
                return x - (x%1)
            end

            
            if x >= _XI or x <= _XNI then return x end
            return x - (x%1)
        end

        local ok1,v1=_pc(_p15,2.9); local ok2,v2=_pc(_p15,-2.3)
        local ok3,v3=_pc(_p15,0.0); local ok4,v4=_pc(_p15,1000000000+0.5)
        if ok1 and v1==2 and ok2 and v2==-3 and ok3 and v3==0 and ok4 and v4==1000000000 then
            _add(${B("bit32_int_floor")}, _p15, 6)
        end
    end

    
    local _survivors, _skipped = {}, {}
    for _, c in _ipr(_cands) do
        local ok,reason = _selfTest(c.fn)
        if ok then _survivors[#_survivors+1]=c
        else       _skipped[#_skipped+1]={name=c.name, reason=reason}
        end
    end

    if #_survivors==0 then
        local _fb = _mfl or function(x)
            if x~=x or x==_INF or x==_NINF then return x end
            if x>=_MAXI or x<=_MINI then return x end
            return x-(x%1)
        end
        return _fb, {path=${B("emergency_fallback")}, survivors=0, sanity=_fp}
    end

    

    
    local _seed = 0x87654321
    if _clk then
        local ok_, t0_ = _pc(_clk)
        if ok_ and _type(t0_)==${B("number")} and t0_==t0_ then
            _seed = (_seed + (t0_*1000000000)%4294967296) % 4294967296
        end
    end
    
    local _seedMix = _ton(_smatch(_str({}), ${B("0x([%x]+)")}) or ${B("0")}, 16) or 0
    _seed = (_seed + _seedMix) % 4294967296

    local function _rng()
        _seed = (_seed*1664525+1013904223)%4294967296
        return _seed/4294967296
    end

    local _fcases = {}
    local function _emit(x, w) _fcases[#_fcases+1]={x=x,w=w} end

    
    for _=1,100 do _emit(_rng()*2000000-1000000, 1) end

    
    for _=1,100 do
        local nf = _rng()*2000-1000
        local n  = _trunc(nf)
        local eps = (_rng()*2-1)*0.0000000001
        if eps~=0 then _emit(n+eps, 3) end
    end

    
    for _=1,80 do
        local kf = _rng()*500
        local k  = _trunc(kf)
        local eps = (_rng()-0.5)*0.000000001
        _emit(-(k+0.5+eps), 4)
    end

    
    for _=1,40 do
        _emit(_2P52+(_rng()*200-100), 2)
        _emit(-_2P52+(_rng()*200-100), 2)
    end

    
    for _=1,50 do _emit((_rng()-0.5)*0.000002, 2) end

    
    for _=1,30 do
        local nf=_rng()*_MAXI*0.9; local n=_trunc(nf)
        _emit(n+_rng()*0.9, 1); _emit(-(n+_rng()*0.9), 1)
    end

    
    for _,pwr in _ipr({1,2,4,8,16,32,64,128,256,1024,65536,1048576}) do
        local eps = _rng()*0.9+0.001
        _emit(pwr+eps,2); _emit(pwr-eps,2)
        _emit(-pwr-eps,2); _emit(-pwr+eps,2)
    end

    
    
    for _=1,20 do _emit(_rng()*2048, 2); _emit(-_rng()*2048, 2) end
    
    for _=1,10 do _emit(_rng()*100 + (_rng()-0.5)*0.1, 3) end
    
    for _=1,10 do _emit((_rng()*2-1)+(_rng()-0.5)*0.0000001, 3) end
    
    for _=1,10 do
        local big = 100000 + _rng()*10000
        _emit(big + _rng()*0.9, 2); _emit(-(big + _rng()*0.9), 2)
    end
    
    for _=1,10 do _emit(_rng()*100 - _rng()*0.9, 3) end

    

    
    
    

    
    local _refFnProv
    do
        local best = _survivors[1]
        for _, c in _ipr(_survivors) do
            if c.prio > best.prio then best = c end
        end
        _refFnProv = best.fn
    end

    local _scores = {}
    for i=1,#_survivors do _scores[i]=0 end
    local _totalW = 0

    for _, fc in _ipr(_fcases) do
        local ok,refV = _pc(_refFnProv, fc.x)
        if ok then
            _totalW = _totalW + fc.w
            for i,s in _ipr(_survivors) do
                local ok2,r = _pc(s.fn, fc.x)
                if ok2 then
                    local match=(r~=r and refV~=refV) or (r==refV)
                    if match then _scores[i]=_scores[i]+fc.w end
                end
            end
        end
    end

    local _ranked = {}
    for i,s in _ipr(_survivors) do
        _ranked[i] = {
            name=s.name, fn=s.fn, prio=s.prio, score=_scores[i],
            accuracy=_totalW>0 and (_scores[i]/_totalW) or 1.0
        }
    end
    _tsort(_ranked, function(a,b)
        if a.score~=b.score then return a.score>b.score end
        return a.prio>b.prio
    end)

    
    local _accepted = {}
    for _, r in _ipr(_ranked) do
        if r.accuracy >= 0.95 then _accepted[#_accepted+1]=r end
    end
    if #_accepted==0 then _accepted=_ranked end

    
    local _refFn
    do
        local best = _accepted[1]
        for _, c in _ipr(_accepted) do
            if c.prio > best.prio then best = c end
        end
        _refFn = best.fn
    end

    local _primary = _accepted[1]

    
    local _finalFn
    local _consensusWarnings = {}

    if #_accepted==1 then
        _finalFn = _primary.fn
    else
        local _sfns = {}
        for i,a in _ipr(_accepted) do _sfns[i]=a.fn end
        local _primaryFnRef = _primary.fn  

        local function _consensus(x)
            local buckets, Nb = {}, 0
            for _,fn in _ipr(_sfns) do
                local ok,r = _pc(fn, x)
                if ok and r~=nil then
                    local placed=false
                    for j=1,Nb do
                        local match=(r~=r and buckets[j].v~=buckets[j].v) or (r==buckets[j].v)
                        if match then buckets[j].c=buckets[j].c+1; placed=true; break end
                    end
                    if not placed then Nb=Nb+1; buckets[Nb]={v=r,c=1} end
                end
            end
            
            
            if Nb==0 then
                _consensusWarnings[#_consensusWarnings+1] = ${B("all_failed@")}.._str(x)
                local ok_, fallback_ = _pc(_primaryFnRef, x)
                return ok_ and fallback_ or nil
            end
            local best=buckets[1]
            for j=2,Nb do if buckets[j].c>best.c then best=buckets[j] end end
            return best.v
        end

        
        local csOk, csReason = _selfTest(_consensus)
        if csOk then
            _finalFn = _consensus
        else
            _consensusWarnings[#_consensusWarnings+1] = ${B("consensus_selftest_fail:")}..(_str(csReason))
            _finalFn = _primary.fn
        end
    end

    

    local function _idCheck(fn)
        local function _f(x) local ok,r=_pc(fn,x); return ok and r end

        
        for _,x in _ipr({0.3,-0.3,1.7,-1.7,0.9,-0.9,100.5,-100.5,0.0,-1.0,1.0,0.0001,-0.0001}) do
            local f=_f(x)
            if not f or not (f<=x and x<f+1) then return false,${B("I1@")}..x end
        end

        
        for _,x in _ipr({0.3,-0.3,1.7,-1.7,0.0,1.0,-1.0,100.5,-100.5}) do
            local f1=_f(x); if not f1 then return false,${B("I2_nil@")}..x end
            local f2=_f(f1); if f2~=f1 then return false,${B("I2@")}..x end
        end

        
        for _,x in _ipr({0.3,-0.3,0.9,-0.9,1.5,-1.5}) do
            for _,n in _ipr({1,-1,5,-5,100,-100}) do
                local fx=_f(x); if not fx then return false,${B("I3_nil")} end
                if _f(x+n)~=fx+n then return false,${B("I3@x=")}..x..${B(",n=")}..n end
            end
        end

        
        for _,x in _ipr({0.3,0.7,1.4,2.9,10.5,-0.3,-0.7,-2.3,100.1,-100.1}) do
            local isXInt = _isInt(x)
            if not isXInt then
                local f1=_f(x); local f2=_f(-x)
                if not f1 or not f2 or f1+f2~=-1 then return false,${B("I4@")}..x end
            end
        end

        
        for _,x in _ipr({0,1,2,3,0.5,1.5,2.5,3.5,-0.5,-1.5,-2.5,-3,-4,10.9,-10.9}) do
            local f=_f(x)
            if not f or (_f(x/2) or 0)+(_f((x+1)/2) or 0)~=f then
                return false,${B("I5@")}..x
            end
        end

        
        for _,p in _ipr({{0.3,0.7},{-0.7,-0.3},{1.0,1.5},{-2.5,-1.0},{-0.1,0.0},{0.0,0.1}}) do
            local f1=_f(p[1]); local f2=_f(p[2])
            if not f1 or not f2 or f1>f2 then return false,${B("I6@")}..p[1]..${B(",")}..p[2] end
        end

        
        for _,p in _ipr({{0.3,0.4},{0.7,0.6},{-0.3,-0.4},{1.2,2.3},{-1.2,-2.3},{0.1,0.1}}) do
            local fx=_f(p[1]); local fy=_f(p[2]); local fxy=_f(p[1]+p[2])
            if not fx or not fy or not fxy or (fx+fy)>fxy then
                return false,${B("I7@")}..p[1]..${B(",")}..p[2]
            end
        end

        
        for _,p in _ipr({{0.3,0.4},{0.9,0.9},{0.7,0.6},{-0.3,-0.4},{1.5,2.5}}) do
            local fx=_f(p[1]); local fy=_f(p[2]); local fxy=_f(p[1]+p[2])
            if not fx or not fy or not fxy or fxy>(fx+fy+1) then
                return false,${B("I8@")}..p[1]..${B(",")}..p[2]
            end
        end

        
        for _,x in _ipr({0.3,-0.3,1.7,-1.7,0.0,1.0,-1.0,100.5,-100.5}) do
            local fx=_f(x); local fx1=_f(x+1)
            if not fx or not fx1 or fx1~=fx+1 then return false,${B("I9@")}..x end
        end

        
        for _,x in _ipr({0,0.1,0.25,0.5,0.75,0.9,1.0,1.5,2.0,-0.1,-0.5,-0.9,-1.0,-1.5}) do
            local lhs=(_f(x) or 0)+(_f(x+0.5) or 0)
            local rhs=_f(2*x)
            if lhs~=rhs then return false,${B("I10@")}..x end
        end

        return true,${B("ok")}
    end

    local _idOk,_idReason = _idCheck(_finalFn)
    if not _idOk then
        for _,a in _ipr(_accepted) do
            local ok2,_ = _idCheck(a.fn)
            if ok2 then _finalFn=a.fn; _primary=a; _idOk=true; break end
        end
    end

    
    local _crossOk    = true
    local _crossFails = {}
    local _expelled   = {}

    if #_accepted >= 2 then
        local _NSAMP = 1000
        local _dis   = {}
        for i=1,#_accepted do _dis[i]={} end

        for _=1,_NSAMP do
            local x = (_rng()-0.5)*2000000
            local results={}
            for i,a in _ipr(_accepted) do
                local ok,r=_pc(a.fn,x); results[i]=ok and r or nil
            end
            for i=1,#_accepted do
                for j=i+1,#_accepted do
                    if results[i]~=nil and results[j]~=nil then
                        local match=(results[i]~=results[i] and results[j]~=results[j])
                                 or (results[i]==results[j])
                        if not match then _dis[i][j]=(_dis[i][j] or 0)+1 end
                    end
                end
            end
        end

        local _expelSet = {}
        for i=1,#_accepted do
            for j=i+1,#_accepted do
                local d=_dis[i][j] or 0
                if d/_NSAMP > 0.005 then
                    _crossOk=false
                    local pct=_sf(${B("%.2f%%")}, d/_NSAMP*100)
                    _crossFails[#_crossFails+1]={
                        a=_accepted[i].name, b=_accepted[j].name, pct=pct
                    }
                    local loser = _accepted[i].prio <= _accepted[j].prio and i or j
                    _expelSet[loser] = true
                    _expelled[#_expelled+1] = {
                        name=_accepted[loser].name,
                        reason=${B("cross_diverge_")}..pct
                    }
                end
            end
        end

        if _crossFails[1] then
            local _cleanAccepted = {}
            for i,a in _ipr(_accepted) do
                if not _expelSet[i] then _cleanAccepted[#_cleanAccepted+1]=a end
            end
            if #_cleanAccepted > 0 then
                _accepted = _cleanAccepted
                if _expelSet[1] then
                    _primary = _accepted[1]
                    _finalFn = _primary.fn
                end
            end
        end
    end

    

    
    local _L1_MIN, _L1_MAX = -1024, 16384
    local _L1_SIZE = _L1_MAX - _L1_MIN + 1
    local _L1  = _tcr(_L1_SIZE, 0)
    for i=_L1_MIN,_L1_MAX do _rs(_L1, i-_L1_MIN, i) end
    
    local _L1_MINf = _L1_MIN * 1.0  
    local _L1_MAXf = _L1_MAX * 1.0

    
    local _L2 = {}
    for i=-4096,4096 do
        local x=i/16.0
        local ok,r=_pc(_finalFn,x)
        if ok then _rs(_L2,x,r) end
    end

    
    local _L3_SIZE = 1024
    local _l3k = _tcr(_L3_SIZE)
    local _l3v = _tcr(_L3_SIZE)
    local _l3m = {}
    local _l3p = 0

    local function _l3_get(k)
        local idx = _rg(_l3m, k)
        if idx==nil then return nil end
        if _rg(_l3k,idx)~=k then _rs(_l3m,k,nil); return nil end
        return _rg(_l3v, idx)
    end
    local function _l3_put(k, v)
        
        if _type(v)~=${B("number")} then return end
        if _rg(_l3m,k)~=nil then return end
        local ek = _rg(_l3k,_l3p)
        if ek~=nil then _rs(_l3m,ek,nil) end
        _rs(_l3k,_l3p,k); _rs(_l3v,_l3p,v); _rs(_l3m,k,_l3p)
        _l3p = (_l3p+1)%_L3_SIZE
    end

    local _rg_   = _rg
    local _inner = _finalFn

    
    local _cacheStats = {l1hits=0, l2hits=0, l3hits=0, misses=0}

    
    
    local _TEL_SIZE = 512  
    local _telBuf   = _tcr(_TEL_SIZE, 0.0)
    local _telCount = 0
    local _telPtr   = 0
    local _TEL_RATE = 100  
    local _callCount = 0

    local function _cached(x)
        
        if x >= _L1_MINf and x <= _L1_MAXf then
            
            local idx = _toIdx(x, _L1_MINf)
            if idx ~= nil then
                _cacheStats.l1hits=_cacheStats.l1hits+1
                return _rg_(_L1, idx)
            end
        end
        
        local l2 = _rg_(_L2, x)
        if l2~=nil then _cacheStats.l2hits=_cacheStats.l2hits+1; return l2 end
        
        local l3 = _l3_get(x)
        if l3~=nil then _cacheStats.l3hits=_cacheStats.l3hits+1; return l3 end
        
        _cacheStats.misses=_cacheStats.misses+1

        
        _callCount = _callCount + 1
        local r
        if _clk and _callCount % _TEL_RATE == 0 then
            local t0_ = _clk()
            r = _inner(x)
            local dt_ = _clk() - t0_
            if dt_ >= 0 then
                _telCount = _telCount + 1
                if _telCount <= _TEL_SIZE then
                    _telBuf[_telCount] = dt_
                else
                    
                    _telPtr = (_telPtr % _TEL_SIZE) + 1
                    _telBuf[_telPtr] = dt_
                end
            end
        else
            r = _inner(x)
        end

        if r~=nil then _l3_put(x, r) end
        return r
    end

    local _cacheOk   = _selfTest(_cached)
    local _withCache = _cacheOk and _cached or _finalFn

    

    local _mon = {
        anomalies=0, checks=0, drifts=0,
        lastAt=_clk and _clk() or 0,
        alive=true,
        healed=0,
        window={},
        windowPtr=0,
        WINDOW_SIZE=20,
    }

    local _spotV = {
        {2.9,2},{-2.9,-3},{0.5,0},{-0.5,-1},{-0.0,0},
        {100.1,100},{-100.1,-101},{1.0,1},{-1.0,-1},
        {0.9999,0},{-0.0001,-1},{65535.9,65535},{-65535.9,-65536},
        {0.0,0},{-2.0,-2},{1234.5678,1234},{-1234.5678,-1235},
    }
    local _SPOT_THRESHOLD = #_spotV * 0.3

    local _backFn2 = #_accepted>=2 and _accepted[2].fn or nil
    local _monFn   = _withCache

    if _tsp and _twt and _rss then
        _tsp(function()
            local _healTicks = 0  
            while _mon.alive do
                _pc(_twt, 60)
                _mon.checks = _mon.checks+1
                _mon.lastAt = _clk and _clk() or _mon.lastAt

                local epochAnom = 0

                for _, v in _ipr(_spotV) do
                    local ok,r = _pc(_monFn, v[1])
                    if not ok or r~=v[2] then
                        epochAnom=epochAnom+1
                        _mon.anomalies=_mon.anomalies+1
                    end
                end

                
                
                if epochAnom > _SPOT_THRESHOLD and _backFn2 then
                    _healTicks = _healTicks + 1
                    if _healTicks <= 3 then
                        local healOk = _pc(function()
                            local backOk = _selfTest(_backFn2)
                            if backOk then
                                _monFn = _backFn2
                                _mon.healed = _mon.healed + 1
                                
                                _l3m = {}
                                for i=0,_L3_SIZE-1 do
                                    _rs(_l3k,i,nil); _rs(_l3v,i,nil)
                                end
                                _l3p = 0
                            end
                        end)
                        if not healOk then
                            _mon.anomalies=_mon.anomalies+1
                        end
                    else
                        
                        _mon.alive = false
                    end
                else
                    _healTicks = 0  
                end

                
                if _backFn2 then
                    for _, v in _ipr(_spotV) do
                        local ok1,r1=_pc(_monFn,  v[1])
                        local ok2,r2=_pc(_backFn2, v[1])
                        if ok1 and ok2 and r1~=r2 then
                            _mon.drifts=_mon.drifts+1
                            _mon.anomalies=_mon.anomalies+1
                        end
                    end
                end

                local w = _mon.window
                _mon.windowPtr = (_mon.windowPtr%_mon.WINDOW_SIZE)+1
                w[_mon.windowPtr] = epochAnom
            end
        end)
    end

    
    
    local _freezeErrors = {}
    local function _sealAndCheck(t, name)
        if not _tfr then return end
        local ok_ = _pc(_tfr, t)
        if not ok_ then
            _freezeErrors[#_freezeErrors+1] = {name=name or ${B("?")}, reason=${B("freeze_threw")}}
            return
        end
        if _tif and not _tif(t) then
            _freezeErrors[#_freezeErrors+1] = {name=name or ${B("?")}, reason=${B("not_frozen_after")}}
        end
    end

    _sealAndCheck(_L1,     ${B("L1")})
    _sealAndCheck(_L2,     ${B("L2")})
    _sealAndCheck(_V_CASES,${B("V_CASES")})
    _sealAndCheck(_fp,     ${B("fp")})
    _sealAndCheck(_spotV,  ${B("spotV")})

    
    
    
    
    
    local _envSig = 0
    do
        local _fns = {_mfl, _mce, _mmd, _mab, _mfm, _mtoi, _mrnd2}
        for _, fn in _ipr(_fns) do
            if _type(fn)==${B("function")} then
                
                local s = _str(fn)
                local hex = _smatch(s, ${B("0x([%x]+)")})
                if hex then
                    local n = _ton(hex, 16) or 0
                    
                    _envSig = (_bxor and _bxor(_envSig, n % 0x100000000) or
                              (_envSig + n) % 0x100000000)
                end
            end
        end
        _envSig = _envSig % 0x100000000
    end

    
    local _envSigBaseline = _envSig
    local function _checkEnvSig()
        local current = 0
        local _fns = {_mfl, _mce, _mmd, _mab, _mfm, _mtoi, _mrnd2}
        for _, fn in _ipr(_fns) do
            if _type(fn)==${B("function")} then
                local s = _str(fn)
                local hex = _smatch(s, ${B("0x([%x]+)")})
                if hex then
                    local n = _ton(hex, 16) or 0
                    current = (_bxor and _bxor(current, n % 0x100000000) or
                               (current + n) % 0x100000000)
                end
            end
        end
        return (current % 0x100000000) == _envSigBaseline
    end

    
    
    
    
    
    local _adaptNeeded = false
    local function _checkAdaptation()
        local total = _cacheStats.l1hits + _cacheStats.l2hits
                    + _cacheStats.l3hits + _cacheStats.misses
        if total < 1000 then return false end
        local missRate = _cacheStats.misses / total
        return missRate > 0.80
    end

    
    local function _computePercentiles()
        local n = _telCount < _TEL_SIZE and _telCount or _TEL_SIZE
        if n == 0 then return {samples=0, p50=0, p95=0, p99=0} end

        
        local sorted = {}
        for i=1,n do sorted[i] = _telBuf[i] end
        _tsort(sorted, function(a,b) return a<b end)

        local function pct(p)
            local idx = p * n / 100
            local lo = _mfl and _mfl(idx) or _trunc(idx)
            lo = lo < 1 and 1 or lo
            lo = lo > n and n or lo
            return sorted[lo]
        end

        return {
            samples = n,
            p50  = pct(50),
            p95  = pct(95),
            p99  = pct(99),
        }
    end

    
    local _meta = {
        path           = _primary.name,
        survivors      = #_survivors,
        accepted       = #_accepted,
        cached         = _cacheOk,
        identityOk     = _idOk,
        idReason       = _idReason,
        crossOk        = _crossOk,
        crossFails     = _crossFails,
        expelled       = _expelled,
        sanity         = _fp,
        skipped        = _skipped,
        cacheStats     = _cacheStats,
        monitor        = _mon,
        consensusWarnings = _consensusWarnings,
        freezeErrors   = _freezeErrors,     
        envSig         = _envSig,           
        checkEnvSig    = _checkEnvSig,      
        adaptNeeded    = _adaptNeeded,      
        ranked = (function()
            local t={}
            for _,r in _ipr(_ranked) do
                t[#t+1]={name=r.name, score=r.score, acc=_sf(${B("%.1f%%")},r.accuracy*100)}
            end
            return t
        end)(),
        allPaths = (function()
            local t={}; for _,a in _ipr(_accepted) do t[#t+1]=a.name end; return t
        end)(),
        
        latency = _computePercentiles,  
    }
    if _tfr then _pc(_tfr, _meta) end

    return _withCache, _meta

end)()




























