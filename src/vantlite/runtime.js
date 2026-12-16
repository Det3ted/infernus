// VantLite runtime: the Lua-side register machine. The image format is the
// compact variable-arity record container from pack.encode (magic VLR3 in the
// no-layout mode): pooled constants, per-build opcode map, explicit
// source/destination registers. The interpreter keeps a frame-local top
// pointer so open calls and varargs spill exactly like the compiler planned.
// Errors propagate untouched (objects and levels preserved); yields propagate
// naturally because every frame is a real Lua closure.
const ARITY = {
  K: 2, NIL: 1, BOOL: 2, MOVE: 2, GLOBAL: 2, SETGLOBAL: 2, UP: 2, VALUEUP: 2,
  SETUP: 2, CELLGET: 2, CELLSET: 2, NEW: 1, BOX: 1, INDEX: 3, STORE: 3, LIST: 4,
  LISTOPEN: 5, METHOD: 3, ADD: 3, SUB: 3, MUL: 3, DIV: 3, MOD: 3, POW: 3,
  IDIV: 3, CONCAT: 3, EQ: 3, LT: 3, LE: 3, GT: 3, GE: 3, NEG: 2, NOT: 2,
  LEN: 2, JUMP: 1, FALSE: 2, TRUE: 2, CALL: 3, CALLOPEN: 4, CALL0: 2,
  CALL1: 2, CALL2: 2, CALL3: 2, CALL4: 2, RETURN: 2, RETURNOPEN: 3,
  RETURN0: 1, RETURN1: 1, RETURN2: 1, TAIL: 2, TAIL0: 1, TAIL1: 1, TAIL2: 1,
  TAILOPEN: 3, CLOSURE: 2, VARARG: 2, FOR: 4, NEXTFOR: 3, ITERPREP: 1,
  ITER: 4,
};

import cipher from './cipher.js';

export function runtime(opcodes, natives = [], strs = null, rng = null) {
  if (!strs) throw new Error('VantLite: runtime strings required (anti-leak)');
  const ar = Object.entries(opcodes)
    .map(([name, op]) => `[${op}]=${ARITY[name]}`)
    .join(',');
  const H = [['K', 'R[a]=P.consts[b]\n      pc=pc+1']];
  const br = (name, body) => { H.push([name, body]); return ''; };
  // CFF estilo Prometheus: el dispatch es una maquina de estados con ids de
  // estado por build (transformacion modular T(x)=(a*x+b)%16384, invertible),
  // bloques barajados y repartidos en 3 rondas. Nunca una cadena if/elseif
  // plana legible: el mapa wire->handler exige lane + permutacion + T.
  // Estados senuelo (decoy): ids tomados de huecos de 1..127 que ningun
  // opcode real usa. El wire siempre decodifica a un opcode real, asi que
  // estas ramas son codigo muerto por construccion (nunca se alcanzan), pero
  // se mezclan en las mismas rondas, con el mismo formato "if st==ID then do
  // BODY end st=0" que un handler real: alguien leyendo el dispatch a mano
  // ve mas ramas que opcodes reales y no puede distinguirlas sin ejecutar.
  // Como T es una biyeccion (a impar, coprimo con 16384) y los ids base son
  // todos distintos entre si (reales y senuelo comparten el mismo dominio
  // 1..127 sin solape), dos ids base distintos jamas colisionan tras el
  // mismo numero de rondas: anadir senuelos no puede tapar una rama real.
  const emitDispatch = () => {
    const bodies = {};
    for (const [n, b] of H) bodies[n] = b;
    const realNames = Object.keys(bodies);
    const usedVals = new Set(Object.values(opcodes));
    const free = [];
    for (let v = 1; v <= 127; v++) if (!usedVals.has(v)) free.push(v);
    const freeShuffled = rng ? cipher.shuffled(free, rng) : free;
    const junkBodyPool = [
      'R[a]=R[b]', 'R[a]=R[b]+R[c]', 'R[a]=R[b]-R[c]', 'R[a]=R[b]*R[c]',
      'R[a]=not R[b]', 'R[a]=R[b][R[c]]', 'R[a]={}', 'R[a]=R[a]',
      'R[a]=P.consts[b]', 'R[a]=R[b] and R[c] or R[d]', 'R[a]=#R[b]',
      'R[a]=R[b]==R[c]', 'top=a', 'R[a]=UPV[b]',
    ];
    const junkCount = rng ? Math.min(free.length, 6 + (cipher.u32(rng) % 10)) : Math.min(free.length, 8);
    const junkNames = [];
    const junkBase = {};
    for (let i = 0; i < junkCount; i++) {
      const jn = '__J' + i;
      junkNames.push(jn);
      junkBase[jn] = freeShuffled[i];
      const pick = rng ? cipher.u32(rng) % junkBodyPool.length : i % junkBodyPool.length;
      bodies[jn] = junkBodyPool[pick];
    }
    const allNames = realNames.concat(junkNames);
    const names = rng ? cipher.shuffled(allNames, rng) : allNames;
    const base = {};
    names.forEach((n) => { base[n] = Object.prototype.hasOwnProperty.call(opcodes, n) ? opcodes[n] : junkBase[n]; });
    const k1 = Math.ceil(names.length / 3);
    const k2 = Math.ceil((names.length * 2) / 3);
    const rounds = [names.slice(0, k1), names.slice(k1, k2), names.slice(k2)];
    let a = 1;
    let bb = 0;
    if (rng) {
      for (;;) {
        a = 1 + 2 * (cipher.u32(rng) % 8191);
        bb = cipher.u32(rng) % 16384;
        let ok = true;
        for (const n of names) {
          if (!ok) break;
          const v1 = (a * base[n] + bb) % 16384;
          const v2 = (a * v1 + bb) % 16384;
          if (v1 === 0 || v2 === 0) ok = false;
        }
        if (ok) break;
      }
    }
    const T = (x) => (a * x + bb) % 16384;
    const id = (n, r) => { let v = base[n]; for (let i = 0; i < r; i++) v = T(v); return v; };
    let out = 'local st=o\nfor vlR=1,3 do\n';
    for (let r = 0; r < 3; r++) {
      out += 'while st~=0 do\n';
      rounds[r].forEach((n, i) => {
        out += (i === 0 ? 'if' : 'elseif') + ' st==' + id(n, r) + ' then do ' + bodies[n] + ' end st=0\n';
      });
      out += 'else break end\nend\n';
      if (r < 2) out += 'if st~=0 then st=(st*' + a + '+' + bb + ')%16384 end\n';
    }
    out += 'end\nif st~=0 then error(vlMErr,0) end\n';
    return out;
  };
  const tbl = (a) => '{' + a.join(',') + '}';
  return String.raw`local function vlCreate(vlImage,vlEnv)
local vlNative={${natives.map((s, i) => '[' + (i + 1) + ']=' + s).join(',')}}
local vlMDam=vlS(${tbl(strs.dam)})
local vlMErr=vlS(${tbl(strs.err)})
local vlMBlok=vlS(${tbl(strs.blok)})
local vlHookName=vlS(${tbl(strs.hook)})
local vlMagicOk=vlS(${tbl(strs.magic)})
local vlByte,vlSub,vlFloor=string.byte,string.sub,math.floor
local function vlUS(vlS)
  local vlT={}
  for vlI=1,#vlS do vlT[vlI]=vlChars[(vlByte(vlS,vlI)-vlKey)%256] end
  return table.concat(vlT)
end
local vlPack=table.pack or function(...) return {n=select('#',...),...} end
local vlUnpack=table.unpack or unpack
local vlPos=1
local vlOffs,vlLens
local function vlRb()
  local b=vlByte(vlImage,vlPos)
  if not b then error(vlMDam,0) end
  vlPos=vlPos+1
  return b
end
local function vlRi()
  local n,sh=0,1
  while true do
    local b=vlRb()
    n=n+(b%128)*sh
    if b<128 then return n end
    sh=sh*128
  end
end
-- VLR5.1: varints codificados con la STRK (tabla de lens) y schedule de
-- claves derivadas en cadena. La master vlM llega del prelude (mezcla de la
-- STRK por varargs y una constante por build); la clave de cada bloque =
-- f(vlM, hash ya verificado del padre, id), la de las raices con ph=0.
local function vlRiK()
  local n,sh=0,1
  while true do
    local b=(vlRb()-vlKey)%256
    n=n+(b%128)*sh
    if b<128 then return n end
    sh=sh*128
  end
end
local function vlKeyFor(ph,bid)
  local m=vlM
  local kz=(m*48271+ph*69069+bid*2654435761)%4294967296
  local km=1+2*((ph+bid*977+m)%524286)
  local ka=(m+ph*33+bid*40503)%4294967296
  return km,ka,kz
end
local function vlRs(n)
  local s=vlSub(vlImage,vlPos,vlPos+n-1)
  if #s~=n then error(vlMDam,0) end
  vlPos=vlPos+n
  return s
end
local vlMagic=vlUS(vlRs(4))
if vlMagic~=vlMagicOk then error(vlMDam,0) end
local vlTemplates=vlRi()
for vlI=1,vlTemplates do vlRs(vlRi()) end
local vlPool={}
local vlNP=vlRi()
for vlI=1,vlNP do
  local t=vlRb()
  if t==0 then vlPool[vlI]=nil
  elseif t==1 then vlPool[vlI]=false
  elseif t==2 then vlPool[vlI]=true
  elseif t==3 then vlPool[vlI]=tonumber(vlUS(vlRs(vlRi())))
  elseif t==6 then local v=vlRi() vlPool[vlI]=(v%2==0) and v/2 or -(v+1)/2
  else vlPool[vlI]={vlRs(vlRi())} end
end
local vlAR={${ar}}
-- Las strings del pool viajan codificadas (STRK) y se materializan solo
-- cuando el proto que las usa se decodifica: un dump del stream descifrado
-- no muestra ninguna string legible del programa.
local function vlPoolVal(vlI)
  local vlV=vlPool[vlI]
  if type(vlV)=="table" then
    vlV=vlUS(vlV[1])
    vlPool[vlI]=vlV
  end
  return vlV
end
local function vlProto()
  local p={}
  p.nat=vlRi()
  p.params=vlRi()
  p.isVararg=vlRb()==1
  p.maxRegs=vlRi()
  p.lseed=vlRi()
  p.lstep=vlRi()
  local nc=vlRi()
  p.consts={}
  for vlI=1,nc do p.consts[vlI]=vlPoolVal(vlRi()) end
  local nu=vlRi()
  p.uvs={}
  for vlI=1,nu do p.uvs[vlI]=vlRi() end
  local nin=vlRi()
  p.code={}
  for vlI=1,nin do
    local wire=vlRi()
    local o=(wire-1-(p.lseed+vlI*p.lstep)%127)%127+1
    local na=vlAR[o]
    if not na then error(vlMDam,0) end
    -- opMask (pilar VantVM): operandos enmascarados con la fase de la
    -- instruccion; des-enmascarar al fetch, la imagen solo tiene la mascara.
    local m=(p.lseed*48271+vlI*p.lstep*69069)%4294967296
    local rec={wire}
    for vlJ=2,na+1 do rec[vlJ]=(vlRi()-m)%4294967296 end
    p.code[vlI]=rec
  end
  local npp=vlRi()
  p.laz={}
  for vlI=1,npp do
    -- VLR5.1: el record del hijo solo lleva {checksum, id}; la clave se
    -- deriva al usarse de la schedule (vlM, hash del padre, id).
    local cs=vlRi()
    local bid=vlRi()
    p.laz[vlI]={cs=cs,id=bid}
  end
  return p
end
local vlHook
pcall(function()
  local e=(type(getfenv)=="function" and getfenv(1)) or _ENV or _G
  if type(e)=="table" then vlHook=rawget(e,vlHookName) end
end)
local function vlIndex()
  local nb=vlRi()
  local lens={}
  for vlI=1,nb do lens[vlI]=vlRiK() end
  vlLens={}
  vlOffs={}
  local cur=vlPos
  for vlI=1,nb do
    vlOffs[vlI-1]=cur
    vlLens[vlI-1]=lens[vlI]
    cur=cur+lens[vlI]
  end
end
local function vlLoadBlock(e,ph)
  if e.p then return e.p end
  local pos=vlOffs[e.id]
  local len=vlLens[e.id]
  if not pos or not len then error(vlMDam,0) end
  local enc=vlSub(vlImage,pos,pos+len-1)
  local km,ka,kz=vlKeyFor(ph or 0,e.id)
  local st=kz
  local d={}
  for vlI=1,len do
    st=(st*km+ka)%4294967296
    d[vlI]=string.char((vlByte(enc,vlI)-st%256)%256)
  end
  d=table.concat(d)
  -- Checksum del bloque YA DESCIFRADO: si el bloque esta parcheado en
  -- memoria, muere aqui, no al cargar. Reportar primero, corte despues.
  local h=0
  for vlI=1,len do h=(h*33+vlByte(d,vlI))%4294967296 end
  if h~=e.cs then
    if type(vlHook)=="function" then pcall(vlHook,"vlblock") end
    error(vlMBlok,0)
  end
  local sv,sp=vlImage,vlPos
  vlImage=d
  vlPos=1
  local p=vlProto()
  p.h=h
  vlImage,vlPos=sv,sp
  e.p=p
  return p
end
local function vlNewClosure(P,UPV,ENV)
  return function(...)
    local VL=vlPack(...)
    local R={}
  local top=P.maxRegs
  for vlI=1,P.params do R[vlI]=VL[vlI] end
  if P.isVararg and P.params>0 then
    local m=VL.n-P.params
    if m<0 then m=0 end
    local nv={}
    for vlI=1,m do nv[vlI]=VL[P.params+vlI] end
    nv.n=m
    VL=nv
  end
  local code=P.code
  local pc=1
  while true do
    local rec=code[pc]
    local o=(rec[1]-1-(P.lseed+pc*P.lstep)%127)%127+1
    local a,b,c,d=rec[2],rec[3],rec[4],rec[5]
${br('NIL', 'R[a]=nil pc=pc+1')}
${br('BOOL', 'R[a]=(b==1) pc=pc+1')}
${br('MOVE', 'R[a]=R[b] pc=pc+1')}
${br('GLOBAL', 'R[a]=ENV[P.consts[b]] pc=pc+1')}
${br('SETGLOBAL', 'ENV[P.consts[a]]=R[b] pc=pc+1')}
${br('UP', 'R[a]=UPV[b].v pc=pc+1')}
${br('VALUEUP', 'R[a]=UPV[b] pc=pc+1')}
${br('SETUP', 'UPV[a].v=R[b] pc=pc+1')}
${br('CELLGET', 'R[a]=R[b].v pc=pc+1')}
${br('CELLSET', 'R[a].v=R[b] pc=pc+1')}
${br('NEW', 'if a>P.maxRegs then R[a]={} else R[a]={v=nil} end pc=pc+1')}
${br('BOX', 'R[a]={v=R[a]} pc=pc+1')}
${br('INDEX', 'R[a]=R[b][R[c]] pc=pc+1')}
${br('STORE', 'R[a][R[b]]=R[c] pc=pc+1')}
${br('LIST', 'for i=1,c do R[a][b+i-1]=R[d+i-1] end pc=pc+1')}
${br('LISTOPEN', `for i=1,c do R[a][b+i-1]=R[d+i-1] end for i=d+c,top do R[a][b+(i-d)]=R[i] end pc=pc+1`)}
${br('METHOD', 'local f=R[b][P.consts[c]] R[a+1]=R[b] R[a]=f pc=pc+1')}
${br('ADD', 'R[a]=R[b]+R[c] pc=pc+1')}
${br('SUB', 'R[a]=R[b]-R[c] pc=pc+1')}
${br('MUL', 'R[a]=R[b]*R[c] pc=pc+1')}
${br('DIV', 'R[a]=R[b]/R[c] pc=pc+1')}
${br('MOD', 'R[a]=R[b]%R[c] pc=pc+1')}
${br('POW', 'R[a]=R[b]^R[c] pc=pc+1')}
${br('IDIV', 'R[a]=R[b]//R[c] pc=pc+1')}
${br('CONCAT', 'R[a]=R[b]..R[c] pc=pc+1')}
${br('EQ', 'R[a]=(R[b]==R[c]) pc=pc+1')}
${br('LT', 'R[a]=(R[b]<R[c]) pc=pc+1')}
${br('LE', 'R[a]=(R[b]<=R[c]) pc=pc+1')}
${br('GT', 'R[a]=(R[b]>R[c]) pc=pc+1')}
${br('GE', 'R[a]=(R[b]>=R[c]) pc=pc+1')}
${br('NEG', 'R[a]=-R[b] pc=pc+1')}
${br('NOT', 'R[a]=not R[b] pc=pc+1')}
${br('LEN', 'R[a]=#R[b] pc=pc+1')}
${br('JUMP', 'pc=a')}
${br('FALSE', 'if R[a] then pc=pc+1 else pc=b end')}
${br('TRUE', 'if R[a] then pc=b else pc=pc+1 end')}
${br('CALL', `local f=R[a]
      if f==nil then error(vlMErr,0) end
      if c==255 then
        local res=vlPack(f(vlUnpack(R,a+1,a+b)))
        local m=res.n
        for i=1,m do R[a+i-1]=res[i] end
        top=a+m-1
      elseif c==0 then f(vlUnpack(R,a+1,a+b))
      elseif c==1 then R[a]=f(vlUnpack(R,a+1,a+b))
      else
        local res=vlPack(f(vlUnpack(R,a+1,a+b)))
        for i=1,c do R[a+i-1]=res[i] end
      end
      pc=pc+1`)}
${br('CALLOPEN', `local f=R[a]
      if f==nil then error(vlMErr,0) end
      if c==255 then
        local res=vlPack(f(vlUnpack(R,a+1,top)))
        local m=res.n
        for i=1,m do R[a+i-1]=res[i] end
        top=a+m-1
      elseif c==0 then f(vlUnpack(R,a+1,top))
      elseif c==1 then R[a]=f(vlUnpack(R,a+1,top))
      else
        local res=vlPack(f(vlUnpack(R,a+1,top)))
        for i=1,c do R[a+i-1]=res[i] end
      end
      pc=pc+1`)}
${br('CALL0', `local f=R[a]
      if f==nil then error(vlMErr,0) end
      if b==0 then f() elseif b==1 then R[a]=f() else local res=vlPack(f()) for i=1,b do R[a+i-1]=res[i] end end
      pc=pc+1`)}
${br('CALL1', `local f=R[a]
      if f==nil then error(vlMErr,0) end
      if b==0 then f(R[a+1]) elseif b==1 then R[a]=f(R[a+1]) else local res=vlPack(f(R[a+1])) for i=1,b do R[a+i-1]=res[i] end end
      pc=pc+1`)}
${br('CALL2', `local f=R[a]
      if f==nil then error(vlMErr,0) end
      if b==0 then f(R[a+1], R[a+2]) elseif b==1 then R[a]=f(R[a+1], R[a+2]) else local res=vlPack(f(R[a+1], R[a+2])) for i=1,b do R[a+i-1]=res[i] end end
      pc=pc+1`)}
${br('CALL3', `local f=R[a]
      if f==nil then error(vlMErr,0) end
      if b==0 then f(R[a+1], R[a+2], R[a+3]) elseif b==1 then R[a]=f(R[a+1], R[a+2], R[a+3]) else local res=vlPack(f(R[a+1], R[a+2], R[a+3])) for i=1,b do R[a+i-1]=res[i] end end
      pc=pc+1`)}
${br('CALL4', `local f=R[a]
      if f==nil then error(vlMErr,0) end
      if b==0 then f(R[a+1], R[a+2], R[a+3], R[a+4]) elseif b==1 then R[a]=f(R[a+1], R[a+2], R[a+3], R[a+4]) else local res=vlPack(f(R[a+1], R[a+2], R[a+3], R[a+4])) for i=1,b do R[a+i-1]=res[i] end end
      pc=pc+1`)}
${br('CLOSURE', `local Q=vlLoadBlock(P.laz[b],P.h)
      local uv={}
      for i=1,#Q.uvs do
        local enc=Q.uvs[i]
        if enc%2==1 then uv[i]=R[(enc-1)/2+1] else uv[i]=UPV[enc/2+1] end
      end
      if Q.nat>0 and vlNative[Q.nat] then R[a]=vlNative[Q.nat] else R[a]=vlNewClosure(Q,uv,ENV) end
      pc=pc+1`)}
${br('VARARG', `if b==0 then
        local n=VL.n
        for i=1,n do R[a-1+i]=VL[i] end
        top=a-1+n
      else
        for i=1,b do R[a+i-1]=VL[i] end
      end
      pc=pc+1`)}
${br('FOR', `local stp=R[c+2]
      if stp==0 then error(vlMErr,0) end
      R[a+1]=R[c] R[a+2]=R[c+1] R[a+3]=stp
      local v=R[c]
      if d==1 then R[a]={v=v} else R[a]=v end
      local lim=R[c+1]
      if (stp>0 and R[c]>lim) or (stp<0 and R[c]<lim) then pc=b else pc=pc+1 end`)}
${br('NEXTFOR', `local idx=R[a+1]+R[a+3]
      R[a+1]=idx
      local s=R[a+3]
      if (s>0 and idx<=R[a+2]) or (s<0 and idx>=R[a+2]) then
        if c==1 then R[a].v=idx else R[a]=idx end
        pc=b
      else pc=pc+1 end`)}
${br('ITERPREP', 'pc=pc+1')}
${br('ITER', `local f=R[a]
      if f==nil then error(vlMErr,0) end
      local res=vlPack(f(R[a+1],R[a+2]))
      if res[1]==nil then pc=pc+1
      else
        R[a+2]=res[1]
        if c==0 then
          for i=1,b do R[a+2+i]=res[i] end
        else
          local mask=P.consts[c]
          for i=1,b do
            if vlByte(mask,i)==1 then R[a+2+i]={v=res[i]} else R[a+2+i]=res[i] end
          end
        end
        pc=d
      end`)}
${br('RETURN0', 'return')}
${br('RETURN1', 'return R[a]')}
${br('RETURN2', 'return R[a],R[a+1]')}
${br('RETURN', 'if b==0 then return elseif b==1 then return R[a] else return vlUnpack(R,a,a+b-1) end')}
${br('RETURNOPEN', 'return vlUnpack(R,a,top)')}
${br('TAIL0', 'return R[a]()')}
${br('TAIL1', 'return R[a](R[a+1])')}
${br('TAIL2', 'return R[a](R[a+1],R[a+2])')}
${br('TAIL', `local f=R[a]
      if f==nil then error(vlMErr,0) end
      return f(vlUnpack(R,a+1,a+b))`)}
${br('TAILOPEN', `local f=R[a]
      if f==nil then error(vlMErr,0) end
      return f(vlUnpack(R,a+1,top))`)}
${emitDispatch()}  end
  end
end
local vlRoot
local function vlBuild()
  local nprog=vlRi()
  local last
  for vlI=1,nprog do
    vlRb()
    local cs=vlRi()
    local bid=vlRi()
    last={cs=cs,id=bid}
  end
  vlIndex()
  vlRoot=vlLoadBlock(last,0)
end
vlBuild()
if vlRoot.nat>0 and vlNative[vlRoot.nat] then return vlNative[vlRoot.nat] end
return vlNewClosure(vlRoot,{},vlEnv)
end
`;
}
