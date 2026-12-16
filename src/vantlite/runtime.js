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

export function runtime(opcodes, natives = [], strs = null, rng = null, sched = null, aliases = []) {
  if (!strs) throw new Error('VantLite: runtime strings required (anti-leak)');
  const SC = sched || { c1: 48271, c2: 69069, c3: (1103515245 % 2097152) + 1, c4: 977, c5: 40503, c6: 33 };
  const ce = (v) => cipher.numExpr(v >>> 0, rng);
  const tblA = (a) => '{' + a.join(',') + '}';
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
-- Schedule UNROLLED (idea 4): constantes por build como expresiones, la
-- master pasa por 5 rondas con constantes distintas; sin loop reconocible.
local vlC1=(${ce(SC.c1)})
local vlC2=(${ce(SC.c2)})
local vlC3=(${ce(SC.c3)})
local vlC4=(${ce(SC.c4)})
local vlC5=(${ce(SC.c5)})
local vlC6=(${ce(SC.c6)})
-- vlMix: la MISMA mezcla unrolled del packer (multiplicadores chicos:
-- productos < 2^53, exactos igual en doubles de Lua y de JS).
local function vlMix4(vlA,vlB,vlC,vlD)
  local vlV=(vlA*vlC1+vlC2+vlB)%4294967296
  vlV=(vlV*vlC3+vlC4+vlC)%4294967296
  vlV=(vlV*vlC5+vlC6+vlD)%4294967296
  vlV=(vlV*vlC1+vlC2+(vlB+vlC)%4294967296)%4294967296
  vlV=(vlV*vlC3+vlC4+(vlA+vlD)%4294967296)%4294967296
  return vlV
end
-- Orden de los 4 campos de un record: derivado de la master (k-esima
-- permutacion de {1,2,3,4}); no viaja en el wire.
local function vlOrder4()
  local vlK=vlMix4(vlM,77,3,5)%24
  local vlF={1,2,3,4}
  local vlO={}
  local vlFac={[3]=6,[2]=2,[1]=1,[0]=1}
  for vlI=3,0,-1 do
    local vlJ=vlFloor(vlK/vlFac[vlI])%(vlI+1)
    vlO[#vlO+1]=table.remove(vlF,vlJ+1)
  end
  return vlO
end
local vlPack=table.pack or function(...) return {n=select('#',...),...} end
local vlUnpack=table.unpack or unpack
local vlPos=1
-- Keystream del CONTENEDOR (magia, templates, pool, records de programa):
-- un solo estado derivado de la master que avanza byte a byte. Los bloques
-- viajan con su propio LCG y no lo tocan.
local vlK=vlM
local vlBlocksStart=0
local vlRSt={}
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
-- Lectores del CONTENEDOR: todo byte pasa por el keystream (nada plano).
-- Campo de record a ANCHO FIJO (5 bytes, 32 bits): espejo del packer.
local function vlRf()
  local vlB1,vlB2,vlB3,vlB4,vlB5=vlRb(),vlRb(),vlRb(),vlRb(),vlRb()
  return (vlB1-128)+(vlB2-128)*128+(vlB3-128)*16384+(vlB4-128)*2097152+vlB5*268435456
end
local function vlRz()
  local b=vlByte(vlImage,vlPos)
  if not b then error(vlMDam,0) end
  vlPos=vlPos+1
  vlK=(vlK*vlC1+vlC2)%4294967296
  return (b-vlK%256)%256
end
local function vlRzi()
  local n,sh=0,1
  while true do
    local b=vlRz()
    n=n+(b%128)*sh
    if b<128 then return n end
    sh=sh*128
  end
end
-- Clave de cada bloque = f(vlM, hash ya verificado del padre, id, hash del
-- PROPIO bloque) via la schedule unrolled; la de las raices con ph=0,cs=0.
local function vlKeyFor(ph,bid,cs)
  local kz=vlMix4(vlM,ph or 0,bid,cs or 0)
  local km=1+2*(vlMix4(kz,bid,ph or 0,cs or 0)%524286)
  local ka=vlMix4(km,cs or 0,vlM,ph or 0)
  return km,ka,kz
end
local function vlRs(n)
  local s=vlSub(vlImage,vlPos,vlPos+n-1)
  if #s~=n then error(vlMDam,0) end
  vlPos=vlPos+n
  return s
end
local vlMagicT={}
for vlI=1,4 do vlMagicT[vlI]=vlChars[vlRz()] end
if table.concat(vlMagicT)~=vlMagicOk then error(vlMDam,0) end
-- Relleno que alimenta (idea 9): 8 bytes tras la magia entran en el hash que
-- mezcla la clave de cada entrada del pool. Sin ellos no se descifra nada.
local vlJunk=0
for vlI=1,8 do vlJunk=(vlJunk*33+vlRz())%4294967296 end
local vlTemplates=vlRzi()
for vlI=1,vlTemplates do
  local vlN=vlRzi()
  for vlJ=1,vlN do vlRz() end
end
local vlPool={}
local vlNP=vlRzi()
for vlI=1,vlNP do
  -- Clave de la entrada DERIVADA de la master (idea 2): ni el tag ni la
  -- longitud ni los bytes viajan planos ni con clave estatica de 1 byte.
  local vlSeed=vlMix4(vlMix4(vlM,77,vlI-1,13),vlJunk,vlI-1,17)
  local vlMul=1+2*(vlMix4(vlSeed,3,vlI-1,5)%524286)
  local vlAdd=vlMix4(vlMul,9,vlM,vlI-1)
  local vlPst=vlSeed
  local vlPB=function() vlPst=(vlPst*vlMul+vlAdd)%4294967296 return vlPst%256 end
  local t=(vlByte(vlImage,vlPos)-vlPB())%256
  vlPos=vlPos+1
  local function vlPV()
    local n,sh=0,1
    while true do
      local b=(vlByte(vlImage,vlPos)-vlPB())%256
      vlPos=vlPos+1
      n=n+(b%128)*sh
      if b<128 then return n end
      sh=sh*128
    end
  end
  if t==0 then vlPool[vlI]=nil
  elseif t==1 then vlPool[vlI]=false
  elseif t==2 then vlPool[vlI]=true
  elseif t==3 then
    local vlN=vlPV()
    local vlS2={}
    for vlJ=1,vlN do
      vlS2[vlJ]=vlChars[(vlByte(vlImage,vlPos)-vlPB())%256]
      vlPos=vlPos+1
    end
    vlPool[vlI]=tonumber(table.concat(vlS2))
  elseif t==6 then
    local v=vlPV()
    vlPool[vlI]=(v%2==0) and v/2 or -(v+1)/2
  elseif t==7 then
    -- Constantes sintetizadas (idea 13): tres partes y dos ops derivadas
    -- de la master de la entrada; el numero real jamas viajo al pool.
    local z1,z2,z3=vlPV(),vlPV(),vlPV()
    local p1=(z1%2==0) and z1/2 or -(z1+1)/2
    local p2=(z2%2==0) and z2/2 or -(z2+1)/2
    local p3=(z3%2==0) and z3/2 or -(z3+1)/2
    local os=vlMix4(vlMul,5,vlI-1,7)%4
    local u1=(os>=2) and (p1-p2) or (p1+p2)
    vlPool[vlI]=(os%2==1) and (u1-p3) or (u1+p3)
  else
    local vlN=vlPV()
    local vlRaw={}
    for vlJ=1,vlN do vlRaw[vlJ]=vlByte(vlImage,vlPos) vlPos=vlPos+1 end
    -- viaja CIFRADA; el estado del keystream al iniciar los bytes queda
    -- guardado para materializarla al usarse (y re-cifrarla despues).
    vlPool[vlI]={raw=vlRaw,st=vlPst,mul=vlMul,add=vlAdd}
  end
end
local vlAR={${ar}}
-- Strings del pool: permanecen CIFRADAS en todo momento; se descifran solo
-- al usarse y se vuelven a cifrar con un estado nuevo (idea 10). Un dump del
-- pool nunca coincide con el del arranque y jamas muestra texto del programa
-- mas que en el instante del uso.
local function vlPoolVal(vlI)
  local vlV=vlPool[vlI]
  if type(vlV)=="table" and vlV.raw then
    local vlSt=vlV.st
    local vlBs={}
    for vlJ=1,#vlV.raw do
      vlSt=(vlSt*vlV.mul+vlV.add)%4294967296
      vlBs[vlJ]=(vlV.raw[vlJ]-vlSt%256)%256
    end
    local vlOut={}
    for vlJ=1,#vlBs do vlOut[vlJ]=vlChars[vlBs[vlJ]] end
    local vlStr=table.concat(vlOut)
    -- re-cifrado en caliente: la entrada guardada cambia con cada uso
    local vlNr={}
    for vlJ=1,#vlBs do
      vlSt=(vlSt*vlV.mul+vlV.add)%4294967296
      vlNr[vlJ]=(vlBs[vlJ]+vlSt%256)%256
    end
    vlV.raw=vlNr
    vlV.st=vlSt
    return vlStr
  end
  return vlV
end
local function vlProto(vlPid)
  local p={}
  p.nat=vlRi()
  p.params=vlRi()
  p.isVararg=vlRb()==1
  p.maxRegs=vlRi()
  p.lseed=vlRi()
  p.lstep=vlRi()
  -- Idea 8: permutacion del binding opcode<->handler de este proto
  -- (Fisher-Yates con su clave de lane y nat); el alambre lleva perm[op].
  local vlArrP={}
  for vlI=1,127 do vlArrP[vlI]=vlI end
  local vlStP=vlMix4(p.lseed,p.lstep,p.nat,23)%4294967296
  local vlMulP=1+2*(vlMix4(vlStP,1,p.nat,3)%524286)
  local vlAddP=vlMix4(vlMulP,2,vlStP,4)
  for vlI=127,2,-1 do
    vlStP=(vlStP*vlMulP+vlAddP)%4294967296
    local vlJ=vlStP%vlI
    local vlT=vlArrP[vlI] vlArrP[vlI]=vlArrP[vlJ+1] vlArrP[vlJ+1]=vlT
  end
  local vlUpm={}
  for vlI=1,127 do vlUpm[vlI]=vlArrP[vlI] end
  p.upm=vlUpm
  local nc=vlRi()
  p.consts={}
  for vlI=1,nc do p.consts[vlI]=vlPoolVal(vlRi()) end
  local nu=vlRi()
  p.uvs={}
  for vlI=1,nu do p.uvs[vlI]=vlRi() end
  local nin=vlRi()
  -- Idea 11: la instruccion se materializa como CLOSURE compuesta al cargar
  -- (opcode y operandos horneados como upvalues por instruccion); no queda
  -- array plano de opcodes que una spec estatica pueda tabular: hay que
  -- ejecutar las closures para leer el programa.
  p.cx={}
  for vlI=1,nin do
    local wire=vlRi()
    local o=p.upm[(wire-1-(p.lseed+vlI*p.lstep)%127)%127+1]
    local na=vlAR[o]
    if not na then error(vlMDam,0) end
    -- opMask (pilar VantVM): operandos enmascarados con la fase de la
    -- instruccion; des-enmascarar al fetch, la imagen solo tiene la mascara.
    local m=(p.lseed*48271+vlI*p.lstep*69069)%4294967296
    local a,b,c,d
    if na>=1 then a=(vlRi()-m)%4294967296 end
    if na>=2 then b=(vlRi()-m)%4294967296 end
    if na>=3 then c=(vlRi()-m)%4294967296 end
    if na>=4 then d=(vlRi()-m)%4294967296 end
    p.cx[vlI]=function() return o,a,b,c,d end
  end
  local npp=vlRi()
  p.laz={}
  -- Idea 2+3: cada record de hijo lleva {cs,id,off,len} (offset relativo a
  -- la region de bloques y longitud: NADA de tabla central de lens), en
  -- orden barajado por build y cada campo desplazado por su fase derivada
  -- de la master. Recuperarlos exige conocer vlM y recorrer en orden.
  local vlO4=vlOrder4()
  for vlI=1,npp do
    local vlF={}
    for vlJ=1,4 do
      local vlIdx=vlO4[vlJ]
      vlF[vlIdx]=vlRf()
    end
    for vlJ=1,4 do
      vlF[vlO4[vlJ]]=(vlF[vlO4[vlJ]]-vlMix4(vlM,vlPid or 0,vlO4[vlJ],vlI))%4294967296
    end
    p.laz[vlI]={cs=vlF[1],id=vlF[2],off=vlF[3],len=vlF[4]}
  end
  return p
end
local vlHook
pcall(function()
  local e=(type(getfenv)=="function" and getfenv(1)) or _ENV or _G
  if type(e)=="table" then vlHook=rawget(e,vlHookName) end
end)
local function vlLoadBlock(e,ph)
  if e.p then return e.p end
  local pos=vlBlocksStart+e.off
  local len=e.len
  if not pos or not len or len<=0 then error(vlMDam,0) end
  local enc=vlSub(vlImage,pos,pos+len-1)
  local km,ka,kz=vlKeyFor(ph or 0,e.id,e.cs)
  -- Idea 12: T-tables por build/bloque. La multiplicacion del LCG del
  -- keystream se sustituye por 4 lookups por byte: en el hot path de
  -- descifrado no aparece ningun operador aritmetico reconocible.
  local vlT0,vlT1,vlT2,vlT3={},{},{},{}
  for vlY=0,255 do
    vlT0[vlY]=(vlY*km)%4294967296
    vlT1[vlY]=(vlY*256*km)%4294967296
    vlT2[vlY]=(vlY*65536*km)%4294967296
    vlT3[vlY]=(vlY*16777216*km)%4294967296
  end
  -- Estado del keystream POR BLOQUE: un bloque ya cargado antes sigue con
  -- el estado que dejo el ultimo uso (los bytes del archivo ya no son los
  -- mismos que al arrancar: re-cifrado en caliente, idea 10).
  local st=vlRSt[e.id] or kz
  local d={}
  for vlI=1,len do
    local vlB0=st%256
    local vlB1=vlFloor(st/256)%256
    local vlB2=vlFloor(st/65536)%256
    local vlB3=vlFloor(st/16777216)%256
    st=(((vlT0[vlB0]+vlT1[vlB1])%4294967296+vlT2[vlB2])%4294967296+vlT3[vlB3])%4294967296
    st=(st+ka)%4294967296
    d[vlI]=string.char((vlByte(enc,vlI)-st%256)%256)
  end
  d=table.concat(d)
  -- Checksum del bloque YA DESCIFRADO (ademas alimenta la clave de los
  -- hijos: la integridad no solo verifica, PARTICIPA en la schedule).
  local h=0
  for vlI=1,len do h=(h*33+vlByte(d,vlI))%4294967296 end
  if h~=e.cs then
    if type(vlHook)=="function" then pcall(vlHook,"vlblock") end
    error(vlMBlok,0)
  end
  local sv,sp=vlImage,vlPos
  vlImage=d
  vlPos=1
  local p=vlProto(e.id)
  p.h=h
  vlImage,vlPos=sv,sp
  e.p=p
  -- Idea 10: re-cifrado en caliente. El region del bloque en la imagen se
  -- vuelve a cifrar con un estado nuevo derivado de su contenido ya
  -- descifrado: un dump posterior no ve los mismos bytes que al arranque.
  local vlNs=(h+ka)%4294967296
  local vlRe={}
  local vlSt2=vlNs
  for vlI=1,len do
    local vlB0=vlSt2%256
    local vlB1=vlFloor(vlSt2/256)%256
    local vlB2=vlFloor(vlSt2/65536)%256
    local vlB3=vlFloor(vlSt2/16777216)%256
    vlSt2=(((vlT0[vlB0]+vlT1[vlB1])%4294967296+vlT2[vlB2])%4294967296+vlT3[vlB3])%4294967296
    vlSt2=(vlSt2+ka)%4294967296
    vlRe[vlI]=string.char((vlByte(d,vlI)+vlSt2%256)%256)
  end
  vlImage=vlSub(vlImage,1,pos-1)..table.concat(vlRe)..vlSub(vlImage,pos+len)
  vlRSt[e.id]=vlNs
  return p
end
-- Idea 14: resolucion de globals por alias a nivel de modulo. GLOBAL y
-- SETGLOBAL cierran sobre estas tablas: lecturas SIEMPRE frescas del
-- ambiente real (un SETGLOBAL posterior se ve al instante), sin proxy.
local vlAliasG={}
local vlRealG=nil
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
  local pc=1
  while true do
    -- Idea 11: el fetch consume la closure materializada del proto.
    local o,a,b,c,d=P.cx[pc]()
${br('NIL', 'R[a]=nil pc=pc+1')}
${br('BOOL', 'R[a]=(b==1) pc=pc+1')}
${br('MOVE', 'R[a]=R[b] pc=pc+1')}
${br('GLOBAL', 'R[a]=vlRealG[vlAliasG[P.consts[b]] or P.consts[b]] pc=pc+1')}
${br('SETGLOBAL', 'vlRealG[vlAliasG[P.consts[a]] or P.consts[a]]=R[b] pc=pc+1')}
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
  local nprog=vlRzi()
  local last
  local vlO4=vlOrder4()
  for vlI=1,nprog do
    -- Flag del programa desplazado por su fase (nada de byte plano).
    -- OJO: el pack indexa los programas en BASE 0 (pi=0..n-1); aqui vlI es
    -- base 1, asi que la fase usa vlI-1 para caer en la MISMA fase.
    local vlPh0=vlMix4(vlM,vlI-1,0,91)%256
    vlRz()
    local vlF={}
    for vlJ=1,4 do
      vlF[vlO4[vlJ]]=vlRf()
    end
    for vlJ=1,4 do
      vlF[vlO4[vlJ]]=(vlF[vlO4[vlJ]]-vlMix4(vlM,vlI-1,vlO4[vlJ],91))%4294967296
    end
    last={cs=vlF[1],id=vlF[2],off=vlF[3],len=vlF[4]}
  end
  -- El inicio de la region de bloques es justo donde quedo el cursor.
  vlBlocksStart=vlPos
  vlRoot=vlLoadBlock(last,0)
end
vlBuild()
if vlRoot.nat>0 and vlNative[vlRoot.nat] then return vlNative[vlRoot.nat] end
-- Idea 14: el ambiente por el que pasan GLOBAL/SETGLOBAL es un proxy. El
-- mapa alias->nombre real viaja cifrado con la STRK del build y los nombres
-- del programa en el pool son SIEMPRE alias, nunca el nombre real.
do
  local vlAT={${aliases.map((x) => '{' + tblA(x.a) + ',' + tblA(x.r) + '}').join(',')}}
  for _,vlT in ipairs(vlAT) do vlAliasG[vlS(vlT[1])]=vlS(vlT[2]) end
end
vlRealG=vlEnv
return vlNewClosure(vlRoot,{},vlEnv)
end
`;
}
