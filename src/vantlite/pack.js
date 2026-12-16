import { writeFileSync } from 'fs';
'use strict';

// VantLite's compact register-image container: VLI2 adds prototype code lanes
// and permuted operands; the no-layout API emits VLR4, whose child prototypes
// are length-framed so the runtime decodes each one lazily on first use. Both
// use variable-arity records, pooled constants/upvalues and a per-build opcode
// map. Neither is the retired four-word/permuted stack-machine image.
import { ARITY } from "./register.js";
class Writer {
  constructor() {
    this.parts = [];
    this.data = Buffer.allocUnsafe(16384);
    this.at = 0;
    this.length = 0;
  }
  byte(n) {
    if (this.at === this.data.length) {
      this.parts.push(this.data);
      this.data = Buffer.allocUnsafe(16384);
      this.at = 0;
    }
    this.data[this.at++] = n;
    this.length++;
  }
  int(n) {
    if (!Number.isSafeInteger(n) || n < 0)
      throw Error('VantLite: invalid image operand');
    while (n >= 128) {
      this.byte(n % 128 | 128);
      n = Math.floor(n / 128);
    }
    this.byte(n);
  }
  bytes(data) {
    this.int(data.length);
    for (const b of data) this.byte(b);
  }
  finish() {
    return Buffer.concat(
      [...this.parts, this.data.subarray(0, this.at)],
      this.length,
    );
  }
}
// Misma recurrencia del hash rolling del contenedor (h*33+b mod 2^32), aplicada
// a un bloque de proto; el runtime la recalcula al decodificar (checksum al usarse).
function blockHash(bytes) {
  let h = 0;
  for (let i = 0; i < bytes.length; i++) h = (h * 33 + bytes[i]) % 4294967296;
  return h;
}
// Idea 8 (reasignacion por frame): cada proto permuta el binding opcode<->handler
// con una permutacion Fisher-Yates derivada de su propia clave de lane y nat.
// El wire lleva perm[op]; el runtime invierte con la tabla upm del proto.
function opPerm(mixFn, seed, step, nat) {
  let st = mixFn(seed, step, nat, 23) >>> 0;
  const mul = 1 + 2 * (mixFn(st, 1, nat, 3) % 524286);
  const add = mixFn(mul, 2, st, 4);
  const arr = [];
  for (let i = 1; i <= 127; i++) arr.push(i);
  for (let i = 127; i >= 2; i--) {
    st = (Math.imul(st, mul) + add) >>> 0;
    const j = st % i;
    const t = arr[i - 1]; arr[i - 1] = arr[j]; arr[j] = t;
  }
  const inv = {};
  for (let k = 0; k < 127; k++) inv[arr[k]] = k + 1;
  return inv;
}
function constantKey(c) {
  return c == null
    ? 'nil'
    : Buffer.isBuffer(c)
      ? 's:' + c.toString('hex')
      : typeof c === 'string'
        ? 's:' + Buffer.from(c).toString('hex')
        : typeof c + ':' + String(c);
}
function encode(programs, templates, opcodes, layout = null, laneKey = null, strKey = 0, masterKey = 0, sched = null) {
  const SC = sched || { c1: 48271, c2: 69069, c3: 1103515245 % 2097152 + 1, c4: 977, c5: 40503, c6: 33 };
  // vlMix: mezcla UNROLLED compartida packer/runtime (idea 4). Solo
  // multiplicadores chicos (< 2^21): todo producto queda < 2^53 y es EXACTO
  // igual en doubles de JS y de Lua. Constantes por build (SC).
  const vlMix = (a, b, c, d) => {
    let v = (a * SC.c1 + SC.c2 + (b % 4294967296)) % 4294967296;
    v = (v * SC.c3 + SC.c4 + (c % 4294967296)) % 4294967296;
    v = (v * SC.c5 + SC.c6 + (d % 4294967296)) % 4294967296;
    v = (v * SC.c1 + SC.c2 + ((b + c) % 4294967296)) % 4294967296;
    v = (v * SC.c3 + SC.c4 + ((a + d) % 4294967296)) % 4294967296;
    return v >>> 0;
  };

  const out = new Writer(),
    pool = [],
    indices = new Map();
  // Codifica bytes con STRK (misma suma modular que las strings del motor).
  const encBytes = (buf) => {
    const o = Buffer.allocUnsafe(buf.length);
    for (let i = 0; i < buf.length; i++) o[i] = (buf[i] + strKey) % 256;
    return o;
  };
  // Cifrado por bloque (VLR5): cada bloque de proto viaja cifrado con su
  // propio LCG de 32 bits (keystream byte = st % 256, exacto en doubles con
  // mul < 2^20); el runtime lo descifra solo justo antes de parsearlo y
  // tira el resultado. Un dump de la imagen descifrada no ve ningun proto.
  const encBlock = (buf, k) => {
    const o = Buffer.allocUnsafe(buf.length);
    let st = k.z >>> 0;
    for (let i = 0; i < buf.length; i++) {
      st = (Math.imul(st, k.mul) + k.add) >>> 0;
      o[i] = (buf[i] + (st % 256)) % 256;
    }
    if (process.env.VL_ENC_DBG) console.log('DBGENC', buf.length, Array.from(o.slice(0, 8)).join(','));
    return o;
  };
  function intern(c) {
    const key = constantKey(c);
    if (!indices.has(key)) {
      indices.set(key, pool.length + 1);
      pool.push(c);
    }
    return indices.get(key);
  }
  function gather(p) {
    p.consts.forEach(intern);
    p.protos.forEach(gather);
  }
  programs.forEach((p) => gather(p.proto));
  // El magic y los templates viajan con keystream LCG propio por build
  // (nada de clave estatica de 1 byte): la imagen no delata el formato del
  // motor ni por dump ni por analisis de frecuencias.
  // UN solo keystream de contenedor (magia, templates, pool y records de
  // programa): avanza byte a byte, nada del contenedor viaja plano ni con
  // clave estatica de 1 byte.
  let ks = masterKey >>> 0;
  const ksTrace = [];
  const ksByte = () => {
    ks = (Math.imul(ks, SC.c1) + SC.c2) >>> 0;
    ksTrace.push(ks % 256);
    return ks % 256;
  };
  const wByteK = (b) => out.byte((b + ksByte()) % 256);
  const wIntK = (n) => {
    if (!Number.isSafeInteger(n) || n < 0) throw Error('VantLite: invalid image operand');
    const tmp = [];
    while (n >= 128) { tmp.push(n % 128 | 128); n = Math.floor(n / 128); }
    tmp.push(n);
    for (const b of tmp) wByteK(b);
  };
  for (const b of Buffer.from(layout ? 'VLR2' : 'VLR6')) wByteK(b);
  // Junk load-bearing (idea 9): 8 bytes de relleno tras la magia, con el
  // mismo keystream del contenedor (nada plano). Sus valores alimentan el
  // hash que entra en la clave de CADA entrada del pool: podar la lectura
  // o los bytes rompe el descifrado entero, copiarlos exige entenderlo.
  const junk = [];
  for (let ji = 0; ji < 8; ji++) {
    const v = vlMix(masterKey, 909, ji, 3) % 256;
    junk.push(v);
    wByteK(v);
  }
  let junkH = 0;
  for (const b of junk) junkH = (junkH * 33 + b) % 4294967296;
  wIntK(templates.length);
  for (const t of templates) {
    wIntK(Buffer.byteLength(t));
    for (const b of Buffer.from(t)) wByteK(b);
  }
  wIntK(pool.length);
  for (let pi = 0; pi < pool.length; pi++) {
    const c = pool[pi];
    // Clave de la entrada derivada de la master (nada de claves en el wire).
    const seed = vlMix(vlMix(masterKey, 77, pi, 13), junkH, pi, 17);
    const pmul = 1 + 2 * (vlMix(seed, 3, pi, 5) % 524286);
    const padd = vlMix(pmul, 9, masterKey, pi);
    let pst = seed >>> 0;
    const pByte = () => {
      pst = (Math.imul(pst, pmul) + padd) >>> 0;
      return pst % 256;
    };
    const wB = (b) => out.byte((b + pByte()) % 256);
    const wV = (n) => {
      const tmp = [];
      while (n >= 128) { tmp.push(n % 128 | 128); n = Math.floor(n / 128); }
      tmp.push(n);
      for (const b of tmp) wB(b);
    };
    const pEnc = (buf) => { const o = Buffer.allocUnsafe(buf.length); for (let i = 0; i < buf.length; i++) o[i] = (buf[i] + pByte()) % 256; return o; };
    if (c == null) wB(0);
    else if (typeof c === 'boolean') {
      wB(c ? 2 : 1);
    } else if (typeof c === 'number') {
      // Numeric specialization: integral constants ride a zigzag varint
      // (pool tag 6) so the runtime decodes them with one integer read
      // instead of allocating a string and calling tonumber.
      if (
        Number.isInteger(c) &&
        !Object.is(c, -0) &&
        Math.abs(c) <= 2147483647
      ) {
        // Constantes sintetizadas (idea 13): el numero NUNCA viaja como tal.
        // Tres partes (p1,p2,p3) en zigzag y dos ops derivadas de la master
        // de la entrada; el runtime compone ((p1 op1 p2) op2 p3). Un dump del
        // pool ve numeros sin relacion con el valor real.
        const os = vlMix(pmul, 5, pi, 7) % 4;
        const pa = (vlMix(masterKey, 31, pi, 1) % 512) - 255;
        const pc = (vlMix(masterKey, 41, pi, 2) % 512) - 255;
        const u1 = os % 2 === 0 ? c - pc : c + pc;
        const pb = os >= 2 ? pa - u1 : u1 - pa;
        const zz = (n) => (n >= 0 ? n * 2 : -n * 2 - 1);
        wB(7);
        wV(zz(pa));
        wV(zz(pb));
        wV(zz(pc));
      } else {
        wB(3);
        const sb = Buffer.from(
          c === Infinity ? '1e999' : c === -Infinity ? '-1e999' : String(c),
        );
        wV(sb.length);
        for (const b of pEnc(sb)) out.byte(b);
      }
    } else {
      wB(typeof c === 'bigint' ? 5 : 4);
      const sb = Buffer.isBuffer(c) ? c : Buffer.from(String(c));
      wV(sb.length);
      for (const b of pEnc(sb)) out.byte(b);
    }
  }
  // VLR5.1: cada proto es un bloque plano cifrado con una clave DERIVADA de
  // una schedule en cadena, no guardada en la imagen. La master vlM = mezcla
  // de la clave STRK del build y una constante por build (viaja dentro de las
  // piezas del runtime); la clave de cada bloque = f(vlM, hash YA VERIFICADO
  // del padre, id), la de las raices usa ph=0. Los records solo llevan
  // {checksum, id} y la tabla de lens viaja codificada con la STRK: el
  // archivo no deja ningun directorio (clave -> bloque) en claro, reproducir
  // las claves exige descifrar bien el padre y conocer la schedule, build
  // por build. En reposo no queda ningun proto parseable.
  // Schedule UNROLLED con constantes por build (idea 4): la master pasa por
  // R rondas con constantes distintas (sin loop reconocible) y la clave de
  // cada bloque mezcla master + hash del padre + hash del PROPIO bloque
  // (idea 5: la integridad alimenta la clave, recuperarla exige descifrar
  // bien el padre completo).
  const keyFor = (m, ph, id, cs) => {
    const z = vlMix(m, ph, id, cs);
    const mul = 1 + 2 * (vlMix(z, id, ph, cs) % 524286);
    const add = vlMix(mul, cs, m, ph);
    return { z, mul, add };
  };
  // Orden barajado por build de los 4 campos de un record (derivado de la
  // master: nada viaja en el wire). k = permutacion numero k de {1,2,3,4}.
  const perm4 = (k) => {
    const f = [1, 2, 3, 4];
    const fac = [1, 1, 2, 6];
    const out4 = [];
    for (let i = 3; i >= 0; i--) {
      const j = Math.floor(k / fac[i]) % (i + 1);
      out4.push(f.splice(j, 1)[0]);
    }
    return out4; // out4[j] = posicion (1..4) del campo j+1
  };
  const FLD = ['cs', 'id', 'off', 'len'];
  const recOrder4 = (m) => perm4(vlMix(m, 77, 3, 5) % 24);
  // Fase por campo del record: derivada, sin estado compartido entre secciones.
  const fieldPhase = (m, a, b, c) => vlMix(m, a, b, c);
  const blocks = [];
  let blockOff = null;
  const idOf = new Map();
  const parentOf = new Map();
  let nid = 0;
  const assignIds = (p, par) => {
    const id = nid++;
    idOf.set(p, id);
    if (par !== undefined) parentOf.set(id, par);
    p.protos.forEach((c) => assignIds(c, id));
  };
  programs.forEach((pr) => assignIds(pr.proto));
  const byId = new Array(nid);
  idOf.forEach((id, p) => { byId[id] = p; });
  // Campo de record a ANCHO FIJO (5 bytes, 32 bits): la longitud de un
  // bloque no depende del valor de los offsets, asi se miden en la pasada 1
  // y se escriben en la pasada 2 (sin circularidad).
  const wF32 = (o, v) => {
    v = v % 4294967296;
    for (let i = 0; i < 4; i++) o.byte((Math.floor(v / Math.pow(2, 7 * i)) & 127) | 128);
    o.byte(Math.floor(v / 268435456) & 15);
  };
  function protoRec(p, out, pid, offs, keyFixed) {
    out.int(p.nativeIndex || 0);
    out.int(p.params);
    out.byte(p.isVararg ? 1 : 0);
    out.int(p.maxRegs);
    // Lane evolution (estilo KMR2): cada proto lleva su propia clave de lane
    // (seed, step) escrita en la imagen; el opcode en el alambre de la
    // instruccion i es el opcode semantico rotado por la lane de su posicion,
    // asi que el dispatch en efecto cambia mientras el programa avanza y una
    // spec estatica sin las claves por build no decodifica nada.
    const key = keyFixed || (laneKey ? laneKey() : { seed: 0, step: 1 });
    const perm = opPerm(vlMix, key.seed, key.step, p.nativeIndex || 0);
    if (process.env.VL_PERM_DBG) console.error('PERMDBG', key.seed, key.step, p.nativeIndex || 0, SC.c1, SC.c2, SC.c3, SC.c4, SC.c5, SC.c6, JSON.stringify(Array.from({length: 8}, (_, k) => perm[k + 1])));
    out.int(key.seed);
    out.int(key.step);
    out.int(p.consts.length);
    for (const c of p.consts) out.int(intern(c));
    out.int(p.upvals.length);
    for (const u of p.upvals) out.int(u.index * 2 + (u.isLocal ? 1 : 0));
    const code = layout ? new Writer() : out;
    code.int(p.code.length);
    let lane = layout ? 1 + layout.int(126) : 0;
    if (layout) code.int(lane);
    for (let idx = 0; idx < p.code.length; idx++) {
      const [op, ...args] = p.code[idx];
      if (ARITY[op] !== args.length) throw Error('VantLite: invalid register record');
      let encoded;
      if (layout) {
        encoded = (opcodes[op] - 1 + lane) % 127 + 1;
        code.int(encoded);
        for (const slot of layout.order) if (slot <= args.length) code.int(args[slot - 1]);
        lane = (lane * 73 + encoded) % 127;
      } else {
        // Opcode en el alambre rotado por la lane de esta posicion (1-based).
        const l = (key.seed + (idx + 1) * key.step) % 127;
        encoded = ((perm[opcodes[op]] - 1 + l) % 127) + 1;
        code.int(encoded);
        // opMask (pilar VantVM): los operandos viajan enmascarados con una
        // fase que evoluciona por instruccion; el runtime des-enmascara al
        // fetch. Sin el seed/step del proto la spec estatica no lee nada.
        const m = (key.seed * 48271 + (idx + 1) * key.step * 69069) % 4294967296;
        for (const a of args) code.int((a + m) % 4294967296);
      }
    }
    if (layout) out.bytes(code.finish());
    out.int(p.protos.length);
    for (let ci = 0; ci < p.protos.length; ci++) {
      const child = p.protos[ci];
      const B = blocks[idOf.get(child)];
      // Idea 2+3: el record del hijo ya no son dos varints planos. Cuatro
      // campos {cs,id,off,len} (offset relativo a la region de bloques y
      // longitud: NADA de tabla central de lens), orden barajado por build
      // (derivado de la master, no viaja en el wire) y fase por campo.
      const order = recOrder4(masterKey);
      const cid = idOf.get(child);
      const f = { cs: B.hash, id: cid, off: offs ? offs[cid] : 0, len: B.plain.length };
      for (let j = 0; j < 4; j++) {
        const fld = FLD[order[j] - 1];
        wF32(out, (f[fld] + fieldPhase(masterKey, pid, order[j], ci + 1)) % 4294967296);
      }
    }
  }
  // Los ids van en pre-orden (padre antes que hijos), asi que recorrerlos al
  // reves construye cada bloque con los de sus hijos ya resueltos.
  // PASADA 1: medir (offsets en 0; ancho fijo => longitud exacta).
  const laneKeys = new Array(nid);
  for (let i = nid - 1; i >= 0; i--) {
    const p = byId[i];
    const w = new Writer();
    // La clave de lane se sortea UNA vez por proto y se reusa en la pasada 2:
    // con lanes distintas los operandos enmascarados cambian de ancho varint
    // y las longitudes medidas aqui ya no coinciden con las finales.
    laneKeys[i] = laneKey ? laneKey() : { seed: 0, step: 1 };
    protoRec(p, w, i, null, laneKeys[i]);
    blocks[i] = { plain: w.finish(), hash: 0 };
  }
  // Offsets RELATIVOS al inicio de la region de bloques (los bloques van en
  // orden de id; el runtime fija el inicio de la region tras leer los
  // records de programa, ahi queda vlPos). Sin tabla de lens central.
  blockOff = new Array(nid);
  {
    let acc = 0;
    for (let i = 0; i < nid; i++) { blockOff[i] = acc; acc += blocks[i].plain.length; }
  }
  // PASADA 2: escribir con offsets reales; el hash va sobre el contenido
  // final (los hashes solo aparecen en records de padres y de programas,
  // construidos despues en este mismo orden).
  for (let i = nid - 1; i >= 0; i--) {
    const p = byId[i];
    const w = new Writer();
    protoRec(p, w, i, blockOff, laneKeys[i]);
    blocks[i].plain = w.finish();
    blocks[i].hash = blockHash(blocks[i].plain);
  }
  // Claves derivadas en segunda pasada: todas las claves dependen del hash
  // del padre, que ya esta computado aqui. La raiz usa ph=0.
  for (let i = 0; i < nid; i++) {
    const par = parentOf.get(i);
    blocks[i].k = keyFor(masterKey, par === undefined ? 0 : blocks[par].hash, i, blocks[i].hash);
  }
  const recWire = [];
  wIntK(programs.length);
  for (let pi = 0; pi < programs.length; pi++) {
    const p = programs[pi];
    const B = blocks[idOf.get(p.proto)];
    recWire.push({ prog: pi });
    // Idea 2: nada plano. El flag viaja desplazado por su fase y los 4
    // campos del record en orden barajado con fase derivada de la master.
    const ph0 = fieldPhase(masterKey, pi, 0, 91);
    wByteK(((p.requireSuccess ? 1 : 0) + ph0) % 256);
    const order = recOrder4(masterKey);
    const fid = idOf.get(p.proto);
    const f = { cs: B.hash, id: fid, off: blockOff[fid], len: B.plain.length };
    recWire[pi] = { order: order.slice(), f: { ...f } };
    for (let j = 0; j < 4; j++) {
      const fld = FLD[order[j] - 1];
      wF32(out, (f[fld] + fieldPhase(masterKey, pi, order[j], 91)) % 4294967296);
    }
  }
  for (let i = 0; i < nid; i++) {
    const enc = encBlock(blocks[i].plain, blocks[i].k);
    for (const b of enc) out.byte(b);
  }
  const data = out.finish();
  if (process.env.VL_PACK_DBG) {
    writeFileSync('/tmp/vl_pack_dbg.json', JSON.stringify({
      masterKey, SC, pool: pool.map((c) => (Buffer.isBuffer(c) ? '<buf>' : String(c))),
      ks: ksTrace,
      blocks: blocks.map((b) => b.plain.length), hashes: blocks.map((b) => b.hash), offs: blockOff, master: masterKey,
      recs: recWire,
      bytes: Buffer.from(data).toString('base64'),
    }));
  }
  return { bytes: data, constants: pool.length };
}

// Bounded-window LZSS. Hash chains use a fixed ring, not one JS object per byte.
// Compress BEFORE encryption. Random/high-entropy images can stay uncompressed.
function compress(input) {
  const head = new Int32Array(65536).fill(-1),
    prev = new Int32Array(4096).fill(-1);
  const out = Buffer.allocUnsafe(
    input.length + Math.ceil(input.length / 8) + 8,
  );
  let at = 0,
    i = 0;
  const hash = (p) =>
    ((input[p] * 251 + input[p + 1]) * 251 + input[p + 2]) & 65535;
  const add = (p) => {
    if (p + 2 >= input.length) return;
    const h = hash(p);
    prev[p & 4095] = head[h];
    head[h] = p;
  };
  while (i < input.length) {
    const flags = at++;
    let mask = 0;
    for (let bit = 1; bit <= 128 && i < input.length; bit *= 2) {
      let length = 0,
        distance = 0;
      if (i + 2 < input.length) {
        let p = head[hash(i)],
          tries = 0;
        while (p >= 0 && i - p <= 4095 && tries++ < 48) {
          let n = 0;
          while (
            n < 18 &&
            i + n < input.length &&
            input[p + n] === input[i + n]
          )
            n++;
          if (n > length && n >= 3) {
            length = n;
            distance = i - p;
            if (n === 18) break;
          }
          const next = prev[p & 4095];
          if (next >= p) break;
          p = next;
        }
      }
      if (length >= 3) {
        mask += bit;
        const word = (distance - 1) * 16 + length - 3;
        out[at++] = word >>> 8;
        out[at++] = word & 255;
        for (let n = 0; n < length; n++) add(i++);
      } else {
        out[at++] = input[i];
        add(i++);
      }
    }
    out[flags] = mask;
  }
  return out.subarray(0, at);
}
function decompress(data, expected) {
  if (
    !Number.isSafeInteger(expected) ||
    expected < 0 ||
    expected > 128 * 1024 * 1024
  )
    throw Error('Invalid LZ size');
  const out = Buffer.allocUnsafe(expected);
  let i = 0,
    n = 0;
  while (i < data.length) {
    const flags = data[i++];
    if (i === data.length) throw Error('Invalid LZ image');
    for (let bit = 1; bit <= 128 && i < data.length; bit *= 2) {
      if (flags & bit) {
        if (i + 1 >= data.length) throw Error('Invalid LZ image');
        const word = data[i++] * 256 + data[i++],
          d = (word >>> 4) + 1,
          len = (word & 15) + 3;
        if (d > n || n + len > expected) throw Error('Invalid LZ image');
        for (let k = 0; k < len; k++) {
          out[n] = out[n - d];
          n++;
        }
      } else {
        if (n >= expected) throw Error('Invalid LZ image');
        out[n++] = data[i++];
      }
    }
  }
  if (n !== expected) throw Error('Invalid LZ length');
  return out;
}
const inflateLua = String.raw`local function vlInflate(vlInput,vlExpected,vlChars)
  local vlByte,vlFloor=string.byte,math.floor
  local vlOut,vlN,vlAt,vlLen={},0,1,#vlInput
  while vlAt<=vlLen do
    local vlFlags=vlByte(vlInput,vlAt) vlAt=vlAt+1
    if vlAt>vlLen then error(__VLDAM__,0) end
    for vlIndex=1,8 do
      if vlAt>vlLen then break end
      if vlFlags%2==1 then
        local vlHi,vlLo=vlByte(vlInput,vlAt,vlAt+1) vlAt=vlAt+2
        if not vlLo then error(__VLDAM__,0) end
        local vlWord=vlHi*256+vlLo
        local vlDistance,vlLength=vlFloor(vlWord/16)+1,vlWord%16+3
        if vlDistance>vlN or vlN+vlLength>vlExpected then error(__VLDAM__,0) end
        for vlJ=1,vlLength do vlN=vlN+1 vlOut[vlN]=vlOut[vlN-vlDistance] end
      else
        vlN=vlN+1 if vlN>vlExpected then error(__VLDAM__,0) end
        vlOut[vlN]=vlChars[vlByte(vlInput,vlAt)] vlAt=vlAt+1
      end
      vlFlags=vlFloor(vlFlags/2)
    end
  end
  if vlN~=vlExpected then error(__VLDAM__,0) end
  return table.concat(vlOut)
end`;

export { encode };
export { compress };
export { decompress };
export { inflateLua };
