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
function constantKey(c) {
  return c == null
    ? 'nil'
    : Buffer.isBuffer(c)
      ? 's:' + c.toString('hex')
      : typeof c === 'string'
        ? 's:' + Buffer.from(c).toString('hex')
        : typeof c + ':' + String(c);
}
function encode(programs, templates, opcodes, layout = null, laneKey = null, strKey = 0, masterKey = 0) {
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
  // El magic viaja codificado con STRK: un dump de la imagen no ve el
  // formato del motor en claro.
  for (const b of Buffer.from(layout ? 'VLR2' : 'VLR5')) out.byte((b + strKey) % 256);
  out.int(templates.length);
  for (const t of templates) out.bytes(encBytes(Buffer.from(t)));
  out.int(pool.length);
  for (const c of pool) {
    if (c == null) out.byte(0);
    else if (typeof c === 'boolean') {
      out.byte(c ? 2 : 1);
    } else if (typeof c === 'number') {
      // Numeric specialization: integral constants ride a zigzag varint
      // (pool tag 6) so the runtime decodes them with one integer read
      // instead of allocating a string and calling tonumber.
      if (
        Number.isInteger(c) &&
        !Object.is(c, -0) &&
        Math.abs(c) <= 2147483647
      ) {
        out.byte(6);
        out.int(c >= 0 ? c * 2 : -c * 2 - 1);
      } else {
        out.byte(3);
        out.bytes(encBytes(Buffer.from(
          c === Infinity ? '1e999' : c === -Infinity ? '-1e999' : String(c),
        )));
      }
    } else {
      out.byte(typeof c === 'bigint' ? 5 : 4);
      out.bytes(encBytes(Buffer.isBuffer(c) ? c : Buffer.from(String(c))));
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
  const keyFor = (m, ph, id) => ({
    z: (m * 48271 + ph * 69069 + id * 2654435761) % 4294967296,
    mul: 1 + 2 * ((ph + id * 977 + m) % 524286),
    add: (m + ph * 33 + id * 40503) % 4294967296,
  });
  const blocks = [];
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
  function protoRec(p, out) {
    out.int(p.nativeIndex || 0);
    out.int(p.params);
    out.byte(p.isVararg ? 1 : 0);
    out.int(p.maxRegs);
    // Lane evolution (estilo KMR2): cada proto lleva su propia clave de lane
    // (seed, step) escrita en la imagen; el opcode en el alambre de la
    // instruccion i es el opcode semantico rotado por la lane de su posicion,
    // asi que el dispatch en efecto cambia mientras el programa avanza y una
    // spec estatica sin las claves por build no decodifica nada.
    const key = laneKey ? laneKey() : { seed: 0, step: 1 };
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
        encoded = ((opcodes[op] - 1 + l) % 127) + 1;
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
    for (const child of p.protos) {
      const B = blocks[idOf.get(child)];
      out.int(B.hash);
      out.int(idOf.get(child));
    }
  }
  // Los ids van en pre-orden (padre antes que hijos), asi que recorrerlos al
  // reves construye cada bloque con los de sus hijos ya resueltos.
  for (let i = nid - 1; i >= 0; i--) {
    const p = byId[i];
    const w = new Writer();
    protoRec(p, w);
    const plain = w.finish();
    blocks[i] = { plain, hash: blockHash(plain) };
  }
  // Claves derivadas en segunda pasada: todas las claves dependen del hash
  // del padre, que ya esta computado aqui. La raiz usa ph=0.
  for (let i = 0; i < nid; i++) {
    const par = parentOf.get(i);
    blocks[i].k = keyFor(masterKey, par === undefined ? 0 : blocks[par].hash, i);
  }
  out.int(programs.length);
  for (const p of programs) {
    out.byte(p.requireSuccess ? 1 : 0);
    const B = blocks[idOf.get(p.proto)];
    out.int(B.hash);
    out.int(idOf.get(p.proto));
  }
  out.int(nid);
  for (let i = 0; i < nid; i++) {
    // Tamano de cada bloque en varint, cada byte codificado con la STRK.
    let n = blocks[i].plain.length;
    const vb = [];
    while (n >= 128) { vb.push((n % 128) | 128); n = Math.floor(n / 128); }
    vb.push(n);
    for (const b of vb) out.byte((b + strKey) % 256);
  }
  for (let i = 0; i < nid; i++) {
    const enc = encBlock(blocks[i].plain, blocks[i].k);
    for (const b of enc) out.byte(b);
  }
  return { bytes: out.finish(), constants: pool.length };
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
