'use strict';

// Kingmor's compact register-image container: KMR2 adds prototype code lanes
// and permuted operands; the no-layout API retains KMR1 compatibility. Both use
// variable-arity records, pooled constants/upvalues and a per-build opcode map.
// Neither is the retired four-word/permuted stack-machine image.
const { ARITY } = require('./kingmor-register');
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
      throw Error('Kingmor: invalid image operand');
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
function constantKey(c) {
  return c == null
    ? 'nil'
    : Buffer.isBuffer(c)
      ? 's:' + c.toString('hex')
      : typeof c === 'string'
        ? 's:' + Buffer.from(c).toString('hex')
        : typeof c + ':' + String(c);
}
function encode(programs, templates, opcodes, layout = null) {
  const out = new Writer(),
    pool = [],
    indices = new Map();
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
  for (const b of Buffer.from(layout ? 'KMR2' : 'KMR1')) out.byte(b);
  out.int(templates.length);
  for (const t of templates) out.bytes(Buffer.from(t));
  out.int(pool.length);
  for (const c of pool) {
    if (c == null) out.byte(0);
    else if (typeof c === 'boolean') {
      out.byte(c ? 2 : 1);
    } else if (typeof c === 'number') {
      out.byte(3);
      out.bytes(
        Buffer.from(
          c === Infinity ? '1e999' : c === -Infinity ? '-1e999' : String(c),
        ),
      );
    } else {
      out.byte(typeof c === 'bigint' ? 5 : 4);
      out.bytes(Buffer.isBuffer(c) ? c : Buffer.from(String(c)));
    }
  }
  function proto(p) {
    out.int(p.nativeIndex || 0);
    out.int(p.params);
    out.byte(p.isVararg ? 1 : 0);
    out.int(p.maxRegs);
    out.int(p.consts.length);
    for (const c of p.consts) out.int(intern(c));
    out.int(p.upvals.length);
    for (const u of p.upvals) out.int(u.index * 2 + (u.isLocal ? 1 : 0));
    const code = layout ? new Writer() : out;
    code.int(p.code.length);
    let lane = layout ? 1 + layout.int(126) : 0;
    if (layout) code.int(lane);
    for (const [op, ...args] of p.code) {
      if (ARITY[op] !== args.length) throw Error('Kingmor: invalid register record');
      const encoded = layout ? (opcodes[op] - 1 + lane) % 127 + 1 : opcodes[op];
      code.int(encoded);
      if (layout) {
        for (const slot of layout.order) if (slot <= args.length) code.int(args[slot - 1]);
        lane = (lane * 73 + encoded) % 127;
      } else for (const a of args) code.int(a);
    }
    if (layout) out.bytes(code.finish());
    out.int(p.protos.length);
    for (const child of p.protos) proto(child);
  }
  out.int(programs.length);
  for (const p of programs) {
    out.byte(p.requireSuccess ? 1 : 0);
    proto(p.proto);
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
const inflateLua = String.raw`local function kmInflate(kmInput,kmExpected,kmChars)
  local kmByte,kmFloor=string.byte,math.floor
  local kmOut,kmN,kmAt,kmLen={},0,1,#kmInput
  while kmAt<=kmLen do
    local kmFlags=kmByte(kmInput,kmAt) kmAt=kmAt+1
    if kmAt>kmLen then error("[Kingmor] Damaged image",0) end
    for kmIndex=1,8 do
      if kmAt>kmLen then break end
      if kmFlags%2==1 then
        local kmHi,kmLo=kmByte(kmInput,kmAt,kmAt+1) kmAt=kmAt+2
        if not kmLo then error("[Kingmor] Damaged image",0) end
        local kmWord=kmHi*256+kmLo
        local kmDistance,kmLength=kmFloor(kmWord/16)+1,kmWord%16+3
        if kmDistance>kmN or kmN+kmLength>kmExpected then error("[Kingmor] Damaged image",0) end
        for kmJ=1,kmLength do kmN=kmN+1 kmOut[kmN]=kmOut[kmN-kmDistance] end
      else
        kmN=kmN+1 if kmN>kmExpected then error("[Kingmor] Damaged image",0) end
        kmOut[kmN]=kmChars[kmByte(kmInput,kmAt)] kmAt=kmAt+1
      end
      kmFlags=kmFloor(kmFlags/2)
    end
  end
  if kmN~=kmExpected then error("[Kingmor] Damaged image",0) end
  return table.concat(kmOut)
end`;
module.exports = { encode, compress, decompress, inflateLua };
