import crypto from 'node:crypto';
const cipher = (function(){
//  - all Lua code portable: Lua 5.1 / Luau, no bit32 required
// ============================================================

function makeRng(seedBuf) {
  let ctr = 0;
  let buf = Buffer.alloc(0);
  let pos = 0;
  return function nextBytes(n) {
    if (!seedBuf) return crypto.randomBytes(n);
    const out = Buffer.allocUnsafe(n);
    for (let i = 0; i < n; i++) {
      if (pos >= buf.length) {
        const c = Buffer.alloc(4);
        c.writeUInt32BE(ctr++, 0);
        buf = crypto.createHash('sha256').update(seedBuf).update(c).digest();
        pos = 0;
      }
      out[i] = buf[pos++];
    }
    return out;
  };
}

function u32(nextBytes) { return nextBytes(4).readUInt32BE(0) >>> 0; }

function shuffled(arr, nextBytes) {
  const a = arr.slice();
  for (let i = a.length - 1; i > 0; i--) {
    const j = u32(nextBytes) % (i + 1);
    const t = a[i]; a[i] = a[j]; a[j] = t;
  }
  return a;
}

const B64_SAFE = 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_';

/** Build one cipher keyset. Every build gets its own tables. */
function makeCipher(nextBytes) {
  const key = Array.from(nextBytes(32));
  const sbox = shuffled(Array.from({ length: 256 }, (_, i) => i), nextBytes);
  const alpha = shuffled(B64_SAFE.split(''), nextBytes).join('');
  // MUL < 2^20 keeps MUL*state exact in IEEE doubles (2^52) on the Lua side.
  let mul = (u32(nextBytes) % (1 << 20)) | 1;
  if (mul < 3) mul = 3;
  let add = u32(nextBytes) | 1;
  const seed = u32(nextBytes);
  const salt = u32(nextBytes) % (1 << 24);
  const ch0 = nextBytes(1)[0];
  return { key, sbox, alpha, mul, add, seed, salt, ch0 };
}

/** Encrypt bytes: out[i] = SBOX[(p + ks) % 256], ks chained on previous ciphertext. */
function encrypt(plain, cfg) {
  const out = Buffer.allocUnsafe(plain.length);
  let st = cfg.seed >>> 0;
  let prev = cfg.ch0 & 255;
  for (let i = 0; i < plain.length; i++) {
    st = (Math.imul(cfg.mul, st) + cfg.add) >>> 0;
    const dr = (((i + 1) * 113 + cfg.salt) % 256);
    const ks = ((st % 256) + cfg.key[i % 32] + dr + prev) % 256;
    const c = cfg.sbox[(plain[i] + ks) % 256];
    out[i] = c;
    prev = c;
  }
  return out;
}

/** Reference decryptor used by the tests (same maths as the Lua code). */
function decrypt(enc, cfg) {
  const inv = new Array(256);
  for (let i = 0; i < 256; i++) inv[cfg.sbox[i]] = i;
  const out = Buffer.allocUnsafe(enc.length);
  let st = cfg.seed >>> 0;
  let prev = cfg.ch0 & 255;
  let h = 0;
  for (let i = 0; i < enc.length; i++) {
    st = (Math.imul(cfg.mul, st) + cfg.add) >>> 0;
    const dr = (((i + 1) * 113 + cfg.salt) % 256);
    const c = enc[i];
    const ks = ((st % 256) + cfg.key[i % 32] + dr + prev) % 256;
    prev = c;
    const p = ((inv[c] - ks) % 256 + 256) % 256;
    out[i] = p;
    h = (h * 33 + p) % 4294967296;
  }
  return { bytes: out, hash: h };
}

/** Rolling hash (must match the Lua `hh` accumulator). */
function rollingHash(bytes) {
  let h = 0;
  for (let i = 0; i < bytes.length; i++) h = (h * 33 + bytes[i]) % 4294967296;
  return h;
}

function b64encode(buf, alpha) {
  // Generated alphabets are ASCII. Writing directly into a byte buffer avoids
  // retaining a large tree of concatenated strings for multi-megabyte builds.
  // Keep the legacy behavior for unusual externally supplied alphabets.
  if (typeof alpha !== 'string' || alpha.length !== 64 || /[^\x00-\x7f]/.test(alpha)) {
    let out = '', i = 0;
    for (; i + 2 < buf.length; i += 3) {
      const n = (buf[i] << 16) | (buf[i + 1] << 8) | buf[i + 2];
      out += alpha[(n >>> 18) & 63] + alpha[(n >>> 12) & 63] + alpha[(n >>> 6) & 63] + alpha[n & 63];
    }
    const rest = buf.length - i;
    if (rest === 1) {
      const n = buf[i] << 16;
      out += alpha[(n >>> 18) & 63] + alpha[(n >>> 12) & 63];
    } else if (rest === 2) {
      const n = (buf[i] << 16) | (buf[i + 1] << 8);
      out += alpha[(n >>> 18) & 63] + alpha[(n >>> 12) & 63] + alpha[(n >>> 6) & 63];
    }
    return out;
  }
  const rest = buf.length % 3;
  const out = Buffer.allocUnsafe(Math.floor(buf.length / 3) * 4 + (rest ? rest + 1 : 0));
  let i = 0, j = 0;
  for (; i + 2 < buf.length; i += 3) {
    const n = (buf[i] << 16) | (buf[i + 1] << 8) | buf[i + 2];
    out[j++] = alpha.charCodeAt((n >>> 18) & 63);
    out[j++] = alpha.charCodeAt((n >>> 12) & 63);
    out[j++] = alpha.charCodeAt((n >>> 6) & 63);
    out[j++] = alpha.charCodeAt(n & 63);
  }
  if (rest) {
    const n = (buf[i] << 16) | (rest === 2 ? buf[i + 1] << 8 : 0);
    out[j++] = alpha.charCodeAt((n >>> 18) & 63);
    out[j++] = alpha.charCodeAt((n >>> 12) & 63);
    if (rest === 2) out[j++] = alpha.charCodeAt((n >>> 6) & 63);
  }
  return out.toString('ascii');
}

function b64decode(str, alpha) {
  const map = new Map();
  for (let i = 0; i < alpha.length; i++) map.set(alpha[i], i);
  const out = [];
  let acc = 0, bits = 0;
  for (const ch of str) {
    const v = map.get(ch);
    if (v === undefined) continue;
    acc = acc * 64 + v;
    bits += 6;
    if (bits >= 8) {
      bits -= 8;
      const d = Math.pow(2, bits);
      out.push(Math.floor(acc / d) % 256);
      acc = acc % d;
    }
  }
  return Buffer.from(out);
}

// ---------------- Lua source helpers ----------------

/** Escape a JS string as a Lua double-quoted literal (byte safe). */
function luaStr(s) {
  const text = String(s);
  // Cipher alphabets need no escaping. Avoid a byte-by-byte string rope for
  // large payloads while retaining the old UTF-8 escaping for all other text.
  if (!/["\\\x00-\x1f\x7f-\uffff]/.test(text)) return '"' + text + '"';
  let out = '"';
  for (const ch of Buffer.from(text, 'utf8')) {
    if (ch === 0x22) out += '\\"';
    else if (ch === 0x5c) out += '\\\\';
    else if (ch === 0x0a) out += '\\n';
    else if (ch === 0x0d) out += '\\r';
    else if (ch >= 32 && ch <= 126) out += String.fromCharCode(ch);
    else out += '\\' + String(ch).padStart(3, '0');
  }
  return out + '"';
}

/** Same but built from raw bytes (no UTF-8 re-encoding). */
function luaByteStr(bytes) {
  let out = '"';
  for (const ch of bytes) {
    if (ch === 0x22) out += '\\"';
    else if (ch === 0x5c) out += '\\\\';
    else if (ch === 0x0a) out += '\\n';
    else if (ch === 0x0d) out += '\\r';
    else if (ch >= 32 && ch <= 126) out += String.fromCharCode(ch);
    else out += '\\' + String(ch).padStart(3, '0');
  }
  return out + '"';
}

/** Obfuscate an integer as an arithmetic expression (always IEEE-exact). */
function numExpr(v, nextBytes) {
  v = Number(v) >>> 0;
  const r = nextBytes ? nextBytes(4).readUInt32BE(0) >>> 0 : 12345;
  const pick = r % 4;
  if (pick === 0) {
    const a = (r >>> 3) % 100000;
    return `(${a}+${(v - a + 0x100000000) % 0x100000000})%4294967296`;
  }
  if (pick === 1) {
    const hi = Math.floor(v / 65536);
    const lo = v % 65536;
    return `(${lo}+${hi}*65536)`;
  }
  if (pick === 2) {
    const a = (r >>> 7) % 65536;
    return `(${a}+${(v - a + 0x100000000) % 0x100000000})%4294967296`;
  }
  return String(v);
}

function invMod(a, m) {
  // modular inverse mod 2^32 for odd a (extended euclid)
  let [old_r, r] = [a % m, m];
  let [old_s, s] = [1, 0];
  while (r !== 0) {
    const q = Math.floor(old_r / r);
    [old_r, r] = [r, old_r - q * r];
    [old_s, s] = [s, old_s - q * s];
  }
  if (old_r !== 1) return null;
  return ((old_s % m) + m) % m;
}

/** Split a literal into concatenated pieces so no full string is visible statically. */
function splitStr(lit, parts) {
  if (parts <= 1 || lit.length < 8) return luaStr(lit);
  const chunk = Math.ceil(lit.length / parts);
  const pieces = [];
  for (let i = 0; i < lit.length; i += chunk) pieces.push(lit.slice(i, i + chunk));
  return pieces.map((p) => luaStr(p)).join(' .. ');
}

/** Per-cipher inverse S-box table (each cipher has its own S-box). */
function luaInvSbox(cfg, name, sName) {
  // La tabla inversa llega como numeros por build (misma tecnica que las
  // strings): en el output no queda ninguna cadena larga del motor.
  const src = cfg.sboxEnc
    ? `${sName}({${cfg.sboxEnc.map((v) => obfNum(cfg, v)).join(',')}})`
    : luaByteStr(cfg.sbox);
  return `
local ${name}={}
do
  local t=${src}
  for i=1,256 do ${name}[string.byte(t,i)]=i-1 end
end`;
}

/** Number as build-specific arithmetic expression when the cipher asks for it. */
function obfNum(cfg, v) {
  return cfg && cfg.obf ? cfg.obf(v) : String(v);
}

/** Generate a specialised, fast Lua decryptor function. */
function localNames(seed, list) {
  // deterministic per build (seed = chunk ids) but different in every output
  let h = 0;
  for (const ch of String(seed || 'x')) h = (h * 31 + ch.charCodeAt(0)) & 0xffffff;
  const out = {};
  const used = new Set();
  for (const k of list) {
    let n;
    let guard = 0;
    do {
      h = (h * 1103515245 + 12345) & 0xffffff;
      n = '_' + (h % 46656).toString(36) + (guard++ % 3 === 0 ? '' : (h % 7).toString(36));
    } while (used.has(n));
    used.add(n);
    out[k] = n;
  }
  return out;
}

function applyLocals(text, map) {
  if (!map) return text;
  const keys = Object.keys(map);
  if (!keys.length) return text;
  const re = new RegExp('\\b(' + keys.join('|') + ')\\b', 'g');
  return text.replace(re, (m) => map[m] || m);
}

function luaDecryptFn(name, cfg, names) {
  // Idea 13: TODO numero del descifrador viaja como expresion por build
  // (K, estados y constantes del LCG): el output no guarda la clave como
  // literales reconocibles.
  const keyTbl = cfg.key.map((v) => obfNum(cfg, v)).join(',');
  // Only the low byte of the 32-bit LCG contributes to the keystream. Its
  // recurrence is identical modulo 256, so keep the existing wire format but
  // avoid large-number remainder operations for every decrypted byte.
  return `
local function ${name}(S)
  local st,prev=${obfNum(cfg, cfg.seed % 256)},${obfNum(cfg, cfg.ch0)}
  local out,hh={},0
  local P,A,d=${obfNum(cfg, cfg.mul % 256)},${obfNum(cfg, ((cfg.add % 256) + 256) % 256)},${obfNum(cfg, cfg.salt % 256)}
  local K={${keyTbl}}
  local byte,inv,chr=string.byte,${names.INV},${names.CHR}
  for i=1,#S do
    st=(P*st+A)%256
    d=(d+113)%256
    local c=byte(S,i)
    local p=(inv[c]-st-K[((i-1)%32)+1]-d-prev)%256
    prev=c
    hh=(hh*33+p)%4294967296
    out[i]=chr[p]
  end
  return table.concat(out),hh
end`;
}

/** Shared Lua tables: char table + custom base64 alphabet/decoder. */
function luaTables(cfg, names) {
  return `
local ${names.CHR}={}
for i=0,255 do ${names.CHR}[i]=string.char(i) end
local ${names.AL}={}
do
  local a=${cfg.alphaEnc ? `${names.S}({${cfg.alphaEnc.map((v) => obfNum(cfg, v)).join(',')}})` : splitStr(cfg.alpha, 2)}
  for i=1,#a do ${names.AL}[string.byte(a,i)]=i-1 end
end
local function ${names.B64}(s)
  local out,n={},0
  local byte,floor=string.byte,math.floor
  local len=#s
  local i=1
  while i+3<=len do
    local c1,c2,c3,c4=byte(s,i,i+3)
    local a,b,c,d=${names.AL}[c1],${names.AL}[c2],${names.AL}[c3],${names.AL}[c4]
    if a==nil or b==nil or c==nil or d==nil then break end
    local v=a*262144+b*4096+c*64+d
    out[n+1]=${names.CHR}[floor(v/65536)]
    out[n+2]=${names.CHR}[floor(v/256)%256]
    out[n+3]=${names.CHR}[v%256]
    n=n+3
    i=i+4
  end
  if i+3<=len then
    out,n={},0
    local acc,bits=0,0
    for j=1,len do
      local v=${names.AL}[byte(s,j)]
      if v then
        acc=acc*64+v
        bits=bits+6
        if bits>=8 then
          bits=bits-8
          local d={1,2,4,8,16,32,64,128}[bits+1]
          n=n+1
          out[n]=${names.CHR}[floor(acc/d)%256]
          acc=acc%d
        end
      end
    end
    return table.concat(out)
  end
  local acc,bits=0,0
  for j=i,len do
    local v=${names.AL}[byte(s,j)]
    if v then
      acc=acc*64+v
      bits=bits+6
      if bits>=8 then
        bits=bits-8
        local d={1,2,4,8,16,32,64,128}[bits+1]
        n=n+1
        out[n]=${names.CHR}[floor(acc/d)%256]
        acc=acc%d
      end
    end
  end
  return table.concat(out)
end`;
}


/** Single-pass double-layer decryptor: undoes B then A in one loop (2x faster). */
function luaDecrypt2(name, cfgA, cfgB, names) {
  const ka = cfgA.key.join(',');
  const kb = cfgB.key.join(',');
  const low = (n) => ((n % 256) + 256) % 256;
  return `
local function ${name}(S)
  local sa,pa=${low(cfgA.seed)},${cfgA.ch0}
  local sb,pb=${low(cfgB.seed)},${cfgB.ch0}
  local MA,AA,da=${low(cfgA.mul)},${low(cfgA.add)},${low(cfgA.salt)}
  local MB,AB,db=${low(cfgB.mul)},${low(cfgB.add)},${low(cfgB.salt)}
  local KA={${ka}}
  local KB={${kb}}
  local out,hh={},0
  local byte,inva,invb,chr=string.byte,${names.INVA},${names.INVB},${names.CHR}
  for i=1,#S do
    local c=byte(S,i)
    local k=((i-1)%32)+1
    da=(da+113)%256
    db=(db+113)%256
    sb=(MB*sb+AB)%256
    local mid=(invb[c]-sb-KB[k]-db-pb)%256
    pb=c
    sa=(MA*sa+AA)%256
    local p=(inva[mid]-sa-KA[k]-da-pa)%256
    pa=mid
    hh=(hh*33+p)%4294967296
    out[i]=chr[p]
  end
  return table.concat(out),hh
end`;
}


  return { makeRng, makeCipher, encrypt, decrypt, rollingHash, b64encode, b64decode,
    luaStr, luaByteStr, numExpr, splitStr, luaDecryptFn, luaDecrypt2, luaTables,
    luaInvSbox, shuffled, u32 };
  })();

export default cipher;
