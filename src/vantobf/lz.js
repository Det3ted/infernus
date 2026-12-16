// LZSS para el blob de datos del VM: ventana 12 bits (1..4096), largo 4 bits (3..18).
// Formato: 'VLZ1' + largo original LE (4 bytes) + stream LZSS (byte de flags por 8 items,
// bit=0 literal 1 byte, bit=1 match de 2 bytes: off-1 en 12 bits, len-3 en 4 bits).
// El decoder va dentro del motor del Ofuscador y usa solo aritmetica (sin bit32),
// asi que funciona en cualquier executor.
export function lzEncode(src) {
  const n = src.length;
  const b = new Uint8Array(n);
  for (let i = 0; i < n; i++) b[i] = src.charCodeAt(i) & 255;
  const out = [86, 76, 90, 49]; // 'VLZ1'
  out.push(n & 255, (n >>> 8) & 255, (n >>> 16) & 255, (n >>> 24) & 255);
  const WIN = 4096, MINL = 3, MAXL = 18;
  const HEAD = new Map(); // clave 3 bytes -> cadena de posiciones (mas reciente primero)
  let flags = 0, bit = 0, groupStart = -1;
  let i = 0;
  while (i < n) {
    let bestLen = 0, bestOff = 0;
    if (i + MINL <= n) {
      const key = b[i] | (b[i + 1] << 8) | (b[i + 2] << 16);
      let cand = HEAD.get(key);
      let tries = 0;
      while (cand !== undefined && tries < 64) {
        const off = i - cand.pos;
        if (off > WIN) break; // la cadena va de mas reciente a mas vieja
        const maxl = Math.min(MAXL, n - i);
        let l = 0;
        while (l < maxl && b[cand.pos + l] === b[i + l]) l++;
        if (l > bestLen) { bestLen = l; bestOff = off; if (l >= MAXL) break; }
        cand = cand.prev;
        tries++;
      }
      HEAD.set(key, { pos: i, prev: HEAD.get(key) });
    }
    if (groupStart < 0) { groupStart = out.length; out.push(0); }
    if (bestLen >= MINL) {
      flags |= (1 << bit);
      const o = bestOff - 1;
      out.push(o & 255, ((o >> 8) << 4) | (bestLen - MINL));
      i += bestLen;
    } else {
      out.push(b[i]);
      i++;
    }
    bit++;
    if (bit === 8) { out[groupStart] = flags; flags = 0; bit = 0; groupStart = -1; }
  }
  if (groupStart >= 0) out[groupStart] = flags;
  return Buffer.from(out).toString('latin1');
}
