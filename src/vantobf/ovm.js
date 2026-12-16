// VM dentro de VM: capa exterior que despacha estados por una tabla construida en
// runtime y genera la clave de flujo que desenmascara el blob antes del LZ.
// El orden de estados y las constantes de cada chunk viven en la tabla, nunca inline.
export function maskBytes(data, seed) {
  const M = 67108864;
  const A0 = 1 + 2 * (seed % 8388607);
  const B0 = 1 + (seed * 7919) % 16777213;
  const S0 = 1 + ((seed % 65536) * 40503) % 67108863;
  const T = [];
  let x = S0;
  for (let i = 1; i <= 56; i++) { x = (x * A0 + B0) % M; T.push(x); }
  const ord = [];
  for (let j = 1; j <= 12; j++) ord.push(j);
  for (let j = 12; j >= 2; j--) { x = (x * A0 + B0) % M; const k = 1 + (x % j); const t = ord[j - 1]; ord[j - 1] = ord[k - 1]; ord[k - 1] = t; }
  const tt = (i) => T[i - 1];
  const src = Buffer.from(data, 'latin1');
  const n = src.length;
  const out = Buffer.alloc(n);
  let s = tt(1);
  let pos = 0, c = 0;
  while (pos < n) {
    const row = ord[c % 12];
    const a = 1 + tt(row * 4 - 2) % 65536;
    const b = 1 + tt(row * 4 - 1) % 65536;
    const lim = Math.min(pos + 96, n);
    while (pos < lim) {
      s = (s * a + b) % M;
      out[pos] = (src[pos] + (s % 256)) % 256;
      pos++;
    }
    c++;
  }
  return out.toString('latin1');
}

export function ovmIifeLua(seed, innerExpr) {
  const M = 67108864;
  const A0 = 1 + 2 * (seed % 8388607);
  const B0 = 1 + (seed * 7919) % 16777213;
  const S0 = 1 + ((seed % 65536) * 40503) % 67108863;
  return 'local _blob = (function(_b) local _M=' + M + ' local _T={} local _x=' + S0 + ' local _i=1 while _i<=56 do _x=(_x*' + A0 + '+' + B0 + ')%_M _T[_i]=_x _i=_i+1 end local _o={} for _j=1,12 do _o[_j]=_j end for _j=12,2,-1 do _x=(_x*' + A0 + '+' + B0 + ')%_M local _k=1+(_x%_j) local _t=_o[_j] _o[_j]=_o[_k] _o[_k]=_t end local _n=#_b local _ob={} local _pos=1 local _s=_T[1] local _c=0 while _pos<=_n do local _row=_o[1+(_c%12)] local _a=1+(_T[_row*4-2]%65536) local _bb=1+(_T[_row*4-1]%65536) local _lim=_pos+95 if _lim>_n then _lim=_n end while _pos<=_lim do _s=(_s*_a+_bb)%_M _ob[_pos]=string.char((string.byte(_b,_pos)-_s%256)%256) _pos=_pos+1 end _c=_c+1 end return table.concat(_ob) end)(' + innerExpr + ')';
}
