// Validacion de loops estructurados, listo pa cuando se reintegren las flow
// factories (hoy estan apagadas en el motor; este modulo no tiene llamadores).
// Reglas tomadas del analisis del motor de respaldo: solo regiones con una
// entrada y una salida, anidadas de verdad; cualquier edge que entre al medio
// de un loop o salga a un punto que no sea su salida se rechaza. Si algo no
// pasa, la factory que lo invoca cae a su respaldo general.
//
// Entrada: { size, outgoing, loops }
//   size      numero de posiciones del CFG (1..size)
//   outgoing  (pc) => array de objetivos (enteros 1..size, o exit)
//   loops     [{ start, tail, exit, kind? }] en orden cualquiera
// Salida: { ok: true } | { ok: false, reason }
export function validateLoops({ size, outgoing, loops, maxLoops = 128 }) {
  try {
    if (!Array.isArray(loops) || loops.length === 0) return { ok: false, reason: 'sin loops' };
    if (loops.length > maxLoops) return { ok: false, reason: 'demasiados loops' };
    for (const L of loops) {
      if (!Number.isInteger(L.start) || !Number.isInteger(L.tail) || !Number.isInteger(L.exit)) {
        return { ok: false, reason: 'limites de loop no enteros' };
      }
      if (L.start < 1 || L.tail > size || L.exit > size + 1 || L.start > L.tail + 1) {
        return { ok: false, reason: 'limites de loop invalidos' };
      }
    }
    // Anidamiento propio: orden por inicio y pila; un loop nunca debe salirse
    // del cuerpo de su padre (regiones que se traslapan o cruzan = rechazo).
    const active = [...loops].sort((a, b) => a.start - b.start || b.tail - a.tail);
    const stack = [];
    for (const L of active) {
      while (stack.length && L.start > stack[stack.length - 1].tail) stack.pop();
      const parent = stack[stack.length - 1] || null;
      L._parent = parent;
      if (parent && L.tail >= parent.tail) return { ok: false, reason: 'regiones de loop traslapadas' };
      stack.push(L);
    }
    // Una sola entrada y una sola salida: cada edge del CFG debe respetar la
    // frontera de cada loop. O(posiciones x loops), igual que el original.
    for (const L of active) {
      for (let pc = 1; pc <= size; pc++) {
        const inside = pc >= L.start && pc <= L.tail;
        for (const target of outgoing(pc)) {
          const enters = target >= L.start && target <= L.tail;
          if ((!inside && enters && target !== L.start) || (inside && !enters && target !== L.exit)) {
            return { ok: false, reason: 'edge no-lexico en loop' };
          }
        }
      }
    }
    return { ok: true, loops: active };
  } catch (err) {
    return { ok: false, reason: (err && err.message) || 'validacion fallo' };
  }
}
