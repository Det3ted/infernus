'use strict';

// Recover lexical loops from VERIFIED expression IR, not from user text. Only
// single-entry, single-exit, properly nested regions are accepted. All other
// CFGs retain kingmor-native's general block dispatcher and register fallback.
// The emitter removes backedges before computing postdominator joins, so a
// branch in an entity scan no longer dispatches on pc every iteration.
module.exports = function structureLoops({code, consts, O, heights, leaders, fragments, outgoing}) {
  const n = code.length, loops = [], handled = new Set();
  const r = i => 'r' + i, s = i => 's' + i;
  const slots = (fn, start, width) => Array.from({length: width}, (_, i) => fn(start + i)).join(',');
  const sequence = (lo, hi) => {
    const lines = [];
    for (let pc = lo; pc <= hi; pc++) if (heights[pc] >= 0) lines.push(fragments.get(pc) || '');
    return lines.filter(Boolean).join('\n');
  };
  for (let pc = 1; pc <= n; pc++) {
    const [op, a, b] = code[pc - 1];
    if (op === O.FORPREP && b > pc + 1) {
      const tail = b - 1, latch = code[tail - 1];
      if (latch && latch[0] === O.FORLOOP && latch[1] === a && latch[2] === pc + 1 && latch[3] === code[pc - 1][3]) {
        loops.push({kind: 'numeric', start: pc, tail, exit: b});
        handled.add(tail);
      }
    } else if (op === O.JMP && a > pc) {
      const check = code[a - 1];
      if (check && [O.TFORCALL, O.TFORCALLC].includes(check[0]) && check[3] === pc + 1) {
        loops.push({kind: 'iterator', start: pc, tail: a, exit: a + 1});
        handled.add(a);
      }
    }
  }
  for (let pc = 1; pc <= n; pc++) {
    const [op, target] = code[pc - 1];
    if (!handled.has(pc) && [O.JMP, O.JMPF].includes(op) && target <= pc) {
      loops.push({kind: 'plain', start: target, tail: pc, exit: pc + 1});
    }
  }
  const active = loops.filter(loop => heights[loop.start] >= 0)
    .sort((a, b) => a.start - b.start || b.tail - a.tail);
  if (!active.length || active.length > 128) return null;
  try {
    const stack = [];
    for (const loop of active) {
      if (loop.start < 1 || loop.tail > n) throw Error('Invalid loop bounds');
      while (stack.length && loop.start > stack.at(-1).tail) stack.pop();
      loop.parent = stack.at(-1);
      if (loop.parent && loop.tail >= loop.parent.tail) {
        throw Error('Overlapping loop regions');
      }
      stack.push(loop);
      // Reject extra entry edges, or an exit that would have to jump to a
      // different outer statement. Do not rely on the source compiler being
      // the only possible producer of these instructions.
      for (let pc = 1; pc <= n; pc++) {
        if (heights[pc] < 0) continue;
        const inside = pc >= loop.start && pc <= loop.tail;
        for (const [target] of outgoing(pc, heights[pc])) {
          const enters = target >= loop.start && target <= loop.tail;
          if (!inside && enters && target !== loop.start || inside && !enters && target !== loop.exit) {
            throw Error('Non-lexical loop edge');
          }
        }
      }
    }
    const starts = new Set(leaders);
    for (const loop of active) {
      starts.add(loop.start); starts.add(loop.tail); starts.add(loop.exit);
      if (loop.kind !== 'plain') starts.add(loop.start + 1);
    }
    const ordered = [...starts].filter(pc => pc >= 1 && pc <= n && heights[pc] >= 0).sort((a, b) => a - b);
    if (ordered.length > 512) return null;
    const blocks = new Map();
    for (let i = 0; i < ordered.length; i++) {
      const start = ordered[i];
      let end = (ordered[i + 1] || n + 1) - 1;
      while (end > start && heights[end] < 0) end--;
      blocks.set(start, {start, end});
    }
    const DONE = 'done', BREAK = 'break', CONTINUE = 'continue';
    let budget = ordered.length * 8 + 16;
    function emitLoop(loop) {
      if (loop.kind === 'plain') {
        return 'while true do\n' + graph(loop.start, loop.tail, loop) + '\nend';
      }
      const body = graph(loop.start + 1, loop.tail - 1, loop);
      if (loop.kind === 'numeric') {
        const [, a, , captured] = code[loop.start - 1], h = heights[loop.start];
        return 'do local step,limit,init=N(' + s(h) + '),N(' + s(h - 1) + '),N(' + s(h - 2) + ')\n' +
          'if not init or not limit or not step then X("invalid numeric for bounds",0) end\n' +
          'for value=init,limit,step do\n' + r(a) + '=' + (captured ? '{v=value}' : 'value') + '\n' +
          body + '\nend\nend';
      }
      const [kind, base, count] = code[loop.tail - 1];
      // Captured-iterator masks are verified constant-pool values; they are
      // never embedded as source strings in the native template.
      const captured = kind === O.TFORCALLC ? consts[count] : null;
      const width = captured ? captured.length : count, next = [];
      if (captured) {
        next.push('do local ' + slots(i => 'v' + i, 1, width) + '=' + r(base) + '(' + r(base + 1) + ',' + r(base + 2) + ')');
        for (let i = 0; i < width; i++) next.push(r(base + 3 + i) + '=' + (captured[i] ? '{v=v' + (i + 1) + '}' : 'v' + (i + 1)));
        next.push('if v1==nil then break end', r(base + 2) + '=v1', 'end');
      } else {
        next.push(slots(r, base + 3, width) + '=' + r(base) + '(' + r(base + 1) + ',' + r(base + 2) + ')',
          'if ' + r(base + 3) + '==nil then break end', r(base + 2) + '=' + r(base + 3));
      }
      return 'while true do\n' + next.join('\n') + '\n' + body + '\nend';
    }
    function graph(lo, hi, loop) {
      if (lo > hi) return '';
      const children = active.filter(child => child !== loop && child.parent === loop);
      const nodes = new Map([
        [DONE, {source: '', edges: []}],
        [BREAK, {source: 'break', edges: [DONE]}],
        [CONTINUE, {source: 'continue', edges: [DONE]}],
      ]);
      const resolve = target => {
        if (loop && target === (loop.kind === 'plain' ? loop.start : loop.tail)) return CONTINUE;
        if (loop && target === loop.exit) return BREAK;
        if (!loop && target === n + 1) return DONE;
        if (target < lo || target > hi || !blocks.has(target)) throw Error('Unrepresented structured edge');
        const child = children.find(child => target >= child.start && target <= child.tail);
        if (child && target !== child.start) throw Error('Extra child entry');
        return target;
      };
      for (const start of ordered) {
        if (start < lo || start > hi) continue;
        const child = children.find(child => start >= child.start && start <= child.tail);
        if (child) {
          if (start === child.start) nodes.set(start, {source: emitLoop(child), edges: [resolve(child.exit)]});
          continue;
        }
        const block = blocks.get(start), end = Math.min(block.end, hi), [op] = code[end - 1];
        if ([O.FORPREP, O.FORLOOP, O.TFORCALL, O.TFORCALLC].includes(op)) throw Error('Unstructured loop control');
        const branch = [O.JMPF, O.JMPF_KEEP, O.JMPT_KEEP].includes(op);
        const fusedNot = op === O.JMPF && end > start && code[end - 2][0] === O.NOT;
        const terminal = [O.RETURN, O.TAILCALL].includes(op) || op === -1 && code[end - 1][1].terminal;
        const edges = terminal ? [DONE] : outgoing(end, heights[end]).map(([target]) => resolve(target));
        nodes.set(start, {source: sequence(start, fusedNot ? end - 2 : branch || op === O.JMP ? end - 1 : end), edges,
          condition: branch ? (op === O.JMPT_KEEP || fusedNot ? '' : 'not ') + s(heights[end]) : null});
      }
      const order = [], visited = new Map();
      function visit(index) {
        if (visited.has(index)) { if (!visited.get(index)) throw Error('Cyclic reduced graph'); return; }
        const node = nodes.get(index);
        if (!node) throw Error('Missing structured block');
        visited.set(index, false);
        for (const target of node.edges) visit(target);
        visited.set(index, true); order.push(index);
      }
      visit(lo);
      const post = new Map([[DONE, new Set([DONE])]]);
      for (const index of order) {
        if (index === DONE) continue;
        const edges = nodes.get(index).edges;
        const common = new Set([...post.get(edges[0])].filter(target => edges.every(edge => post.get(edge).has(target))));
        common.add(index); post.set(index, common);
      }
      const rank = new Map([...order].reverse().map((index, i) => [index, i]));
      function emit(index, stop, tail = false) {
        const out = [];
        while (index !== stop && index !== DONE) {
          // Falling off the emitted loop body already continues the loop.
          // Keep explicit continue only when later statements must be skipped.
          if (tail && index === CONTINUE) break;
          if (--budget < 0) throw Error('Structured expansion limit');
          const node = nodes.get(index);
          out.push(node.source);
          if (!node.condition) { index = node.edges[0]; continue; }
          const join = [...post.get(index)].filter(target => target !== index).sort((a, b) => rank.get(a) - rank.get(b))[0];
          const yes = emit(node.edges[0], join, tail && join === DONE), no = emit(node.edges[1], join, tail && join === DONE);
          if (yes) out.push('if ' + node.condition + ' then\n' + yes + (no ? '\nelse\n' + no : '') + '\nend');
          else if (no) out.push('if ' + (node.condition.startsWith('not ') ? node.condition.slice(4) : 'not ' + node.condition) + ' then\n' + no + '\nend');
          index = join;
        }
        return out.filter(Boolean).join('\n');
      }
      return emit(lo, DONE, !!loop);
    }
    return graph(1, n, undefined);
  } catch {
    return null;
  }
};
