// Snapshot both tables, including rows no translated word visits.
function table(rows, name, width) {
  if (!Array.isArray(rows)) throw new TypeError(name + '须为数组。');
  const n = rows.length;
  if (!n) throw new RangeError(name + '至少要列出起点 0。');
  const step = [];
  for (let s = 0; s < n; s++) {
    const row = rows[s];
    if (!Array.isArray(row)) throw new TypeError(name + '第 ' + s + ' 行须为数组。');
    width ??= row.length;
    if (row.length !== width) throw new RangeError(name + '第 ' + s + ' 行须有 ' + width + ' 列动作。');
    const copy = [];
    for (let a = 0; a < width; a++) {
      const t = row[a];
      if (!Number.isSafeInteger(t) || t < 0 || t >= n) {
        throw new RangeError(name + '[' + s + '][' + a + '] 须为 0 到 ' + (n - 1) + ' 的状态编号。');
      }
      copy.push(t);
    }
    step.push(copy);
  }
  return step;
}

// Columns already pair each action with its translation. Check reachability
// before searching, so even an early conflict cannot hide an invalid source.
function machines(source, target) {
  const from = table(source, '原动作表');
  const to = table(target, '新动作表', from[0].length);
  const seen = new Set([0]);
  for (const s of seen) {
    for (const t of from[s]) seen.add(t);
  }
  if (seen.size !== from.length) {
    const missing = from.findIndex((_, s) => !seen.has(s));
    throw new RangeError('从起点 0 无法到达原状态 ' + missing + '。');
  }
  return {from, to};
}

function witness(node, end) {
  const path = [];
  for (; node.parent; node = node.parent) path.push(node.via);
  return {path: path.reverse(), end};
}

// Both machines start at 0. Every first path forces one image. Checking the
// remaining edges suffices for all finite words by induction.
export function bridge(source, target) {
  const {from, to} = machines(source, target);
  const root = {s: 0, t: 0}, nodes = [root], queue = [root];
  for (const parent of queue) {
    for (const [via, s] of from[parent.s].entries()) {
      const t = to[parent.t][via];
      const first = nodes[s], next = {s, t, parent, via};
      if (!first) {
        nodes[s] = next;
        queue.push(next);
      } else if (first.t !== t) {
        return {ok: false, source: s, left: witness(first, first.t), right: witness(next, t)};
      }
    }
  }

  const map = nodes.map(node => node.t);
  const preimage = Array(to.length).fill(null);
  for (const [s, t] of map.entries()) preimage[t] ??= s;
  return {ok: true, map, preimage, onto: !preimage.includes(null)};
}

// Now follow the empty word from *every* state, including extra target starts.
// Equal pairs of effects remain equal after appending any action. Thus one
// representative per source effect suffices until its target effect splits.
export function allLaws(source, target) {
  const {from, to} = machines(source, target);
  const root = {old: [...from.keys()], translated: [...to.keys()]};
  const seen = new Map([[root.old.join(','), root]]);
  for (const parent of seen.values()) {
    for (const via of from[0].keys()) {
      const old = parent.old.map(s => from[s][via]);
      const translated = parent.translated.map(t => to[t][via]);
      const key = old.join(','), first = seen.get(key);
      const next = {old, translated, parent, via};
      if (!first) {
        if (seen.size === 1024) throw new RangeError('原机的作用已超过 1024 种，未判定全部同用律。');
        seen.set(key, next);
      } else {
        const start = translated.findIndex((t, i) => first.translated[i] !== t);
        if (start >= 0) {
          return {
            ok: false, start,
            left: witness(first, first.translated[start]),
            right: witness(next, translated[start]),
          };
        }
      }
    }
  }
  return {ok: true, count: seen.size};
}
