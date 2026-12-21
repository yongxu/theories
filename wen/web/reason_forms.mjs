// Bit i is the answer on input i, whose bit j is the value of slot j.
const cache = new Map();

export function forms(n) {
  if (!Number.isInteger(n) || n < 1 || n > 4) throw new RangeError('请给出 1 到 4 个布尔变量。');
  if (cache.has(n)) return cache.get(n);
  const count = 1 << n, all = (1 << count) - 1;
  const levels = Array.from({length: 7}, () => []);
  const seen = new Set();
  function add(bits, cost, root) {
    seen.add(bits);
    levels[cost].push(Object.freeze({bits, cost, root: Object.freeze(root)}));
  }

  add(0, 0, {value: false});
  add(all, 0, {value: true});
  for (let slot = 0; slot < n; slot++) {
    let bits = 0;
    for (let i = 0; i < count; i++) if (i & (1 << slot)) bits |= 1 << i;
    add(bits, 1, {slot, positive: true});
    add(all ^ bits, 1, {slot, positive: false});
  }

  // A constant child simplifies away. Replacing either child by a cheaper
  // equivalent would shorten the whole formula, so only minima are needed.
  // On ties try balanced splits first, then alternatives of conjunctions.
  for (let cost = 2; cost < levels.length; cost++) {
    for (let k = Math.floor(cost / 2); k > 0; k--) {
      const a = levels[k], b = levels[cost - k];
      for (const op of ['or', 'and']) {
        for (let i = 0; i < a.length; i++) {
          for (let j = a === b ? i + 1 : 0; j < b.length; j++) {
            const bits = op === 'or' ? a[i].bits | b[j].bits : a[i].bits & b[j].bits;
            if (!seen.has(bits)) add(bits, cost, {op, left: a[i].root, right: b[j].root});
          }
        }
      }
    }
  }
  const result = Object.freeze(levels.flat());
  cache.set(n, result);
  return result;
}

export function evaluateForm(root, values) {
  if (!Array.isArray(values)) throw new TypeError('请按变量顺序给出全部真假值。');
  for (const value of values) {
    if (typeof value !== 'boolean') throw new TypeError('请补齐全部真假值。');
  }
  function read(node) {
    if (typeof node?.value === 'boolean') return node.value;
    if (Number.isInteger(node?.slot) && node.slot >= 0 && node.slot < values.length &&
        typeof node.positive === 'boolean') return values[node.slot] === node.positive;
    if (node?.op !== 'and' && node?.op !== 'or') throw new TypeError('请核对表达式和变量位置。');
    const left = read(node.left), right = read(node.right);
    return node.op === 'and' ? left && right : left || right;
  }
  return read(root);
}
