const maxSlots = 4;

function checkVector(bits, n) {
  if (!Number.isInteger(n) || n < 1 || n > maxSlots
      || !Number.isInteger(bits) || bits < 0 || bits >= 2 ** (2 ** n)) {
    throw new TypeError('请提供一到四列的完整真假表，真值向量须为相应范围内的非负整数。');
  }
}

// Select distinct target positions for the source inputs. A base assignment
// sets only the remaining positions. Equality is local to that assignment.
export function occurrences(sourceBits, n, target) {
  const {bits, n: size} = target ?? {};
  checkVector(sourceBits, n);
  checkVector(bits, size);
  if (n > size) return [];
  const positions = Array.from({length: size}, (_, i) => i);
  const results = [];

  function visit(mapping, used) {
    if (mapping.length < n) {
      for (const j of positions) {
        if (!(used & (1 << j))) visit([...mapping, j], used | (1 << j));
      }
      return;
    }
    for (let base = 0; base < 2 ** size; base++) {
      if (base & used) continue;
      let restricted = 0;
      for (let input = 0; input < 2 ** n; input++) {
        let index = base;
        for (let i = 0; i < n; i++) index |= ((input >> i) & 1) << mapping[i];
        restricted |= ((bits >> index) & 1) << input;
      }
      if (restricted === sourceBits) {
        const fixed = positions.map(j => used & (1 << j) ? null : Boolean(base & (1 << j)));
        results.push({mapping: [...mapping], fixed});
      }
    }
  }
  visit([], 0);
  return results;
}

// Rename every occurrence, including repeated appearances of the same slot.
// No simplification, polarity change or substitution of a fixed value.
export function renameTree(root, mapping) {
  if (!Array.isArray(mapping) || !mapping.length || mapping.length > maxSlots
      || new Set(mapping).size !== mapping.length
      || ![...mapping].every(i => Number.isInteger(i) && i >= 0 && i < maxSlots)) {
    throw new TypeError('请将各源列一一对应到不同的目标列，列下标从 0 到 3。');
  }
  const path = new Set();
  function copy(node) {
    if (!node || typeof node !== 'object' || Array.isArray(node) || path.has(node)) {
      throw new TypeError('请提供没有循环的表达式树。');
    }
    const keys = Reflect.ownKeys(node);
    if (keys.length === 1 && keys.includes('value') && typeof node.value === 'boolean') {
      return {value: node.value};
    }
    if (keys.length === 2 && keys.includes('slot') && keys.includes('positive')
        && Number.isInteger(node.slot) && node.slot >= 0 && node.slot < mapping.length
        && typeof node.positive === 'boolean') {
      return {slot: mapping[node.slot], positive: node.positive};
    }
    if (keys.length === 3 && ['op', 'left', 'right'].every(key => keys.includes(key))
        && (node.op === 'and' || node.op === 'or')) {
      path.add(node);
      const result = {op: node.op, left: copy(node.left), right: copy(node.right)};
      path.delete(node);
      return result;
    }
    throw new TypeError('请核对表达式中每一列的下标、正反与连接方式。');
  }
  return copy(root);
}
