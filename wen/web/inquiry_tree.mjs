import {maxColumns, maxRows} from './reading.mjs';

// One occupied group, complete Boolean data, one unit per question. The
// guarantee covers listed rows only, not the availability of the questions.
export function decisionTree(rows, ids) {
  if (!Array.isArray(rows) || !rows.length || rows.length > maxRows
      || !Array.isArray(ids) || ids.length > maxColumns || new Set(ids).size !== ids.length
      || ![...ids].every(id => typeof id === 'string')) {
    throw new TypeError('请提供一组非空的记录和不重复的追问列。');
  }

  // Keep the outcome in a separate bit. A matching yes/no pair defeats
  // every order of questions, since it follows exactly the same path.
  const outcome = 1 << ids.length;
  const firstNo = new Map();
  const codes = rows.map(row => {
    if (typeof row?.answer !== 'boolean') throw new TypeError('请先补全答案。');
    let bits = 0;
    for (let i = 0; i < ids.length; i++) {
      const value = row.values?.[ids[i]];
      if (typeof value !== 'boolean') throw new TypeError('请先补全追问列的读数。');
      if (value) bits |= 1 << i;
    }
    if (!row.answer && !firstNo.has(bits)) firstNo.set(bits, row.id);
    return row.answer ? bits | outcome : bits;
  });
  for (const [i, bits] of codes.entries()) {
    if (rows[i].answer && firstNo.has(bits ^ outcome)) {
      return {kind: 'blocked', witness: [rows[i].id, firstNo.get(bits ^ outcome)]};
    }
  }

  // A ternary digit per column (unasked, yes, no) makes the cache independent
  // of question order. At most 3^12 entries. Each row belongs to at most 2^12
  // groups, one per subset of asked columns.
  const step = ids.map((_, i) => 3 ** i);
  const depth = new Int8Array(3 ** ids.length).fill(-1);
  const choice = new Uint8Array(depth.length);

  function solve(start, end, key) {
    if (depth[key] !== -1) return depth[key];
    let varies = 0;
    for (let j = start + 1; j < end; j++) varies |= codes[j] ^ codes[start];
    if (!(varies & outcome)) {
      depth[key] = 0;
      return 0;
    }

    // Every useful first question splits this group. Its worst case costs
    // one plus the deeper optimal child. Strict improvement preserves ties.
    let best = ids.length + 1;
    for (let i = 0; i < ids.length; i++) {
      const bit = 1 << i;
      if (!(varies & bit)) continue;
      // Only permute the private codes in [start, end). Each recursive call
      // preserves the membership of its slice, including the sibling's bounds.
      let middle = start;
      for (let j = start; j < end; j++) {
        const code = codes[j];
        if (code & bit) {
          codes[j] = codes[middle];
          codes[middle++] = code;
        }
      }
      const yes = solve(start, middle, key + step[i]);
      if (1 + yes >= best) continue;
      const no = solve(middle, end, key + 2 * step[i]);
      const cost = 1 + Math.max(yes, no);
      if (cost < best) {
        best = cost;
        choice[key] = i;
        if (best === 1) break;
      }
    }
    depth[key] = best;
    return best;
  }

  // Materialize only the winning tree, preserving input order at its leaves.
  function build(group, key) {
    if (depth[key] === 0) return {answer: group[0].answer, rows: group.map(row => row.id)};
    const i = choice[key], column = ids[i];
    return {
      column,
      yes: build(group.filter(row => row.values[column]), key + step[i]),
      no: build(group.filter(row => !row.values[column]), key + 2 * step[i]),
    };
  }
  const minimum = solve(0, rows.length, 0);
  return {kind: 'tree', depth: minimum, root: build(rows, 0)};
}
