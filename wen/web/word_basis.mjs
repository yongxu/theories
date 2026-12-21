// Prepending an action to equal answer vectors always gives equal vectors.
// Breadth first keeps a shortest representative, including for constant answers.
function closure({step, read}) {
  const probes = [], seen = new Set();
  function add(actions, question, values) {
    const key = values.join(','); // validated nonnegative integers
    if (seen.has(key)) return;
    if (seen.size === 64) throw new RangeError('不同的试问已超过 64 种，未求出最少问数。');
    seen.add(key);
    probes.push({actions, question, values});
  }
  for (const q of read[0].keys()) add([], q, read.map(row => row[q]));
  for (const {actions, question, values} of probes) {
    for (const a of step[0].keys()) add([a, ...actions], question, step.map(row => values[row[a]]));
  }
  return probes;
}

// Each probe starts at the original state. The validated old classes are
// coarser than agreement on all probes, so only within-class pairs need work.
export function extraQuestions(machine, oldOf) {
  if (!Array.isArray(oldOf) || oldOf.length !== machine.step.length ||
      ![...oldOf].every(id => Number.isSafeInteger(id) && id >= 0)) {
    throw new TypeError('每个原状态都需要一个旧名编号。');
  }
  const probes = closure(machine);
  const pairs = [];
  for (let i = 0; i < oldOf.length; i++) {
    for (let j = i + 1; j < oldOf.length; j++) {
      if (oldOf[i] !== oldOf[j]) continue;
      const choices = [];
      for (const [k, {values}] of probes.entries()) {
        if (values[i] !== values[j]) choices.push(k);
      }
      if (choices.length) pairs.push({choices, witness: [i, j]});
    }
  }

  // Give the most constrained pairs the low bits so mask & -mask
  // retrieves the first remaining pair without scanning every pair.
  pairs.sort((a, b) => a.choices.length - b.choices.length);
  const byBit = new Map(), covers = probes.map(() => 0n);
  let need = 0n;
  for (const pair of pairs) {
    const bit = 1n << BigInt(byBit.size);
    byBit.set(bit, pair);
    need |= bit;
    for (const k of pair.choices) covers[k] |= bit;
  }

  // Any cover must take at least one choice for the first outstanding pair.
  // Equal optima retain discovery order.
  const memo = new Map([[0n, {ids: [], cost: 0}]]);
  let budget = 50000;
  function solve(left) {
    if (memo.has(left)) return memo.get(left);
    const {choices} = byBit.get(left & -left);
    let best;
    for (const k of choices) {
      if (--budget < 0) throw new RangeError('试问组合搜索超过 50000 步，未求出最少问数。');
      const rest = solve(left & ~covers[k]);
      const count = rest.ids.length + 1, cost = rest.cost + probes[k].actions.length;
      if (!best || count < best.ids.length || (count === best.ids.length && cost < best.cost)) {
        best = {ids: [k, ...rest.ids], cost};
      }
    }
    memo.set(left, best);
    return best;
  }

  const ids = solve(need).ids.sort((a, b) => a - b);
  const questions = ids.map(k => {
    // A minimum cover has a private pair for every member of this selection.
    let unique = covers[k];
    for (const j of ids) if (j !== k) unique &= ~covers[j];
    const {witness} = byBit.get(unique & -unique);
    return {...probes[k], witness};
  });
  return {total: probes.length, questions};
}
