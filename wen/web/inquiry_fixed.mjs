import {alternatives, evaluate, schema} from './reading.mjs';

// One list for every row, even when different initial observations could
// suggest different follow-up questions. Only additional questions cost.
export function fixedQuestions(table, allowed) {
  if (!Array.isArray(allowed)) throw new TypeError('请列出可追加的问题。');
  function inspect(extra) {
    const current = {...table, visible: [...table.visible, ...extra]};
    return evaluate({schema, before: table, current}).current;
  }
  const all = inspect(allowed);
  if (all.unresolved.length) throw new TypeError('请先补全答案、已知消息和可问的各列。');
  if (all.witness) return {kind: 'blocked', witness: all.witness};

  // Every sufficient set contains an inclusion-minimal one. Restrict those
  // sets to the permitted vocabulary, then compare after removing free items.
  const available = new Set([...table.visible, ...allowed]);
  const rank = new Map(table.columns.map(({id}, index) => [id, index]));
  const candidates = alternatives(table)
    .filter(ids => ids.every(id => available.has(id)))
    .map(ids => ids.filter(id => allowed.includes(id)));
  candidates.sort((a, b) => {
    if (a.length !== b.length) return a.length - b.length;
    for (let i = 0; i < a.length; i++) {
      if (a[i] !== b[i]) return rank.get(a[i]) - rank.get(b[i]);
    }
    return 0;
  });
  const [columns] = candidates;
  // Each witness rules out deletion from this list alone. Another minimum
  // list can omit the same column by asking a different question instead.
  const essential = columns.map(column => ({
    column, witness: inspect(columns.filter(id => id !== column)).witness,
  }));
  return {kind: 'fixed', columns, essential};
}
