// The caller supplies validated rows. Columns specify what may fill the slot,
// which can be a smaller set than the actions native to the target machine.
export function slotLaw(table, repetitions) {
  if (!Number.isInteger(repetitions) || repetitions < 1 || repetitions > 64) {
    throw new RangeError('重复次数须为 1 到 64 的整数。');
  }
  const identity = [...table.keys()];
  const seen = new Map([[identity.join(','), {effect: identity}]]);
  // Equal effects have equal powers and remain equal after every extension.
  // The empty word already satisfies the law. Check each new effect once.
  for (const parent of seen.values()) {
    for (const action of table[0].keys()) {
      const effect = parent.effect.map(s => table[s][action]);
      const key = effect.join(',');
      if (seen.has(key)) continue;
      if (seen.size === 1024) throw new RangeError('可填入的作用已超过 1024 种，未判定重复律。');
      const next = {effect, parent, action};
      seen.set(key, next);
      for (const [start, once] of effect.entries()) {
        let repeated = once;
        for (let i = 1; i < repetitions; i++) repeated = effect[repeated];
        if (repeated !== once) {
          const path = [];
          for (let node = next; node.parent; node = node.parent) path.push(node.action);
          return {ok: false, path: path.reverse(), start, once, repeated};
        }
      }
    }
  }
  return {ok: true, count: seen.size};
}
