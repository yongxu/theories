import {bindMethod, methodSlots} from './method_apply.mjs';

// Compare the two runs, never their agreement with an answer supplied later.
export function contrastBindings(method, table, first, second, permitted) {
  const runLeft = bindMethod(method, table, first, permitted);
  const runRight = bindMethod(method, table, second, permitted);
  const targets = id => [first[id], second[id]];
  const initial = method.program.visible.flatMap(targets);

  function compare(values, id) {
    const left = runLeft(values), right = runRight(values);
    if (left.output === null || right.output === null) return {kind: 'partial'};
    if (left.output === right.output) return {kind: 'same'};
    // A split needs only the initial readings and the two paths actually taken.
    const used = Object.fromEntries(initial.map(key => [key, values[key]]));
    for (const step of [...left.steps, ...right.steps]) used[step.column] = step.value;
    return {kind: 'split', values: used, left: left.output, right: right.output, id};
  }

  for (const row of table.rows) {
    const result = compare(row.values, row.id);
    if (result.kind === 'split') return result;
  }

  // Unknown entries in a recorded row don't restrict the complete Boolean
  // domain. Unavailable inputs and unseen groups can still stop a program.
  const used = new Set(methodSlots(method).flatMap(targets));
  const available = new Set([...table.visible, ...permitted]);
  const ids = table.columns.map(c => c.id).filter(id => used.has(id) && available.has(id));
  let kind = 'same';
  for (let mask = 0; mask < (1 << ids.length); mask++) {
    const values = Object.fromEntries(ids.map((id, i) => [id, Boolean(mask & (1 << i))]));
    const result = compare(values, null);
    if (result.kind === 'split') return result;
    if (result.kind === 'partial') kind = 'partial';
  }
  return {kind};
}
