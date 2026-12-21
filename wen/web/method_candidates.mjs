import {bindMethod, methodSlots} from './method_apply.mjs';

const limit = 4096;

function classify(run, rows) {
  let status = 'fit';
  for (const row of rows) {
    const trace = run(row.values);
    if (trace.status !== 'answered') {
      status = 'pending';
      continue;
    }
    const actual = row.answer;
    if (typeof actual !== 'boolean') status = 'pending';
    else if (trace.output !== actual) return 'wrong';
  }
  return status;
}

// Fit concerns only this table, this stored tree and injective column
// substitutions. It cannot establish that two questions mean the same thing.
export function candidates(method, table, permitted) {
  const free = table.visible;
  const hidden = new Set(table.columns.map(c => c.id).filter(id => !free.includes(id)));
  if (!Array.isArray(permitted) || new Set(permitted).size !== permitted.length
      || ![...permitted].every(id => hidden.has(id))) {
    throw new TypeError('请明确列出目标表中允许追问的列，不重复，也不含已经可见的列。');
  }
  const available = [...free, ...permitted];
  const slots = methodSlots(method);
  const initial = method.program.visible.length;
  const result = {kind: 'complete', total: 0, fit: 0, pending: 0, wrong: 0, examples: []};
  if (initial > free.length || slots.length > available.length) return result;

  // methodSlots puts free inputs first. At position i exactly i eligible
  // targets have been used. Count before reading any row, never sample a prefix.
  const targets = i => i < initial ? free : available;
  let count = 1;
  for (let i = 0; i < slots.length; i++) {
    count *= targets(i).length - i;
    if (count > limit) return {kind: 'limit'};
  }

  // Stream one binding at a time. At most count * rows.length tree walks.
  // With no slots there is exactly one binding, the empty substitution.
  const picked = [];
  function visit(i) {
    if (i === slots.length) {
      const binding = Object.fromEntries(slots.map((id, j) => [id, picked[j]]));
      const status = classify(bindMethod(method, table, binding, permitted), table.rows);
      result.total++;
      result[status]++;
      if (status === 'fit' && result.examples.length < 2) result.examples.push(binding);
      return;
    }
    for (const target of targets(i)) {
      if (picked.includes(target)) continue;
      picked.push(target);
      visit(i + 1);
      picked.pop();
    }
  }
  visit(0);
  return result;
}
