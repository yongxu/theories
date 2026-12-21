import {keyOf} from './reading.mjs';

// Only the stored program matters here. An allowed but unused question
// needs no counterpart in the new setting.
export function methodSlots({program}) {
  const ids = new Set(program.visible);
  function visit(node) {
    if (Object.hasOwn(node, 'answer')) return;
    ids.add(node.column);
    visit(node.yes);
    visit(node.no);
  }
  for (const group of program.groups) visit(group.root);
  return [...ids];
}

export function checkBinding(method, table, binding, permitted) {
  const slots = methodSlots(method);
  if (!binding || typeof binding !== 'object' || ![Object.prototype, null].includes(Object.getPrototypeOf(binding))
      || Reflect.ownKeys(binding).length !== slots.length || !slots.every(id => Object.hasOwn(binding, id))) {
    throw new TypeError('请给原问法实际用到的每一列指定对应列，不增不减。');
  }
  const mapping = new Map(slots.map(id => [id, binding[id]]));
  const targets = [...mapping.values()];
  if (!targets.every(id => typeof id === 'string' && /^[a-z][a-z0-9_]{0,31}$/u.test(id))) {
    throw new TypeError('请逐项指定目标列编号。');
  }
  if (new Set(targets).size !== targets.length) throw new TypeError('不同的原列不能对应同一个目标列。');
  const hidden = new Set(table.columns.map(c => c.id).filter(id => !table.visible.includes(id)));
  if (!Array.isArray(permitted) || new Set(permitted).size !== permitted.length
      || ![...permitted].every(id => hidden.has(id))) {
    throw new TypeError('请明确列出目标表中允许追问的列，不重复，也不含已经可见的列。');
  }
  // An old binding may name a column that has since disappeared. Only a
  // path that reaches that column will stop, before reading its value.
  return mapping;
}

export function bindMethod(method, table, binding, permitted) {
  const mapping = checkBinding(method, table, binding, permitted);
  const free = new Set(table.visible);
  const available = new Set([...free, ...permitted]);
  const initial = method.program.visible.map(id => mapping.get(id));
  const roots = new Map(method.program.groups.map(({seen, root}) => [keyOf(seen), root]));

  return values => {
    const steps = [];
    const halt = (status, stop) => ({status, output: null, steps, stop});
    const seen = [];
    for (const column of initial) {
      if (!free.has(column)) return halt('unavailable', column);
      const value = values[column];
      if (typeof value !== 'boolean') return halt('unknown', column);
      seen.push(value);
    }
    let node = roots.get(keyOf(seen));
    if (!node) return halt('unseen', null);
    while (!Object.hasOwn(node, 'answer')) {
      const column = mapping.get(node.column);
      if (!available.has(column)) return halt('unavailable', column);
      const value = values[column];
      if (typeof value !== 'boolean') return halt('unknown', column);
      steps.push({column, value});
      node = value ? node.yes : node.no;
    }
    return {status: 'answered', output: node.answer, steps, stop: null};
  };
}

export function applyMethod(method, table, binding, permitted) {
  const run = bindMethod(method, table, binding, permitted);
  return table.rows.map(row => {
    const trace = run(row.values);
    if (trace.status === 'answered') {
      const actual = row.answer;
      trace.status = actual === null ? 'unknown' : actual === trace.output ? 'correct' : 'wrong';
    }
    return {id: row.id, ...trace};
  });
}
