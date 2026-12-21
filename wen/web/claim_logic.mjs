// The snapshot has already passed the reading or response validator.
export function checkRule(table, rule) {
  if (!rule || typeof rule !== 'object' || Array.isArray(rule)
      || Object.keys(rule).length !== 3
      || !['mode', 'columns', 'action'].every(key => Object.hasOwn(rule, key))) {
    throw new TypeError('Invalid rule');
  }
  const {mode, columns, action} = rule;
  if (!['if', 'onlyIf', 'iff'].includes(mode)) throw new TypeError('Invalid rule.mode');
  const ids = new Set(table.columns.map(c => c.id));
  if (!Array.isArray(columns) || !columns.length || columns.length > ids.size
      || new Set(columns).size !== columns.length || ![...columns].every(id => ids.has(id))) {
    throw new TypeError('Invalid rule.columns');
  }
  if (Object.hasOwn(table, 'actions') ? !table.actions.some(a => a.id === action) : action !== null) {
    throw new TypeError('Invalid rule.action');
  }
}

function conjunction(values) {
  return values.includes(false) ? false : values.includes(null) ? null : true;
}

function implies(left, right) {
  if (left === false || right === true) return true;
  return left === true && right === false ? false : null;
}

export function assessClaim(table, rule) {
  checkRule(table, rule);
  const {mode, columns, action} = rule;
  const counterexamples = [], unresolved = [], support = [];
  const rows = table.rows.map(row => {
    const {id} = row;
    const left = conjunction(columns.map(key => row.values[key]));
    const right = action === null ? row.answer : row.ok[action];
    const forward = implies(left, right);
    const backward = implies(right, left);
    const result = mode === 'if' ? forward : mode === 'onlyIf' ? backward : conjunction([forward, backward]);
    if (result === false) counterexamples.push(id);
    if (result === null) unresolved.push(id);
    if (left === true && right === true) support.push(id);
    return {id, left, right, forward, backward};
  });
  // Vacuous means no confirmed joint occurrence, even if a premise is unknown.
  const kind = counterexamples.length ? 'refuted' : unresolved.length ? 'pending'
    : support.length ? 'holds' : 'vacuous';
  return {kind, rows, counterexamples, unresolved, support};
}

export function repairs(table, rule) {
  const report = assessClaim(table, rule);
  if (rule.mode !== 'if' || report.kind !== 'refuted' || !report.support.length) return [];
  const ids = table.columns.map(c => c.id).filter(id => !rule.columns.includes(id));
  const bits = (values, flag) => ids.reduce((mask, id, i) =>
    values[id] === flag ? mask | (1 << i) : mask, 0);
  const exclusions = [], witnesses = [];
  for (const [i, {left, right, forward}] of report.rows.entries()) {
    const {values} = table.rows[i];
    // Each refuted or undecided row needs at least one new conjunct known false there.
    // All new conjuncts must be true together on some original support row.
    if (forward !== true) exclusions.push(bits(values, false));
    if (left === true && right === true) witnesses.push(bits(values, true));
  }
  if (exclusions.includes(0)) return [];
  const minimal = [];
  // At most 11 remaining columns. Every proper subset precedes its supersets.
  for (let mask = 1; mask < (1 << ids.length); mask++) {
    if (minimal.some(old => (mask & old) === old)) continue;
    if (exclusions.every(bits => mask & bits) && witnesses.some(bits => (mask & bits) === mask)) {
      minimal.push(mask);
    }
  }
  return minimal.map(mask => ids.filter((_, i) => mask & (1 << i)));
}
