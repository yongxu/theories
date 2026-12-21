// The wire contains inputs only. Import never restores a verdict from another reader.
export const schema = 'dao-reading-v1';
export const maxBytes = 1 << 20;
export const maxRows = 128;
export const maxColumns = 12;

function requireInput(ok, field) {
  if (!ok) throw new TypeError('Invalid ' + field);
}

function fields(object, keys, path) {
  requireInput(object && typeof object === 'object' && !Array.isArray(object)
    && Object.keys(object).length === keys.length
    && keys.every(key => Object.hasOwn(object, key)), path);
}

function text(value, path) {
  requireInput(typeof value === 'string' && /\P{White_Space}/u.test(value)
    && !/[\uD800-\uDFFF]/u.test(value) && [...value].length <= 500, path);
}

export function entries(items, limit, keys, path) {
  requireInput(Array.isArray(items) && items.length && items.length <= limit, path);
  const ids = new Set();
  for (const [i, item] of items.entries()) {
    const here = path + '[' + i + ']';
    fields(item, keys, here);
    requireInput(typeof item.id === 'string' && /^[a-z][a-z0-9_]{0,31}$/u.test(item.id)
      && !ids.has(item.id), here + '.id');
    ids.add(item.id);
    text(item.label, here + '.label');
  }
  return ids;
}

const isFlag = x => x === null || typeof x === 'boolean';

export function checkFlags(values, ids, path) {
  fields(values, [...ids], path);
  requireInput(Object.values(values).every(isFlag), path);
}

export function checkTable(snapshot, path, result, extra = []) {
  fields(snapshot, ['question', 'observer', 'scope', 'columns', 'visible', 'rows', ...extra], path);
  for (const key of ['question', 'observer', 'scope']) text(snapshot[key], path + '.' + key);
  const columns = entries(snapshot.columns, maxColumns, ['id', 'label'], path + '.columns');
  const { visible, rows } = snapshot;
  requireInput(Array.isArray(visible) && visible.length <= columns.size && [...visible].every(id => columns.has(id))
    && visible.length === new Set(visible).size, path + '.visible');
  entries(rows, maxRows, ['id', 'label', 'values', result], path + '.rows');
  for (const [i, row] of rows.entries()) {
    checkFlags(row.values, columns, path + '.rows[' + i + '].values');
  }
}

function validate(snapshot, path) {
  checkTable(snapshot, path, 'answer');
  for (const [i, row] of snapshot.rows.entries()) {
    requireInput(isFlag(row.answer), path + '.rows[' + i + ']');
  }
}

export function checkBundle(bundle, schema, validate) {
  fields(bundle, ['schema', 'before', 'current'], 'bundle');
  requireInput(bundle.schema === schema, 'schema');
  validate(bundle.before, 'before');
  validate(bundle.current, 'current');
  return bundle;
}

export function parseJson(source) {
  requireInput(typeof source === 'string' && new TextEncoder().encode(source).length <= maxBytes,
    'file size (1 MiB)');
  const bundle = JSON.parse(source);
  // JSON.parse silently overwrites duplicate keys. In valid JSON each colon
  // outside a string introduces exactly one member, even with escaped keys.
  function members(json) {
    let n = 0;
    for (const token of json.matchAll(/"(?:[^"\\]|\\.)*"|:/gu)) {
      if (token[0] === ':') n++;
    }
    return n;
  }
  requireInput(members(source) === members(JSON.stringify(bundle)), 'duplicate JSON key');
  return bundle;
}

export function serializeJson(bundle) {
  const json = JSON.stringify(bundle);
  requireInput(new TextEncoder().encode(json).length <= maxBytes, 'file size (1 MiB)');
  return json;
}

export function parseBundle(source) {
  return checkBundle(parseJson(source), schema, validate);
}

export function serializeBundle(bundle) {
  return serializeJson(checkBundle(bundle, schema, validate));
}

export function record(row, visible) {
  const seen = visible.map(key => Object.hasOwn(row.values, key) ? row.values[key] : null);
  return seen.some(x => x == null) ? null : seen;
}

export const keyOf = seen => seen.map(Number).join('');

// Mirror and Lean choose the first conflicting yes, then its first no.
// Multiple rows with exactly the same record are intentionally retained.
function solve({rows, visible}) {
  const unresolved = [];
  const rule = new Map();
  const yes = [];
  const no = new Map();
  for (const row of rows) {
    const seen = record(row, visible);
    if (!seen || row.answer === null) {
      unresolved.push(row.id);
      continue;
    }
    const key = keyOf(seen);
    rule.set(key, {seen, answer: row.answer});
    if (row.answer) yes.push([key, row.id]);
    else if (!no.has(key)) no.set(key, row.id);
  }
  const pair = yes.find(([key]) => no.has(key));
  const witness = pair ? [pair[1], no.get(pair[0])] : null;
  const kind = pair ? 'split' : unresolved.length ? 'pending' : 'rule';
  return {kind, witness, unresolved, rule: kind === 'rule' ? [...rule.values()] : []};
}

function replay(before, current, rule) {
  const byRecord = new Map(rule.map(({seen, answer}) => [keyOf(seen), answer]));
  const changed = before.question !== current.question || before.observer !== current.observer
    || before.visible.some(id => {
      const column = current.columns.find(c => c.id === id);
      return column && column.label !== before.columns.find(c => c.id === id).label;
    });
  return current.rows.map(row => {
    const seen = record(row, before.visible);
    const output = seen ? byRecord.get(keyOf(seen)) ?? null : null;
    const status = changed ? 'changed'
      : !seen ? 'unknown'
      : output === null ? 'unseen'
      : row.answer === null ? 'unknown'
      : output === row.answer ? 'correct' : 'wrong';
    return {id: row.id, output, status};
  });
}

export function evaluate(bundle) {
  const {before, current} = checkBundle(bundle, schema, validate);
  const old = solve(before);
  return {
    before: old, current: solve(current),
    replay: old.kind === 'rule' ? replay(before, current, old.rule) : [],
  };
}

// Context edits and case copies are deliberately conservative. Imported
// tables already carry explicit answers and are never rewritten on load.
export function changeContext(table, {question, observer, scope}, checked) {
  if (question !== table.question || (checked !== true && (observer !== table.observer || scope !== table.scope))) {
    for (const row of table.rows) row.answer = null;
  }
  Object.assign(table, {question, observer, scope});
}

export function newCase(table, id, label, from) {
  const values = Object.fromEntries(table.columns.map(c => [c.id,
    from && table.visible.includes(c.id) ? from.values[c.id] : null]));
  return {id, label, values, answer: null};
}

// Inclusion-minimal sets of completely recorded signals. Each set must
// distinguish every opposite-answer pair. This says nothing about whether
// the observer can obtain those signals or has authority to use them.
export function alternatives(snapshot) {
  validate(snapshot, 'current');
  const {rows} = snapshot;
  if (rows.some(r => r.answer === null)) return null;
  const ids = snapshot.columns.map(c => c.id).filter(id => rows.every(r => r.values[id] !== null));
  const encode = row => ids.reduce((bits, id, i) => bits | (Number(row.values[id]) << i), 0);
  const no = rows.filter(r => !r.answer).map(encode);
  const differences = new Set();
  for (const row of rows) {
    if (!row.answer) continue;
    const yes = encode(row);
    for (const other of no) differences.add(yes ^ other);
  }
  const masks = [];
  // A proper subset has a smaller unsigned mask. The schema caps this at 2^12.
  candidates: for (let mask = 0; mask < (1 << ids.length); mask++) {
    if (masks.some(old => (old & mask) === old)) continue;
    for (const difference of differences) if (!(mask & difference)) continue candidates;
    masks.push(mask);
  }
  return masks.map(mask => ids.filter((_, i) => mask & (1 << i)));
}
