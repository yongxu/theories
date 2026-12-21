// A menu is supplied by the reader. Unknown acceptability neither rules an
// action out nor licenses a choice, even when it is the only one left.
import {
  checkBundle, checkFlags, checkTable, entries, keyOf, parseJson, record, serializeJson,
} from './reading.mjs';
export {maxBytes, maxColumns, maxRows} from './reading.mjs';
export const schema = 'dao-response-v1';
export const maxActions = 12;

function validate(snapshot, path) {
  checkTable(snapshot, path, 'ok', ['actions']);
  const actions = entries(snapshot.actions, maxActions, ['id', 'label'], path + '.actions');
  for (const [i, row] of snapshot.rows.entries()) {
    checkFlags(row.ok, actions, path + '.rows[' + i + '].ok');
  }
}

export function parseBundle(source) {
  return checkBundle(parseJson(source), schema, validate);
}

export function serializeBundle(bundle) {
  return serializeJson(checkBundle(bundle, schema, validate));
}

function inspect({seen, rows}, actions) {
  const lower = [], upper = [], rejects = [], missing = [];
  for (const {id: action} of actions) {
    const counter = rows.find(row => row.ok[action] === false);
    if (counter) {
      rejects.push({action, row: counter.id});
      continue;
    }
    upper.push(action);
    const open = rows.filter(row => row.ok[action] === null);
    if (!open.length) lower.push(action);
    for (const row of open) missing.push({action, row: row.id});
  }
  return {seen, rows: rows.map(row => row.id), lower, upper, rejects, missing};
}

function solve({rows, visible, actions}) {
  const unresolved = [], noAction = [];
  const groups = new Map();
  for (const row of rows) {
    // A row that rules out every action is conclusive even without a reading.
    if (actions.every(a => row.ok[a.id] === false)) noAction.push(row.id);
    const seen = record(row, visible);
    if (!seen) {
      unresolved.push(row.id);
      continue;
    }
    const key = keyOf(seen);
    if (!groups.has(key)) groups.set(key, {seen, rows: []});
    groups.get(key).rows.push(row);
  }
  const cells = Array.from(groups.values(), group => inspect(group, actions));
  const kind = noAction.length || cells.some(cell => !cell.upper.length) ? 'blocked'
    : unresolved.length || cells.some(cell => !cell.lower.length) ? 'pending' : 'rule';
  return {kind, unresolved, noAction, cells};
}

function replay(before, current, cells) {
  // Use the original signal order and menu order, even after a repair.
  const choices = new Map(cells.map(({seen, lower}) => [keyOf(seen), lower[0]]));
  const changed = ['question', 'observer', 'scope'].some(key => before[key] !== current[key])
    || before.visible.some(id => {
      const column = current.columns.find(c => c.id === id);
      return column && column.label !== before.columns.find(c => c.id === id).label;
    })
    || before.actions.some(a => !current.actions.some(b => a.id === b.id && a.label === b.label));
  return current.rows.map(row => {
    const seen = record(row, before.visible);
    const output = seen ? choices.get(keyOf(seen)) ?? null : null;
    const status = changed ? 'changed'
      : !seen ? 'unknown'
      : output === null ? 'unseen'
      : row.ok[output] === null ? 'unknown'
      : row.ok[output] ? 'correct' : 'wrong';
    return {id: row.id, output, status};
  });
}

export function evaluate(bundle) {
  const {before, current} = checkBundle(bundle, schema, validate);
  const old = solve(before);
  return {
    before: old, current: solve(current),
    replay: old.kind === 'rule' ? replay(before, current, old.cells) : [],
  };
}
