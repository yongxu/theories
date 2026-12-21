// The bundle stores the two questions, not a guess at their relationship.
// The same edit rules apply to examples, user drafts, and imported tables.
import * as reading from './reading.mjs';
import * as response from './response.mjs';

export const engine = bundle => bundle.schema === response.schema ? response : reading;
// Readers may give copied cases, actions or signals the same name. Keep
// the original label in the file and disambiguate it only for display.
export function itemLabel(items, id) {
  const {label} = items.find(item => item.id === id);
  // A literal label may itself end in a display suffix, e.g. 证有效 [c2].
  // Mark that case too, so a disambiguated name cannot equal a bare one.
  const mark = / \[[a-z][a-z0-9_]*\]$/u.test(label) || items.some(item => item.id !== id && item.label === label);
  return mark ? label + ' [' + id + ']' : label;
}

export const actionName = (table, id) => itemLabel(table.actions, id);

function blankActions(table) {
  return Object.fromEntries(table.actions.map(({id}) => [id, null]));
}

export function editContext(table, context, checked) {
  if (!table.actions) return reading.changeContext(table, context, checked);
  if (context.question !== table.question || (checked !== true
      && (context.observer !== table.observer || context.scope !== table.scope))) {
    for (const row of table.rows) row.ok = blankActions(table);
  }
  Object.assign(table, context);
}

export function appendCase(table, id, label, from) {
  const row = reading.newCase(table, id, label, from);
  if (table.actions) {
    delete row.answer;
    row.ok = blankActions(table);
  }
  table.rows.push(row);
}

export function setAction(table, id, label) {
  const item = table.actions.find(a => a.id === id);
  if (label === null) {
    table.actions = table.actions.filter(a => a.id !== id);
    for (const row of table.rows) delete row.ok[id];
  } else if (item?.label !== label) {
    if (item) item.label = label;
    else table.actions.push({id, label});
    for (const row of table.rows) row.ok[id] = null;
  }
}

// Intentionally start a new two-version handoff. A different question must
// not silently inherit even one answer, however similar the words look.
export function reconsider(current, question, scope) {
  const before = structuredClone(current);
  const next = structuredClone(current);
  editContext(next, {question, observer: current.observer, scope}, false);
  return {schema: current.actions ? response.schema : reading.schema, before, current: next};
}

// Report changes in supplied answers only for rows whose recorded facts
// still match. This never certifies that the two interpretations are equal.
export function differentAnswers({before, current}) {
  if (before.question === current.question
    || before.observer !== current.observer || before.columns.length !== current.columns.length
    || !before.columns.every(a => current.columns.some(b => a.id === b.id && a.label === b.label))) return [];
  const old = new Map(before.rows.map(r => [r.id, r]));
  return current.rows.flatMap(row => {
    const prior = old.get(row.id);
    if (!prior || prior.label !== row.label
      || current.columns.some(c => row.values[c.id] === null || row.values[c.id] !== prior.values[c.id])) return [];
    function compare(a, b, action) {
      return a === null || b === null || a === b ? [] : [{id: row.id, old: a, now: b, action}];
    }
    if (!current.actions) return compare(prior.answer, row.answer, null);
    return current.actions.flatMap(a =>
      before.actions.some(b => b.id === a.id && b.label === a.label)
        ? compare(prior.ok[a.id], row.ok[a.id], a.id) : []);
  });
}

// Try adding one existing signal, leaving the original observations intact.
// No claim that the proposed information can be obtained, or is necessary.
export function workingSignals(bundle) {
  const table = bundle.current;
  return table.columns.filter(c => {
    if (table.visible.includes(c.id) || table.rows.some(r => r.values[c.id] === null)) return false;
    const current = {...table, visible: [...table.visible, c.id]};
    return response.evaluate({...bundle, current}).current.kind === 'rule';
  });
}
