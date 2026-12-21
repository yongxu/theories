import {evaluate, schema, serializeBundle} from './response.mjs';

// Only the available signals change. Whether a signal arrives in time is an
// assumption of the comparison, not something inferred from the table.
function comparison(table, signalId) {
  if (!table.columns.some(c => c.id === signalId)) throw new TypeError('Invalid signalId');
  const visible = table.visible.filter(id => id !== signalId);
  return {
    schema,
    before: {...table, visible},
    current: {...table, visible: [...visible, signalId]},
  };
}

export function orderPair(table, signalId) {
  // Check the handoff size and give each editable snapshot its own nested data.
  return JSON.parse(serializeBundle(comparison(table, signalId)));
}

function withoutSignals(table, rows) {
  const snapshot = {...table, visible: [], rows};
  return evaluate({schema, before: snapshot, current: snapshot}).current;
}

// The exact grouping can be unfinished while a coarser policy already
// covers everyone. Only claim this when we actually find such a policy.
export function knownPolicy(table, report) {
  if (report.kind !== 'pending' || !report.unresolved.length) return null;
  const visible = table.visible.filter(id => table.rows.every(r => r.values[id] !== null));
  const reduced = {...table, visible};
  const choice = evaluate({schema, before: reduced, current: reduced}).current;
  return choice.kind === 'rule' ? {visible, cells: choice.cells} : null;
}

export function choiceKind(report) {
  return report.fallback ? 'rule' : report.kind;
}

export function orderViews(table, signalId) {
  // A valid current table can be too large to export twice. Evaluate in memory.
  const pair = comparison(table, signalId);
  const {before: late, current: early} = evaluate(pair);
  for (const [snapshot, report] of [[pair.before, late], [pair.current, early]]) {
    const fallback = knownPolicy(snapshot, report);
    if (fallback) report.fallback = fallback;
  }
  const common = withoutSignals(table, table.rows);
  // Assuming the case itself is known, ask separately for every row.
  // Empty readings in these independent queries must never be merged.
  const queries = table.rows.map(row => withoutSignals(table, [row]));
  const each = {
    kind: ['blocked', 'pending', 'rule'].find(kind => queries.some(q => q.kind === kind)),
    unresolved: queries.flatMap(q => q.unresolved),
    noAction: queries.flatMap(q => q.noAction),
    cells: queries.flatMap(q => q.cells),
  };
  return {each, common, late, early};
}
