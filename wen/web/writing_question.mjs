import {assessClaim} from './claim_logic.mjs';

function fill(row, column, action, value) {
  if (column !== null) return {...row, values: {...row.values, [column]: value}};
  if (action !== null) return {...row, ok: {...row.ok, [action]: value}};
  return {...row, answer: value};
}

// Try one blank at a time. Equal kinds mean this question cannot yet
// distinguish the whole table, even when its two answers settle this row.
export function nextQuestion(table, rule) {
  const report = assessClaim(table, rule);
  if (report.kind !== 'pending') return null;

  const rows = new Map(report.rows.map(({id, left, right}, i) => [id, {row: table.rows[i], left, right}]));
  let local = null, first = null;
  for (const id of report.unresolved) {
    const {row, left, right} = rows.get(id);
    // No counterexample exists yet. One other open row and one confirmed
    // joint occurrence, if present, preserve every effect on the overall kind.
    const other = report.unresolved[id === report.unresolved[0] ? 1 : 0];
    const context = [rows.get(other)?.row, rows.get(report.support[0])?.row].filter(Boolean);
    function branch(column, value) {
      const changed = fill(row, column, rule.action, value);
      const result = assessClaim({...table, rows: [changed, ...context]}, rule);
      const state = result.counterexamples.includes(id) ? 'refuted'
        : result.unresolved.includes(id) ? 'pending'
        : result.support.includes(id) ? 'support' : 'passes';
      return {kind: result.kind, state};
    }

    // Unknown conjuncts are interchangeable. A known false conjunct
    // already fixes their conjunction, so only the outcome can matter then.
    const candidates = [];
    if (left === null) candidates.push(rule.columns.find(key => row.values[key] === null));
    if (right === null) candidates.push(null);
    for (const column of candidates) {
      const yes = branch(column, true), no = branch(column, false);
      const question = {id, column, yes, no};
      if (yes.kind !== no.kind) return question;
      if (yes.state !== no.state) local ??= question;
      first ??= question;
    }
  }
  // With both sides of an equivalence blank, even this row needs another answer.
  return local ?? first;
}
