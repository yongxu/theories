import {assessClaim} from './claim_logic.mjs';

function verdicts(table, rule) {
  const report = assessClaim(table, rule); // also checks the binding to this table
  const open = new Set(report.unresolved), failed = new Set(report.counterexamples);
  return report.rows.map(({id}) => open.has(id) ? null : !failed.has(id));
}

export function distinguish(table, left, right) {
  const a = verdicts(table, left), b = verdicts(table, right);
  if (left.action !== right.action) throw new TypeError('请比较同一行动的两种说法。');
  for (const [i, {id}] of table.rows.entries()) {
    if (a[i] !== null && b[i] !== null && a[i] !== b[i]) {
      return {kind: 'observed', id, left: a[i], right: b[i]};
    }
  }

  // Only complete readings on the two claims' own columns count as listed.
  const ids = table.columns.map(c => c.id).filter(id => left.columns.includes(id) || right.columns.includes(id));
  const maskOf = has => ids.reduce((bits, id, i) => has(id) ? bits | (1 << i) : bits, 0);
  const listed = new Set();
  for (const {values} of table.rows) {
    if (ids.every(id => values[id] !== null)) listed.add(maskOf(id => values[id]));
  }
  const x = maskOf(id => left.columns.includes(id)), y = maskOf(id => right.columns.includes(id));
  let fallback;
  // At most 2^12 assignments. Each branch tests the implications under a
  // hypothetical answer. A true implication need not predict that answer.
  for (let mask = 0; mask < (1 << ids.length); mask++) {
    const p = (mask & x) === x, q = (mask & y) === y;
    const yes = [left.mode === 'if' || p, right.mode === 'if' || q];
    const no = [left.mode === 'onlyIf' || !p, right.mode === 'onlyIf' || !q];
    if (yes[0] === yes[1] && no[0] === no[1]) continue;
    const values = Object.fromEntries(ids.map((id, i) => [id, Boolean(mask & (1 << i))]));
    const question = {kind: 'question', values, yes, no};
    if (!listed.has(mask)) return question;
    fallback ??= question;
  }
  return fallback ?? {kind: 'equivalent'};
}
