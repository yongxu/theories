// One answer per complete input. No prior question tree, reading order,
// observer permissions, column labels or linguistic rule enters the search.
import {forms} from './reason_forms.mjs';
import {nextProbe, observations} from './reason_evidence.mjs';
import {occurrences} from './reason_transfer.mjs';

function summarize(evidence, budget, pool) {
  const {n, yes, no, conflict} = evidence;
  const known = yes | no;
  let missing = 0;
  for (let i = 0; i < 2 ** n; i++) if (!(known & (1 << i))) missing++;
  const unrestricted = conflict ? 0 : 2 ** missing;
  const fits = conflict || !known ? [] : (pool ?? forms(n)).filter(f =>
    f.cost <= budget && (f.bits & known) === yes);
  const shortest = fits.filter(f => f.cost === fits[0].cost);
  const kind = conflict ? 'conflict' : !known ? 'empty' : !fits.length ? 'limit' : 'fit';
  const probe = fits.length > 1 ? nextProbe(n, fits.map(f => f.bits), known) : null;
  const unanimous = [];
  if (fits.length) {
    for (let i = 0; i < 2 ** n; i++) {
      const bit = 1 << i, prediction = fits[0].bits & bit;
      if (!(known & bit) && fits.every(f => (f.bits & bit) === prediction)) {
        unanimous.push({index: i, prediction: Boolean(prediction)});
      }
    }
  }
  return {...evidence, kind, missing, unrestricted, budget, fits, shortest, probe, unanimous};
}

export function discover(table, budget = 6) {
  if (!Number.isInteger(budget) || budget < 1 || budget > 6) throw new RangeError('条件出现次数上限应在 1 到 6 之间。');
  return summarize(observations(table), budget);
}

// One fork, never a new record. Do not use this preview as evidence of reuse.
export function suppose(report, answer, index = report.probe?.index) {
  if (report.assumption || !report.fits.length || typeof answer !== 'boolean' || !Number.isInteger(index) ||
      index < 0 || index >= 2 ** report.n || (report.yes | report.no) & (1 << index)) {
    throw new TypeError('请在有候选解释时，选一个未见组合试答是或否。');
  }
  const bit = 1 << index;
  const {n, ids, yes, no, ignored, budget, fits} = report;
  return summarize({n, ids, yes: answer ? yes | bit : yes, no: answer ? no : no | bit,
    ignored, conflict: null, assumption: {index, answer}}, budget, fits);
}

// Compare the observations themselves, independent of the expression budget.
// Only accept an entire subtable. Unseen false answers must not fill its gaps.
export function shared(source, target) {
  const from = observations(source), to = observations(target);
  const known = to.yes | to.no;
  if (from.ignored.length || to.ignored.length || from.conflict || to.conflict) return [];
  if ((from.yes | from.no) !== 2 ** (2 ** from.n) - 1) return [];
  const matches = occurrences(from.yes, from.n, {bits: to.yes, n: to.n});
  return matches.flatMap(({mapping, fixed}) => {
    let outside = null;
    for (let j = 0; j < 2 ** to.n; j++) {
      const inside = fixed.every((value, k) => value === null || value === Boolean(j & (1 << k)));
      if (!(known & (1 << j))) {
        if (inside) return [];
        continue;
      }
      if (inside || outside) continue;
      const i = mapping.reduce((index, k, slot) => index | (((j >> k) & 1) << slot), 0);
      const expected = Boolean(from.yes & (1 << i)), observed = Boolean(to.yes & (1 << j));
      if (expected !== observed) outside = {index: j, expected, observed};
    }
    return [{mapping, fixed, outside}];
  });
}
