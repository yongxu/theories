import {assessClaim} from './claim_logic.mjs';
import {formatClaim, parseClaim} from './claim_parse.mjs';
import {resolveClaim} from './claim_record.mjs';

// Each trial starts from the same sentence. Removing two individually
// dispensable conditions together may expose a new counterexample.
export function tryOmissions(record) {
  const rule = resolveClaim(record), table = record.bundle.current;
  if (rule.mode !== 'if' || rule.action !== null || rule.columns.length < 2 ||
      assessClaim(table, rule).kind !== 'holds') return [];
  const claim = parseClaim(record.sentence);
  return rule.columns.map((column, i) => {
    const conditions = claim.conditions.filter((_, j) => j !== i);
    const sentence = formatClaim({...claim, conditions});
    const trial = {...rule, columns: rule.columns.filter(id => id !== column)};
    const {kind, counterexamples, unresolved} = assessClaim(table, trial);
    return {column, sentence, kind, id: counterexamples[0] ?? unresolved[0] ?? null};
  });
}
