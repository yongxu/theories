import {recordOf, reviseClaim} from './claim_draft.mjs';
import {resolveClaim} from './claim_record.mjs';
import {assessClaim} from './claim_logic.mjs';

// Use column IDs from repairs(). A human-readable disambiguator such as
// "证有效 [c2]" can itself be a different column's literal name.
export function verifiedRepair(record, rule, ids) {
  const table = record.bundle.current;
  const labels = ids.map(id => table.columns.find(c => c.id === id)?.label);
  if (labels.some(text => !text || table.columns.filter(c => c.label === text).length !== 1)) return null;
  let draft, actual;
  try {
    draft = reviseClaim(record, rule.mode, labels);
    actual = resolveClaim(recordOf(record.bundle, draft));
  } catch { return null; } // Unwritable labels or an oversized handoff.
  const expected = [...rule.columns, ...ids];
  if (actual.action !== rule.action || actual.mode !== rule.mode ||
      expected.length !== actual.columns.length || expected.some((id, i) => actual.columns[i] !== id)) return null;
  return assessClaim(table, actual).kind === 'holds' ? draft : null;
}
