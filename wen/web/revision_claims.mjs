// Each version remains an ordinary wen-claim-v1 input. Recompute every
// judgment from the current table of the file that actually supplied it.
import {carryDraft} from './claim_draft.mjs';
import {assessClaim} from './claim_logic.mjs';
import {parseClaimRecord, resolveClaim, serializeClaim} from './claim_record.mjs';

export function inspectClaim(text) {
  const record = parseClaimRecord(text);
  const rule = resolveClaim(record);
  return {record, rule, report: assessClaim(record.bundle.current, rule)};
}

export function reviseClaim(text, sentence) {
  return serializeClaim({...parseClaimRecord(text), sentence});
}

// Compare facts by ID. Reordering the rows must neither manufacture a
// change nor hide an extra case with the same label and readings.
function sameItems(a, b, equal = () => true) {
  if (a.length !== b.length) return false;
  const byId = new Map(b.map(item => [item.id, item]));
  return a.every(item => {
    const other = byId.get(item.id);
    return other && item.label === other.label && equal(item, other);
  });
}

function sameFacts(a, b) {
  return sameItems(a.columns, b.columns)
    && sameItems(a.actions ?? [], b.actions ?? [])
    && sameItems(a.rows, b.rows, (x, y) =>
      a.columns.every(({id}) => x.values[id] === y.values[id])
      && (a.actions ? a.actions.every(({id}) => x.ok[id] === y.ok[id]) : x.answer === y.answer));
}

export function compareClaims(beforeText, afterText) {
  const before = inspectClaim(beforeText);
  const after = inspectClaim(afterText);
  const a = before.record, b = after.record;
  const first = a.bundle.current, last = b.bundle.current;
  // Re-resolve the original words on the later table. A revised sentence
  // may legitimately use more conditions, or a different implication.
  const contextChanged = a.bundle.schema !== b.bundle.schema || a.meaning !== b.meaning
    || carryDraft(a.bundle, b.bundle, a).stale === true;
  return {
    before, after,
    sentenceChanged: a.sentence !== b.sentence,
    contextChanged,
    factsChanged: !sameFacts(first, last),
    visibilityChanged: first.visible.length !== last.visible.length
      || first.visible.some(id => !last.visible.includes(id)),
    beforeOnCurrent: contextChanged ? null : assessClaim(last, before.rule),
  };
}
