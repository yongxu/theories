// Each version remains an ordinary wen-claim-v1 input. Recompute every
// judgment from the current table of the file that actually supplied it.
import {assessClaim} from './claim_logic.mjs';
import {parseClaim} from './claim_parse.mjs';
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

function sameVisibility(a, b) {
  return a.visible.length === b.visible.length && a.visible.every(id => b.visible.includes(id));
}

function sameFacts(a, b) {
  return sameItems(a.columns, b.columns)
    && sameItems(a.actions ?? [], b.actions ?? [])
    && sameItems(a.rows, b.rows, (x, y) =>
      a.columns.every(({id}) => x.values[id] === y.values[id])
      && (a.actions ? a.actions.every(({id}) => x.ok[id] === y.ok[id]) : x.answer === y.answer));
}

// Both records have already passed parseClaimRecord. As in carryDraft,
// follow the OLD words into the new table, even if the new sentence drops
// a condition. This flags a need for review, never the writer's intent.
function scopeOf(a, b) {
  const first = a.bundle.current, last = b.bundle.current;
  const differences = [];
  if (first.question !== last.question) differences.push('原问');
  if (first.observer !== last.observer) differences.push('观察者');
  if (first.scope !== last.scope) differences.push('范围');
  const {conditions, outcome} = parseClaim(a.sentence);
  // For an action, meaning is the ID and outcome is its label.
  if (a.bundle.schema !== b.bundle.schema) differences.push('表种类');
  else if (a.meaning !== b.meaning || (first.actions && outcome !== parseClaim(b.sentence).outcome)) {
    differences.push(first.actions ? '所选行动' : '结果含义');
  }
  if (conditions.some(label => {
    const original = first.columns.find(c => c.label === label);
    const matches = last.columns.filter(c => c.label === label);
    return matches.length !== 1 || matches[0].id !== original.id;
  })) differences.push('原句条件列');
  return {changed: differences.length > 0, differences};
}

export function reviewScope(beforeText, afterText) {
  return scopeOf(parseClaimRecord(beforeText), parseClaimRecord(afterText));
}

export function compareClaims(beforeText, afterText) {
  const before = inspectClaim(beforeText);
  const after = inspectClaim(afterText);
  const a = before.record, b = after.record;
  const first = a.bundle.current, last = b.bundle.current;
  const contextChanged = scopeOf(a, b).changed;
  const prior = a.bundle.before, other = b.bundle.before;
  return {
    before, after,
    sentenceChanged: a.sentence !== b.sentence,
    contextChanged,
    factsChanged: !sameFacts(first, last),
    priorChanged: a.bundle.schema !== b.bundle.schema || prior.question !== other.question
      || prior.scope !== other.scope || prior.observer !== other.observer
      || !sameVisibility(prior, other) || !sameFacts(prior, other),
    visibilityChanged: !sameVisibility(first, last),
    beforeOnCurrent: contextChanged ? null : assessClaim(last, before.rule),
  };
}
