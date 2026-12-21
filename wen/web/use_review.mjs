// Recheck a completed handoff at the point of use. The old list names
// joint witnesses, not the set of cases on which the claim must be tested.
// Neither the previous votes nor the new writer's sentence decide the result.
import {serializeClaim} from './claim_record.mjs';
import {compareClaims, inspectClaim} from './revision_claims.mjs';
import {receive, review} from './revision_session.mjs';

export function prepareUse(reviewText, evidenceText) {
  const {text: oldText, history} = receive(reviewText);
  const oldList = history.length && review(history.at(-1)).list;
  if (!oldList) throw new TypeError('请提供末轮已生成复核清单的交接文件。');

  const {before: original, after: candidate, contextChanged, sentenceChanged,
    factsChanged, visibilityChanged} = compareClaims(oldText, evidenceText);
  const inputs = {oldText, freshText: evidenceText, oldList, original, candidate,
    contextChanged, sentenceChanged, factsChanged, visibilityChanged};

  if (contextChanged) {
    return {...inputs, disposition: 'rebind', blockers: ['rebind'], replayText: null, replay: null,
      added: [], lost: [], omitted: [], hidden: []};
  }

  // Compare the two independently supplied current tables. The later
  // file's recollection of the past cannot replace the old one.
  const before = original.record.bundle.current, current = candidate.record.bundle.current;
  const bundle = {schema: original.record.bundle.schema, before, current};
  const replayText = serializeClaim({...original.record, bundle});
  const replay = inspectClaim(replayText);
  const {kind, counterexamples, unresolved} = replay.report;
  const oldIds = before.rows.map(row => row.id), ids = current.rows.map(row => row.id);
  const added = ids.filter(id => !oldIds.includes(id));
  const lost = oldIds.filter(id => !ids.includes(id));
  const concerns = new Set([...counterexamples, ...unresolved]);
  const omitted = ids.filter(id => concerns.has(id) && !oldList.checkRows.includes(id));
  const hidden = replay.rule.columns.filter(id => !current.visible.includes(id));
  // A supported implication need not cover the previous cases or be usable
  // with the information available to this particular observer.
  const blockers = kind === 'holds' ? [] : [kind];
  if (lost.length) blockers.push('lost');
  if (hidden.length) blockers.push('hidden');
  return {...inputs, disposition: kind, blockers, replayText, replay, added, lost, omitted, hidden};
}
