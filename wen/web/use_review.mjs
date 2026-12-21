// Recheck a completed handoff at the point of use. The old list names
// joint witnesses, not the set of cases on which the claim must be tested.
// Neither the previous votes nor the new writer's sentence decide the result.
import {resolveClaim, serializeClaim} from './claim_record.mjs';
import {assessClaim} from './claim_logic.mjs';
import {compareClaims, inspectClaim} from './revision_claims.mjs';
import {receive, review} from './revision_session.mjs';

// A reader can inherit an already shortened table. Look only at actual
// drafts in the supplied history. Do not trust a recollection in "before".
// Re-evaluate the FINAL rule on earlier observations, never the reverse.
// Row identity across drafts is assumed, as in the ordinary table comparison.
function coverageGaps(history, {record, rule}, retained) {
  const missing = new Map(), last = record.bundle.current;
  for (const [i, round] of history.entries()) {
    for (const [j, {claim}] of round.versions.entries()) {
      const {bundle, meaning} = claim, prior = bundle.current;
      if (!prior.rows.some(r => !retained.has(r.id))
          || bundle.schema !== record.bundle.schema
          // A truth table has one interpreted answer. An action table
          // contains outcomes for *every* action, even if this draft chose another.
          || (rule.action === null && meaning !== record.meaning)
          || ['observer', 'question', 'scope'].some(k => prior[k] !== last[k])) continue;
      let bound;
      try { bound = resolveClaim({...record, bundle}); }
      catch { continue; } // This draft did not bind all the same names.
      if (bound.action !== rule.action || bound.columns.some((id, k) => id !== rule.columns[k])) continue;
      const report = assessClaim(prior, rule);
      for (const {id, label} of prior.rows) {
        if (retained.has(id)) continue;
        const kind = report.counterexamples.includes(id) ? 'refuted'
          : report.unresolved.includes(id) ? 'pending' : report.support.includes(id) ? 'support' : 'other';
        missing.set(id, {round: i + 1, version: j + 1, id, label, kind});
      }
    }
  }
  return [...missing.values()];
}

export function prepareUse(reviewText, evidenceText) {
  const {text: oldText, history} = receive(reviewText);
  const oldList = history.length && review(history.at(-1)).list;
  if (!oldList) throw new TypeError('请提供末轮已生成复核清单的交接文件。');

  const {before: original, after: candidate, contextChanged, sentenceChanged,
    factsChanged, visibilityChanged} = compareClaims(oldText, evidenceText);
  // A stated plan belongs to exactly one draft. It has no bearing on
  // the evidence, the votes, or what the previous reader actually did.
  const reflection = history.at(-1).versions.at(-1).reflection ?? null;
  const inputs = {oldText, freshText: evidenceText, oldList, original, candidate, reflection,
    contextChanged, sentenceChanged, factsChanged, visibilityChanged};

  if (contextChanged) {
    return {...inputs, disposition: 'rebind', blockers: ['rebind'], replayText: null, replay: null,
      added: [], lost: [], omitted: [], hidden: [], pastGaps: []};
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
  const pastGaps = coverageGaps(history, original, new Set([...oldIds, ...ids]));
  const concerns = new Set([...counterexamples, ...unresolved]);
  const omitted = ids.filter(id => concerns.has(id) && !oldList.checkRows.includes(id));
  const hidden = replay.rule.columns.filter(id => !current.visible.includes(id));
  // A supported implication need not cover the previous cases or be usable
  // with the information available to this particular observer.
  const blockers = kind === 'holds' ? [] : [kind];
  if (lost.length) blockers.push('lost');
  if (hidden.length) blockers.push('hidden');
  if (pastGaps.length) blockers.push('history');
  return {...inputs, disposition: kind, blockers, replayText, replay, added, lost, omitted, hidden, pastGaps};
}
