// Recheck a completed handoff at the point of use. The old list names
// joint witnesses, not the set of cases on which the claim must be tested.
// Neither the previous votes nor the new writer's sentence decide the result.
import {serializeClaim} from './claim_record.mjs';
import {carryDraft} from './claim_draft.mjs';
import {assessClaim} from './claim_logic.mjs';
import {compareClaims, inspectClaim} from './revision_claims.mjs';
import {receive, review} from './revision_session.mjs';

// A reader can inherit an already shortened table. Re-evaluate the FINAL
// rule only on current tables in the supplied history, never on "before".
// Row identity across drafts is assumed, as in the ordinary table comparison.
function coverageGaps(history, {record, rule}, candidate, retained) {
  const missing = new Map(), leads = new Map();
  const absent = row => !retained.has(row.id);
  // An action table records every option, even if this draft chose another.
  const comparable = (bundle, meaning) => bundle.schema === record.bundle.schema
    && (rule.action !== null || meaning === record.meaning)
    && !carryDraft(record.bundle, bundle, record).stale;

  // A detached two-table draft can still name cases in "before". Keep a
  // pointer only if both the attached and the final words still bind.
  function checkBefore({bundle, meaning, sentence}, origin) {
    const {schema, before, current} = bundle;
    if (!before.rows.some(absent) || !comparable(bundle, meaning)) return;
    const earlier = {schema, before: current, current: before};
    if (!comparable(earlier, meaning) || carryDraft(bundle, earlier, {sentence, meaning}).stale) return;
    for (const {id, label} of before.rows) {
      if (!retained.has(id)) leads.set(id, {...origin, id, label});
    }
  }
  checkBefore(candidate.record, {source: 'evidence.before'});
  for (const [i, round] of history.entries()) {
    for (const [j, {claim}] of round.versions.entries()) {
      const {bundle, meaning} = claim, prior = bundle.current;
      const at = {round: i + 1, version: j + 1};
      checkBefore(claim, {source: 'review.before', ...at});
      if (!prior.rows.some(absent) || !comparable(bundle, meaning)) continue;
      const report = assessClaim(prior, rule);
      for (const {id, label} of prior.rows) {
        if (retained.has(id)) continue;
        const kind = report.counterexamples.includes(id) ? 'refuted'
          : report.unresolved.includes(id) ? 'pending' : report.support.includes(id) ? 'support' : 'other';
        missing.set(id, {...at, id, label, kind});
      }
    }
  }
  for (const id of missing.keys()) leads.delete(id);
  return {pastGaps: [...missing.values()], leads: [...leads.values()]};
}

export function prepareUse(reviewText, evidenceText) {
  const {text: oldText, history} = receive(reviewText);
  const oldList = history.length && review(history.at(-1)).list;
  if (!oldList) throw new TypeError('请提供末轮已生成复核清单的交接文件。');

  const {before: original, after: candidate, contextChanged, sentenceChanged,
    factsChanged, visibilityChanged} = compareClaims(oldText, evidenceText);
  // A stated plan belongs to exactly one draft. It has no bearing on
  // the evidence, the votes, or what the previous reader actually did.
  const {reflection = null, earlierReflections = []} = history.at(-1).versions.at(-1);
  const inputs = {oldText, freshText: evidenceText, oldList, original, candidate, reflection, earlierReflections,
    contextChanged, sentenceChanged, factsChanged, visibilityChanged};

  if (contextChanged) {
    return {...inputs, disposition: 'rebind', blockers: ['rebind'], replayText: null, replay: null,
      added: [], lost: [], omitted: [], hidden: [], pastGaps: [], leads: []};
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
  const {pastGaps, leads} = coverageGaps(history, original, candidate, new Set([...oldIds, ...ids]));
  const concerns = new Set([...counterexamples, ...unresolved]);
  const omitted = ids.filter(id => concerns.has(id) && !oldList.checkRows.includes(id));
  const hidden = replay.rule.columns.filter(id => !current.visible.includes(id));
  // A supported implication need not cover the previous cases or be usable
  // with the information available to this particular observer.
  const blockers = kind === 'holds' ? [] : [kind];
  if (lost.length) blockers.push('lost');
  if (hidden.length) blockers.push('hidden');
  if (pastGaps.length) blockers.push('history');
  if (leads.length) blockers.push('leads');
  // A standalone file detaches the previous current table from its history
  // even on the first deletion. Keep the calculation available for inspection.
  return {...inputs, disposition: kind, blockers, replay, added, lost, omitted, hidden, pastGaps, leads,
    replayText: lost.length || pastGaps.length || leads.length ? null : replayText};
}

export function nextStep({replay, replayText, pastGaps, leads, sentenceChanged}) {
  if (!replay) return '请先在「复核与交接」中重新确认问题和用词。';
  if (replayText) return '待核稿只含原话与两版材料。请另存原清单，修订后重新表态。';
  return '单独导出会丢失缺行的来历。' +
    (pastGaps.length ? '请取回前稿查证。' : '') +
    (leads.length ? '旧表自述只供追查，请向提供者索取原件。' : '') +
    '请保留两份文件。在「复核与交接」中打开原清单，记下初判，再选「用新材料复核」导入新材料。' +
    (sentenceChanged ? '导入时也会换上新句，请核对改写。' : '') +
    '交接时请导出记录或生成清单。单句文件不含历稿。';
}
