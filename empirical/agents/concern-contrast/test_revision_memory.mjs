// Same approved sentence, different grounds for leaving. Which earlier
// mistake can a successor still recover from the most recent file?
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {sampleClaim} from '../../../wen/web/claim_draft.mjs';
import {serializeClaim} from '../../../wen/web/claim_record.mjs';
import {inspectClaim, reviseClaim} from '../../../wen/web/revision_claims.mjs';
import {begin, change, handoff, receive, review} from '../../../wen/web/revision_session.mjs';

const sample = new URL('../../../wen/web/reading-pickup.json', import.meta.url);
const bundle = JSON.parse(readFileSync(sample, 'utf8'));
const initial = serializeClaim({schema: 'wen-claim-v1', bundle, ...sampleClaim('pickup')});
const kept = '只有「码有效」，才「现在能取件」。';
const partial = '只要「码有效」且「柜机可用」，就「现在能取件」。';
const full = '只要「码有效」且「已到站」且「柜机可用」，就「现在能取件」。';
const note = (r, next, reason) => change(r, {type: 'reflect', reflection: {
  reason, kept, next, reopen: '出现无码取件的情形。',
}});
const finishNote = r => note(r, full, '柜机停用或包裹未到都可能有码。');
const save = (...rounds) => handoff(rounds, {reserveWithdrawals: true});
const issue = r => change(r, {type: 'execute'});

// Only in this comparison do we put an independently checkable claim in
// the reader's free-text field. No action is inferred from a vote.
function checkFirstNote(packet) {
  const [first] = receive(packet).history;
  const {claim, reflection} = first.versions.at(-1);
  const original = JSON.stringify(claim);
  assert.equal(inspectClaim(original).report.kind, 'holds');
  return inspectClaim(reviseClaim(original, reflection.next)).report;
}

test('暂缓能拦住生成，但接手人可能已经认不出前次遗漏', () => {
  const first = begin(initial, '接受', '有码就去取件', 2);
  assert.deepEqual(review(first).current.report.counterexamples, ['early', 'down']);
  let revised = change(first, {type: 'reconsider', text: reviseClaim(initial, kept)});
  for (const actor of ['甲', '乙']) revised = change(revised, {type: 'endorse', actor});

  const paths = [partial, full].map(next => {
    const previous = change(note(revised, next, '柜机停用也可能有码。'), {type: 'pause', actor: '丙'});
    const before = save(previous);
    const corrected = finishNote(previous);
    const after = save(corrected);
    assert.throws(() => issue(corrected), /暂缓/);
    assert.equal(note(corrected, partial, '待核').versions.at(-1).reflection.next, partial);
    const released = change(corrected, {type: 'resume', actor: '丙'});
    const done = issue(released);
    assert.throws(() => note(done, partial, '待核'), /已经生成/);

    // Alternative at the earlier fork: use the existing next round,
    // before overwriting the first self-report. It must seek its own votes.
    const incoming = receive(before);
    const other = finishNote(begin(incoming.text, '怀疑', '核对取件条件', 2, incoming.paused));
    assert.deepEqual(review(other).consent.active, []);
    assert.deepEqual(review(other).consent.paused, ['丙']);
    assert.throws(() => issue(change(other, {type: 'resume', actor: '丙'})), /席位还不够/);
    return {before, after, done: save(done), separate: save(...incoming.history, other)};
  });

  const [a, b] = paths;
  assert.equal(a.after, b.after);
  assert.equal(a.done, b.done);
  assert.deepEqual(review(receive(a.done).history[0]).list.actors, ['甲', '乙']);
  assert.equal(checkFirstNote(a.after).kind, 'holds');
  // Losing the fact that somebody made this mistake is not losing the
  // counterexample. Given the disputed sentence, the last file suffices.
  const late = receive(a.done).text;
  assert.deepEqual(inspectClaim(reviseClaim(late, partial)).report.counterexamples, ['early']);
  for (const key of ['before', 'separate']) {
    assert.notEqual(a[key], b[key]);
    assert.deepEqual(checkFirstNote(a[key]).counterexamples, ['early']);
    assert.equal(checkFirstNote(b[key]).kind, 'holds');
  }
});
