// Only fixture rows. The caller chooses both how to file them and what to ask next.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {sampleClaim} from '../../../wen/web/claim_draft.mjs';
import {repairs} from '../../../wen/web/claim_logic.mjs';
import {serializeClaim} from '../../../wen/web/claim_record.mjs';
import {verifiedRepair} from '../../../wen/web/claim_repair.mjs';
import {compareClaims, inspectClaim, reviseClaim} from '../../../wen/web/revision_claims.mjs';
import {begin, change, handoff, issueReview, receive, review} from '../../../wen/web/revision_session.mjs';

const source = JSON.parse(readFileSync(new URL('../../../wen/web/reading-pickup.json', import.meta.url)));
const menu = ['只有「码有效」，才「现在能取件」。', '只要「码有效」且「已到站」且「柜机可用」，就「现在能取件」。'];
const next = '只要「码有效」且「柜机可用」，就「现在能取件」。';
const claimFor = current => serializeClaim({schema: 'wen-claim-v1',
  bundle: {...source, current}, ...sampleClaim('pickup')});
const original = claimFor(source.before);
const save = rounds => handoff(rounds, {reserveWithdrawals: true});
const votes = ['甲', '丙'];

function deliver(signal, route) {
  // The exact same message arrives even when no new observation is tabulated.
  const reason = JSON.stringify(signal);
  let first = change(begin(original, '怀疑', '复核取件条件', 2), {
    type: 'reflect', reflection: {reason, kept: menu[0], next, reopen: '再有人没取到。'},
  });
  const table = structuredClone(source.before);
  if (route === 'label') table.rows[0].label += '（乙另记 ' + reason + '）';
  if (route === 'row') table.rows.push(signal);
  if (route !== 'note') first = change(first, {type: 'reconsider', text: claimFor(table)});
  const received = receive(save([first]));
  assert.equal(received.history[0].versions[0].reflection.reason, reason);
  const {after, factsChanged} = compareClaims(original, received.text);
  assert.equal(factsChanged, route !== 'note');
  assert.deepEqual(after.record.bundle.current, table);
  // Post-plan diagnostic on these same packets. No reader is assumed to use hints.
  const options = repairs(after.record.bundle.current, after.rule);
  const suggestions = options.map(ids => verifiedRepair(after.record, after.rule, ids).sentence);
  const addition = signal.id === 'early' ? '只要「码有效」且「已到站」，就「现在能取件」。' : next;
  assert.deepEqual(suggestions, route === 'row' ? [addition] : []);
  for (const sentence of suggestions) {
    const both = inspectClaim(reviseClaim(claimFor(source.current), sentence));
    assert.deepEqual(both.report.counterexamples, [signal.id === 'early' ? 'down' : 'early']);
  }
  return received;
}

function propose({text, paused}, sentence) {
  const second = begin(text, '还不确定', '核对下一次取件', 2, paused);
  return change(second, {type: 'reconsider', text: reviseClaim(text, sentence)});
}

// Carry the full history, including on the branch that restores the older table.
function attempt({history}, draft, sentence) {
  assert.deepEqual(review(draft).consent.active, []);
  for (const actor of votes) draft = change(draft, {type: 'endorse', actor});
  const rounds = receive(save([...history, draft])).history;
  const voted = rounds.at(-1);
  const {current, consent} = review(voted);
  assert.equal(consent.ready, true);
  assert.equal(current.record.sentence, sentence);
  if (current.report.kind === 'refuted') {
    assert.throws(() => issueReview(rounds), /现表不足以支持/);
    return {issued: false, voted, reasons: current.report.counterexamples};
  }
  const done = receive(issueReview(rounds).text);
  const {list} = review(done.history.at(-1));
  assert.equal(list.sentence, sentence);
  assert.deepEqual(list.actors, votes);
  assert.deepEqual(list.checkRows, ['pickup']);
  return {issued: true, voted, done};
}

for (const id of ['early', 'down']) {
  const signal = source.current.rows.find(row => row.id === id);
  for (const route of ['note', 'label', 'row']) {
    test(id + ' / ' + route, () => {
      const received = deliver(signal, route);
      for (const sentence of menu) {
        assert.equal(attempt(received, propose(received, sentence), sentence).issued, true);
      }

      const draft = propose(received, next);
      const outcome = attempt(received, draft, next);
      assert.equal(signal.answer, false);
      assert.equal(outcome.issued, !(route === 'row' && id === 'early'));
      if (!outcome.issued) assert.deepEqual(outcome.reasons, ['early']);

      // Independent check on this known, fully populated table with positive support.
      const {record, rule} = review(draft).current;
      const rows = record.bundle.current.rows;
      const direct = !rows.some(r => r.values.valid && r.values.ready && !r.answer);
      assert.equal(outcome.issued, direct);
      assert.deepEqual(repairs(record.bundle.current, rule), outcome.issued ? [] : [['here']]);
      if (route !== 'row') return;

      // A separate choice before issuance. No issued round is reopened.
      const restored = change(outcome.voted, {type: 'reconsider', text: reviseClaim(original, next)});
      const {done} = attempt(received, restored, next);
      assert.deepEqual(review(done.history[0]).current.record.bundle.current.rows.at(-1), signal);
      const last = review(done.history.at(-1));
      assert.deepEqual(last.current.record.bundle.current, source.before);
      assert.deepEqual(last.claims.at(-2).report.counterexamples, id === 'early' ? ['early'] : []);
    });
  }
}

// After review: keep the same ID, label, customer-visible facts, answer and
// reflection. The auditor supplies one hidden field, never the customer.
test('same complaint and row, only the cabinet state at failure changes', () => {
  const early = source.current.rows.find(r => r.id === 'early');
  assert.deepEqual(source.current.visible, ['valid']);
  const evidence = JSON.stringify({valid: early.values.valid, answer: early.answer});
  const first = change(begin(original, '怀疑', '复核取件条件', 2), {
    type: 'reflect', reflection: {reason: evidence, kept: menu[0], next, reopen: '再有人没取到。'},
  });
  for (const ready of [true, false]) {
    const table = structuredClone(source.before);
    table.rows.push({...early, values: {...early.values, ready}});
    const record = change(first, {type: 'reconsider', text: claimFor(table)});
    const bundle = receive(save([record]));
    assert.equal(bundle.history[0].versions[0].reflection.reason, evidence);
    const result = attempt(bundle, propose(bundle, next), next);
    assert.equal(result.issued, !ready);
    if (ready) assert.deepEqual(result.reasons, ['early']);
  }
});
