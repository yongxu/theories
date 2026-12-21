import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {fromQuestion, carryDraft, sampleClaim, recordOf, reviseClaim} from '../web/claim_draft.mjs';
import {parseClaimRecord, resolveClaim, serializeClaim} from '../web/claim_record.mjs';
import {assessClaim, repairs} from '../web/claim_logic.mjs';

const load = file => JSON.parse(readFileSync(new URL('../web/' + file + '.json', import.meta.url), 'utf8'));
const reopen = (table, draft) => parseClaimRecord(serializeClaim(recordOf(table, draft)));
const check = (tables, draft) => assessClaim(tables.current, resolveClaim(reopen(tables, draft)));

test('a new question contributes wording, no supplied facts or answer', () => {
  const q = '我今天能借到这本书吗？';
  const s = '只要「书在馆」且「借书证有效」，就「能借到」。';
  const {bundle, draft} = fromQuestion(q, s);
  const {before, current} = bundle;
  assert.equal(before.question, q);
  assert.equal(current.question, q);
  assert.deepEqual(current.visible, []);
  assert.deepEqual(current.rows[0].values, {c1: null, c2: null});
  assert.equal(current.rows[0].answer, null);
  assert.equal(check(bundle, draft).kind, 'pending');
  current.rows[0].values = {c1: true, c2: true};
  current.rows[0].answer = false;
  assert.equal(before.rows[0].answer, null);
  assert.deepEqual(check(bundle, draft).counterexamples, ['r1']);
  assert.throws(() => fromQuestion(' ', s));
  assert.throws(() => fromQuestion('甲'.repeat(501), s));
  const other = fromQuestion(q, '只要「书在馆」，就能选「能借到」。');
  assert.throws(() => reopen(other.bundle, other.draft), /行动表/);
});

test('changing the sentence changes its direction, never the evidence', () => {
  const b = load('reading-pickup'), d = sampleClaim('pickup');
  const original = structuredClone(b);
  assert.deepEqual(check(b, d).counterexamples, ['early', 'down']);
  const reverse = reviseClaim(d, 'onlyIf');
  assert.equal(check(b, reverse).kind, 'holds');
  assert.ok(reverse.sentence.includes('才「现在能取件」'));
  const extra = repairs(b.current, resolveClaim(recordOf(b, d)));
  assert.deepEqual(extra, [['here', 'ready']]);
  assert.equal(check(b, reviseClaim(d, 'if', ['已到站', '柜机可用'])).kind, 'holds');
  assert.deepEqual(b, original);
  const shop = load('reading-doors');
  assert.deepEqual(check(shop, sampleClaim('access')).counterexamples, ['repair']);
});

test('choosing an action is distinct from answering yes', () => {
  const b = load('response-rehearsal'), d = sampleClaim('rehearsal');
  assert.deepEqual(check(b, d).counterexamples, ['c']);
  const reverse = reviseClaim(d, 'onlyIf');
  assert.match(reverse.sentence, /才能选「中午」/);
  assert.deepEqual(check(b, reverse).counterexamples, ['b']);
  assert.deepEqual(check(b, reviseClaim(d, 'iff')).counterexamples, ['b', 'c']);
});

test('new readings recompute, a changed interpretation requires a new confirmation', () => {
  const b = load('reading-pickup'), d = sampleClaim('pickup');
  for (const change of [
    t => t.question = '今天能取吗？', t => t.observer = '代取人', t => t.scope = '下午能补码',
    t => t.columns[1].label = '取件码已发出', t => t.columns[0].label = '码有效',
    t => { t.columns[1].id = 'other'; for (const r of t.rows) { r.values.other = r.values.valid; delete r.values.valid; } t.visible = ['other']; },
  ]) {
    const next = structuredClone(b);
    change(next.current);
    const stale = carryDraft(b, next, d);
    assert.equal(stale.stale, true);
    assert.throws(() => recordOf(next, stale));
    assert.equal(carryDraft(next, b, stale).stale, true);
  }
  const next = structuredClone(b);
  next.current.visible = [];
  next.current.rows[3].answer = true;
  const carried = carryDraft(b, next, d);
  assert.equal(carried, d);
  assert.deepEqual(check(next, carried).counterexamples, ['down']);
  const actions = load('response-rehearsal'), renamed = structuredClone(actions);
  renamed.current.actions[1].label = '下午';
  assert.equal(carryDraft(actions, renamed, sampleClaim('rehearsal')).stale, true);
});
