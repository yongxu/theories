import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {sampleClaim} from '../web/claim_draft.mjs';
import {parseClaimRecord, serializeClaim} from '../web/claim_record.mjs';
import {begin, change, handoff, receive} from '../web/revision_session.mjs';
import {prepareUse} from '../web/use_review.mjs';

function sample(name = 'pickup') {
  const file = name === 'pickup' ? 'reading-pickup' : 'response-rehearsal';
  const bundle = JSON.parse(readFileSync(new URL(`../web/${file}.json`, import.meta.url), 'utf8'));
  return {schema: 'wen-claim-v1', bundle, ...sampleClaim(name)};
}

function completed(text) {
  const round = begin(text, '接受', '交下一人复查', 1);
  return change(change(round, {type: 'endorse', actor: '甲'}), {type: 'execute'});
}

function initial(name) {
  const claim = sample(name);
  claim.bundle.current = structuredClone(claim.bundle.before);
  return serializeClaim(claim);
}

const issued = handoff([completed(initial())]);

test('旧支持行完全保留，新句也成立，但原句已经有两个反例', () => {
  const later = sample();
  later.sentence = '只有「码有效」，才「现在能取件」。';
  // A different recollection of the old evidence must not replace the original.
  later.bundle.before = structuredClone(later.bundle.current);
  const text = serializeClaim(later);
  const r = prepareUse(issued, text);
  assert.equal(r.oldText, initial());
  assert.equal(r.freshText, text);
  assert.equal(r.original.report.kind, 'holds');
  assert.equal(r.candidate.report.kind, 'holds');
  assert.ok(r.sentenceChanged && r.factsChanged && !r.contextChanged);
  assert.deepEqual(r.oldList.checkRows, ['pickup']);
  assert.deepEqual(r.replay.report.support, r.oldList.checkRows);
  assert.equal(r.disposition, 'refuted');
  assert.deepEqual(r.omitted, ['early', 'down']);
  assert.deepEqual(r.added, r.omitted);
  assert.deepEqual(r.replay.report.counterexamples, r.omitted);
  assert.deepEqual(parseClaimRecord(r.replayText), sample());
  assert.deepEqual(receive(r.replayText).history, []);
});

test('旧表已有的非支持行也能改变结论，旧支持行转为反例仍必须保留', () => {
  const later = parseClaimRecord(initial());
  const [route, pickup] = later.bundle.current.rows;
  route.values.valid = true;
  route.answer = null;
  const pending = prepareUse(issued, serializeClaim(later));
  assert.equal(pending.disposition, 'pending');
  assert.deepEqual(pending.added, []);
  assert.deepEqual(pending.omitted, ['route']);
  pickup.answer = false;
  const r = prepareUse(issued, serializeClaim(later));
  assert.equal(r.disposition, 'refuted');
  assert.deepEqual(r.replay.report.counterexamples, ['pickup']);
  assert.deepEqual(r.omitted, ['route']);
});

test('缩小覆盖面和只改可见性都要指出，删掉最后一处支持不算成立', () => {
  const later = parseClaimRecord(initial());
  const current = later.bundle.current;
  current.visible = [];
  const r = prepareUse(issued, serializeClaim(later));
  assert.ok(r.visibilityChanged && !r.factsChanged);
  assert.equal(r.disposition, 'holds');
  assert.deepEqual(r.hidden, ['valid']);
  current.rows.pop();
  const less = prepareUse(issued, serializeClaim(later));
  assert.equal(less.disposition, 'holds');
  assert.deepEqual(less.lost, ['expired']);
  assert.equal(less.replayText, null);
  current.rows.pop();
  const empty = prepareUse(issued, serializeClaim(later));
  assert.deepEqual(empty.lost, ['pickup', 'expired']);
  assert.equal(empty.disposition, 'vacuous');
});

test('新文件可自述另一张旧表，只留同语境同绑定的线索，不据此改判或补行', () => {
  const evidence = parseClaimRecord(initial());
  const table = sample().bundle.current;
  const check = before => prepareUse(issued, serializeClaim({...evidence,
    bundle: {...evidence.bundle, before}}));
  const noted = check(table);
  assert.deepEqual(noted.leads, [
    {source: 'evidence.before', id: 'early', label: '先发码，件未到'},
    {source: 'evidence.before', id: 'down', label: '柜机停用'},
  ]);
  assert.deepEqual(noted.blockers, ['leads']);
  assert.deepEqual(noted.lost, []);
  assert.deepEqual(noted.pastGaps, []);
  assert.deepEqual(noted.replay, prepareUse(issued, initial()).replay);
  assert.equal(noted.replayText, null);

  const swapped = structuredClone(table);
  const [a, b] = swapped.columns;
  [a.label, b.label] = [b.label, a.label];
  for (const other of [swapped, {...table, scope: '另一个时刻'}, {...table, observer: '另一人'},
    {...table, question: '另一问'}]) {
    const result = check(other);
    assert.deepEqual(result.leads, []);
    assert.deepEqual(result.blockers, []);
    assert.equal(result.replayText, initial());
  }
});

test('前稿的旧表须与前稿现表和末稿原意都相符，不能只凭缺行编号追认', () => {
  const prior = parseClaimRecord(initial());
  prior.bundle.before = sample().bundle.current;
  const run = claim => {
    const first = begin(serializeClaim(claim), '还不确定', '查', 1);
    const last = change(first, {type: 'reconsider', text: initial()});
    const done = change(change(last, {type: 'endorse', actor: '甲'}), {type: 'execute'});
    return prepareUse(handoff([done]), initial());
  };
  assert.deepEqual(run(prior).leads.map(g => [g.version, g.id]), [[1, 'early'], [1, 'down']]);
  const changed = {...prior, meaning: '已收到通知', sentence: '只要「码有效」，就「已收到通知」。'};
  assert.deepEqual(run(changed).blockers, []);
  prior.bundle.current.scope = '另一个时刻';
  assert.deepEqual(run(prior).blockers, []);
});

test('同名换列、换范围或换行动都要重新确认，不能按新句或行号套用', () => {
  const swapped = sample();
  const [a, b] = swapped.bundle.current.columns;
  [a.label, b.label] = [b.label, a.label];
  const scoped = sample();
  scoped.bundle.current.scope = '今天之内';
  const evening = {...sample('rehearsal'), sentence: '只要「早上能排练」，就能选「晚上」。', meaning: 'evening'};
  for (const [old, fresh] of [[issued, swapped], [issued, scoped],
    [handoff([completed(initial('rehearsal'))]), evening]]) {
    const r = prepareUse(old, serializeClaim(fresh));
    assert.ok(r.contextChanged);
    assert.equal(r.disposition, 'rebind');
    assert.equal(r.replayText, null);
    assert.equal(r.replay, null);
    for (const ids of [r.omitted, r.lost, r.added, r.hidden]) assert.deepEqual(ids, []);
  }
});

test('行动表的名单丙推翻原话，能否看见早上空档仍须单列', () => {
  const old = handoff([completed(initial('rehearsal'))]);
  const r = prepareUse(old, serializeClaim(sample('rehearsal')));
  assert.equal(r.replay.rule.action, 'noon');
  assert.deepEqual(r.omitted, ['c']);
  assert.deepEqual(r.hidden, ['early']);
  assert.equal(r.disposition, 'refuted');

  const draft = parseClaimRecord(initial('rehearsal'));
  draft.bundle.before = sample('rehearsal').bundle.current;
  const check = () => prepareUse(old, serializeClaim(draft));
  assert.deepEqual(check().leads.map(g => g.id), ['c']);
  draft.bundle.before.actions.find(a => a.id === 'noon').label = '午后';
  assert.deepEqual(check().blockers, ['hidden']);
  assert.ok(check().replayText);
});

test('只接收实际生成且可复核的末轮清单和独立的单句材料', () => {
  const old = completed(initial());
  const unfinished = begin(initial(), '怀疑', '暂缓', 1);
  const altered = JSON.parse(issued);
  altered.list.checkRows.push('route');
  for (const bad of [initial(), handoff([unfinished]), handoff([old, unfinished]), JSON.stringify(altered)]) {
    assert.throws(() => prepareUse(bad, initial()), /清单/);
  }
  assert.throws(() => prepareUse(issued, issued));
  const stale = JSON.parse(initial());
  stale.bundle.current.observer = '另一方';
  assert.throws(() => prepareUse(issued, JSON.stringify(stale)), /确认/);
});

test('前轮清单只供回看，改稿后按末轮实际采用的原话和席位重算', () => {
  const start = begin(initial(), '怀疑', '核实是否到站', 1);
  const text = serializeClaim({...parseClaimRecord(initial()),
    sentence: '只要「码有效」且「已到站」，就「现在能取件」。'});
  const revised = change(start, {type: 'reconsider', text});
  const latest = change(change(revised, {type: 'endorse', actor: '乙'}), {type: 'execute'});
  const r = prepareUse(handoff([completed(initial()), latest]), serializeClaim(sample()));
  assert.equal(r.oldText, text);
  assert.deepEqual(r.oldList.actors, ['乙']);
  assert.deepEqual(r.hidden, ['here']);
  assert.deepEqual(r.omitted, ['down']);
  assert.deepEqual(r.candidate.report.counterexamples, ['early', 'down']);
});
