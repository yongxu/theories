import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {carryDraft, sampleClaim} from '../web/claim_draft.mjs';
import {parseClaimRecord, serializeClaim} from '../web/claim_record.mjs';
import {compareClaims, inspectClaim, reviewScope, reviseClaim} from '../web/revision_claims.mjs';

function sample(name = 'pickup') {
  const file = name === 'pickup' ? 'reading-pickup' : 'response-rehearsal';
  const bundle = JSON.parse(readFileSync(new URL(`../web/${file}.json`, import.meta.url), 'utf8'));
  return {schema: 'wen-claim-v1', bundle, ...sampleClaim(name)};
}

const second = '只要「码有效」且「已到站」，就「现在能取件」。';

function checkScope(first, last, differences) {
  const changed = differences.length > 0;
  assert.deepEqual(reviewScope(first, last), {changed, differences});
  const diff = compareClaims(first, last);
  assert.equal(diff.contextChanged, changed);
  assert.equal(diff.beforeOnCurrent === null, changed);
  const a = diff.before.record, b = diff.after.record;
  if (a.meaning === b.meaning && a.bundle.schema === b.bundle.schema) {
    assert.equal(carryDraft(a.bundle, b.bundle, a).stale === true, changed);
  }
  return diff;
}

test('取件换成表决，表种类相同也须辨认原问和用词的变化', () => {
  const first = serializeClaim(sample());
  for (const name of ['revision-brake', 'revision-vote']) {
    const last = readFileSync(new URL(`../web/${name}.json`, import.meta.url), 'utf8');
    checkScope(first, last, ['原问', '观察者', '范围', '结果含义', '原句条件列']);
  }
});

test('重交或增减条件、改方向仍能核对旧句，旧句用过的列改名须提示', () => {
  const first = serializeClaim(sample());
  const more = reviseClaim(first, second);
  checkScope(first, first, []);
  checkScope(first, reviseClaim(first, '只有「码有效」，才「现在能取件」。'), []);
  checkScope(more, first, []);
  const later = sample();
  later.bundle.current.columns[2].label = '柜机仍可用';
  checkScope(first, serializeClaim(later), []);
  later.bundle.current.columns[0].label = '包裹已到站';
  checkScope(more, serializeClaim(later), ['原句条件列']);
});

test('第三人重开两份原件，仍能推翻第二次判断，同时保留独立的反向判断', () => {
  const first = serializeClaim(sample());
  const revised = reviseClaim(first, second);
  const diff = compareClaims(first, revised);
  assert.equal(diff.sentenceChanged, true);
  assert.equal(diff.contextChanged || diff.factsChanged || diff.visibilityChanged, false);
  assert.deepEqual(diff.before.record, sample());
  assert.deepEqual(parseClaimRecord(revised), {...sample(), sentence: second});
  assert.deepEqual(diff.before.report.counterexamples, ['early', 'down']);
  assert.deepEqual(diff.beforeOnCurrent, diff.before.report);
  assert.deepEqual(diff.after.report.counterexamples, ['down']);
  const third = reviseClaim(revised, '只要「码有效」且「已到站」且「柜机可用」，就「现在能取件」。');
  const necessary = reviseClaim(first, '只有「码有效」，才「现在能取件」。');
  for (const text of [third, necessary]) assert.equal(inspectClaim(text).report.kind, 'holds');
  assert.deepEqual(inspectClaim(first), diff.before);
});

test('原话在当时成立，在现表失效，改写又只排除了一个反例', () => {
  const old = sample();
  old.bundle.current = structuredClone(old.bundle.before);
  const first = serializeClaim(old);
  const last = serializeClaim({...sample(), sentence: second});
  const diff = checkScope(first, last, []);
  assert.equal(diff.sentenceChanged && diff.factsChanged && !diff.contextChanged, true);
  assert.equal(diff.before.report.kind, 'holds');
  assert.deepEqual(diff.beforeOnCurrent.counterexamples, ['early', 'down']);
  assert.deepEqual(diff.after.report.counterexamples, ['down']);
});

test('缺值保留未决，失去同真行也不算成立', () => {
  const earlier = {...sample(), sentence: second};
  const first = serializeClaim(earlier);
  const rows = earlier.bundle.current.rows;
  rows.find(r => r.id === 'down').answer = null;
  const diff = compareClaims(first, serializeClaim(earlier));
  assert.equal(diff.factsChanged && !diff.sentenceChanged, true);
  assert.equal(diff.beforeOnCurrent.kind, 'pending');
  assert.deepEqual(diff.after.report.unresolved, ['down']);
  rows.find(r => r.id === 'down').values.valid = false;
  rows.find(r => r.id === 'pickup').values.valid = false;
  assert.equal(compareClaims(first, serializeClaim(earlier)).after.report.kind, 'vacuous');
});

test('语境、结果解释或原句绑定变动须重新确认，即使后一句可单独复核', () => {
  const first = serializeClaim(sample());
  for (const [dimension, change] of [
    ['原问', t => t.question = '今天能不能取？'],
    ['观察者', t => t.observer = '柜机管理员'],
    ['范围', t => t.scope = '允许补发新码'],
  ]) {
    const later = sample();
    change(later.bundle.current);
    const diff = checkScope(first, serializeClaim(later), [dimension]);
    assert.equal(diff.factsChanged, false);
    assert.equal(diff.after.report.kind, 'refuted');
  }
  const renamed = sample();
  const [a, b] = renamed.bundle.current.columns;
  [a.label, b.label] = [b.label, a.label];
  const reinterpreted = {...sample(), meaning: '能补发', sentence: '只要「码有效」，就「能补发」。'};
  const ambiguous = {...sample(), sentence: '只要「已到站」，就「现在能取件」。'};
  ambiguous.bundle.current.columns[2].label = '码有效';
  checkScope(first, serializeClaim(renamed), ['原句条件列']);
  checkScope(first, serializeClaim(ambiguous), ['原句条件列']);
  checkScope(first, serializeClaim(reinterpreted), ['结果含义']);
  checkScope(first, serializeClaim(sample('rehearsal')), ['原问', '观察者', '范围', '表种类', '原句条件列']);
});

test('行动改名或同名换号都要辨认，改动其他行动不影响原句', () => {
  const later = sample('rehearsal');
  const first = serializeClaim(later);
  const [, noon, evening] = later.bundle.current.actions;
  evening.label = '夜间';
  checkScope(first, serializeClaim(later), []);
  noon.label = '午间';
  later.sentence = '只要「早上能排练」，就能选「午间」。';
  checkScope(first, serializeClaim(later), ['所选行动']);
  evening.label = '中午';
  checkScope(first, serializeClaim({...later, ...sampleClaim('rehearsal'), meaning: 'evening'}), ['所选行动']);
});

test('事实按编号比较，可见性单列，行动表保留其他行动的证据变化', () => {
  const later = sample('rehearsal');
  const first = serializeClaim(later);
  const table = later.bundle.current;
  table.rows.reverse();
  table.visible = ['early'];
  const diff = checkScope(first, serializeClaim(later), []);
  assert.equal(diff.visibilityChanged, true);
  assert.equal(diff.contextChanged || diff.factsChanged, false);
  assert.deepEqual(diff.beforeOnCurrent.counterexamples, ['c']);
  table.rows[0].ok.evening = null;
  assert.equal(compareClaims(first, serializeClaim(later)).factsChanged, true);
  const necessary = reviseClaim(first, '只有「早上能排练」，才能选「中午」。');
  assert.deepEqual(inspectClaim(necessary).report.counterexamples, ['b']);
  assert.throws(() => reviseClaim(first, '只要「早上能排练」，就能选「晚上」。'), /行动/);
});

test('禁止改写时偷换释义，不能借改写或比较绕过单份输入的检查', () => {
  const first = serializeClaim(sample());
  assert.throws(() => reviseClaim(first, '只要「码有效」，就「今天能取件」。'), /含义/);
  const stale = JSON.parse(first);
  stale.bundle.current.scope = '新范围';
  const bad = JSON.stringify(stale);
  assert.throws(() => reviseClaim(bad, second), /确认/);
  assert.throws(() => compareClaims(first, bad), /确认/);
  assert.throws(() => compareClaims(bad, first), /确认/);
  assert.throws(() => reviewScope(first, bad), /确认/);
  assert.throws(() => reviewScope(bad, bad), /确认/);
  assert.throws(() => inspectClaim(JSON.stringify({...JSON.parse(first), report: {kind: 'holds'}})));
});

test('同一句同一现表，所附旧表删掉两行仍能辨认，调序不改变材料', () => {
  const old = sample(), other = sample();
  old.bundle.before = structuredClone(old.bundle.current);
  old.bundle.current = structuredClone(other.bundle.before);
  other.bundle.current = structuredClone(other.bundle.before);
  const first = serializeClaim(old);
  const changed = checkScope(first, serializeClaim(other), []);
  assert.deepEqual([changed.sentenceChanged, changed.factsChanged, changed.priorChanged], [false, false, true]);
  old.bundle.before.rows.reverse();
  assert.equal(compareClaims(first, serializeClaim(old)).priorChanged, false);
});
