import assert from 'node:assert/strict';
import test from 'node:test';
import {parseClaimRecord, serializeClaim, resolveClaim} from '../web/claim_record.mjs';
import {assessClaim} from '../web/claim_logic.mjs';
import {editRecord} from '../web/writing_changes.mjs';
import {libraryClaim, planInquiry, tryFirst} from '../web/inquiry_plan.mjs';
import {inquiryLimits} from '../web/inquiry_limits.mjs';
import {compareMistakes, replayInquiry} from '../web/inquiry_replay.mjs';

const costs = p => [p.fixed.columns.length, p.perGroup, p.depth];
const wrong = trace => trace.filter(r => r.status === 'wrong').map(r => r.id);

test('先问馆别才省下一问。若本已知道馆别，省下的一问只须分组', () => {
  const claim = libraryClaim(), wire = serializeClaim(claim);
  const {before, current} = parseClaimRecord(wire).bundle;
  const p = planInquiry(current);
  assert.deepEqual(costs(p), [3, 3, 2]);
  const tree = p.groups[0].root;
  assert.deepEqual([tree.column, tree.yes.column, tree.no.column], ['east', 'eastopen', 'westopen']);
  assert.deepEqual(p.allowed.map(id => tryFirst(current.rows, p.allowed, id).depth), [2, 3, 3]);
  assert.deepEqual(wrong(replayInquiry(before, current, planInquiry(before))), ['r6', 'r7']);
  assert.deepEqual(assessClaim(current, resolveClaim(claim)).counterexamples, ['r6']);
  const free = planInquiry({...current, visible: ['east']});
  assert.deepEqual(costs(free), [2, 1, 1]);
  assert.deepEqual(free.groups.map(g => g.columns), [['eastopen'], ['westopen']]);
  assert.equal(serializeClaim({...claim, bundle: {schema: claim.bundle.schema, before, current}}), wire);
});

test('同一表里，先看已有记录和听完新回答再选问题，各省一问', () => {
  const {current} = libraryClaim().bundle;
  const table = {...current, columns: ['site', 's', 'a', 'b', 'c'].map(id => ({id, label: id})),
    visible: ['site'], rows: []};
  function add(site, s, a, b, c) {
    table.rows.push({id: 'r' + table.rows.length, label: '同名',
      values: {site, s, a, b, c}, answer: site ? (s ? a : b) : c});
  }
  for (const c of [true, false]) add(false, false, false, false, c);
  for (let n = 0; n < 8; n++) add(true, !!(n & 4), !!(n & 2), !!(n & 1), false);
  const p = planInquiry(table);
  assert.deepEqual(costs(p), [4, 3, 2]);
  assert.deepEqual(p.groups.map(g => g.depth), [1, 2]);
  assert.ok(replayInquiry(table, table, p).every(r => r.status === 'correct'));
  const blocked = planInquiry(table, ['s', 'a', 'b']);
  assert.equal(blocked.kind, 'blocked');
  assert.deepEqual(blocked.witness, ['r0', 'r1']);
  assert.throws(() => planInquiry(table, ['site']));
  assert.throws(() => planInquiry(table, ['s', 's']));
});

test('空格可能无关。若只靠填全的列失败，不据此断言所有补法都失败或存在可用补法', () => {
  const {current} = libraryClaim().bundle;
  current.rows = [false, true, null].map((east, i) => ({
    id: 'r' + i, label: '重复名', values: {east, eastopen: false, westopen: false}, answer: i !== 2,
  }));
  const p = planInquiry(current);
  assert.deepEqual([p.kind, p.id, p.column], ['pending', 'r2', 'east']);
  for (const value of [true, false]) {
    const filled = structuredClone(current);
    filled.rows[2].values.east = value;
    assert.equal(planInquiry(filled).kind, 'blocked');
  }
  assert.throws(() => tryFirst(current.rows, p.allowed, 'east'));
  assert.throws(() => tryFirst(current.rows, ['east'], 'east'));
  current.rows[2].answer = true;
  const constant = planInquiry({...current, visible: ['east']});
  assert.deepEqual(costs(constant), [0, 0, 0]);
  assert.deepEqual(constant.skipped, [{id: 'r2', column: 'east'}]);
  current.rows[2].answer = null;
  assert.equal(planInquiry(current).kind, 'pending');
  current.rows[1].values.east = false;
  current.rows[1].answer = false;
  assert.deepEqual(planInquiry(current).witness, ['r0', 'r1']);
});

test('交接后新增一件与旧记录完全同读数的反例，旧答会错，新问法也不能保证', () => {
  let claim = editRecord(libraryClaim(), {type: 'pin'});
  claim = editRecord(claim, {type: 'case', label: '馆内暂停借阅',
    values: {east: true, eastopen: true, westopen: true}, answer: false});
  const {before, current} = parseClaimRecord(serializeClaim(claim)).bundle;
  assert.deepEqual(wrong(replayInquiry(before, current, planInquiry(before))), ['r9']);
  assert.deepEqual(planInquiry(current).witness, ['r1', 'r9']);
  const old = planInquiry(before);
  const partial = replayInquiry(before, current, old, ['east', 'eastopen']);
  assert.deepEqual(partial.filter(r => r.status === 'unavailable').map(r => r.id), ['r5', 'r6', 'r7', 'r8']);
});

test('换判断方向，反例随之变化。旧方法答错哪几件不变', () => {
  const claim = libraryClaim();
  const {before, current} = claim.bundle;
  const trace = replayInquiry(before, current, planInquiry(before));
  const direct = compareMistakes(claim, trace);
  assert.deepEqual(direct.counterexamples, ['r6']);
  assert.match(direct.notes.get('r7'), /没说此时结果一定是“否”/);
  const reverse = compareMistakes({...claim, sentence: '只有「东馆开门」，才「能取到书」。'}, trace);
  assert.deepEqual(reverse.counterexamples, ['r7']);
  assert.match(reverse.notes.get('r6'), /没说此时结果一定是“是”/);
  const both = compareMistakes({...claim, sentence: '「能取到书」当且仅当「东馆开门」。'}, trace);
  assert.deepEqual(both.counterexamples, ['r6', 'r7']);
  assert.ok([...both.notes.values()].every(text => text.includes('也推翻')));
  assert.deepEqual(wrong(trace), ['r6', 'r7']);
});

test('接手人只展开旧问法答错的其中一件。第六行已足以推翻只要，第七行还定不了', () => {
  const claim = parseClaimRecord(serializeClaim(libraryClaim()));
  const {before, current} = claim.bundle;
  const [sixth, seventh] = wrong(replayInquiry(before, current, planInquiry(before)));
  const limits = (sentence, id) => inquiryLimits(current, resolveClaim({...claim, sentence}), [id]).possible;
  const either = ['holds', 'refuted', 'vacuous'];
  assert.deepEqual(limits(claim.sentence, sixth), ['refuted']);
  assert.deepEqual(limits(claim.sentence, seventh), either);
  const reverse = '只有「东馆开门」，才「能取到书」。';
  assert.deepEqual(limits(reverse, sixth), either);
  assert.deepEqual(limits(reverse, seventh), ['refuted']);
});
