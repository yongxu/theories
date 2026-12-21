import assert from 'node:assert/strict';
import test from 'node:test';
import {audioClaim, bothTracks, libraryMethod} from '../web/method_example.mjs';
import {makeMethod, parseMethod, serializeMethod} from '../web/method_record.mjs';
import {canRestore, testReadings, traceWords, trialNote} from '../web/method_trial.mjs';
import {candidates} from '../web/method_candidates.mjs';
import {planInquiry} from '../web/inquiry_plan.mjs';
import {applyMethod, methodSlots} from '../web/method_apply.mjs';
import {parseClaimRecord, serializeClaim} from '../web/claim_record.mjs';

const current = stage => audioClaim(stage).bundle.current;
const available = t => t.columns.map(c => c.id);
const identity = m => Object.fromEntries(methodSlots(m).map(id => [id, id]));
const transfer = m => parseMethod(serializeMethod(m));
const source = libraryMethod();

test('四次试播看不出两种接法的差别。换来的新记录检验原先的分歧，不能把试想补进事实', () => {
  const method = transfer(source);
  const record = audioClaim(0), saved = serializeClaim(record);
  const t = record.bundle.current, ids = available(t);
  const {total, fit, examples} = candidates(method, t, ids);
  assert.deepEqual([total, fit], [6, 2]);
  const first = testReadings(method, t, examples, ids);
  assert.deepEqual(first.trials.map(r => r.correct), [4, 4]);
  assert.equal(first.witness.id, null);
  const note = trialNote(method, record, ids, first);
  assert.match(note, /只是一种试想/);
  assert.equal(serializeClaim(record), saved);
  const eight = current(1);
  const match = eight.rows.find(r => Object.entries(first.witness.values).every(([key, value]) => r.values[key] === value));
  assert.ok(match);
  assert.equal(match.answer, first.witness.left);
  assert.notEqual(match.answer, first.witness.right);
  const second = testReadings(method, eight, examples, ids);
  assert.deepEqual(second.trials.map(r => r.wrong), [0, 4]);
  assert.ok(second.witness.id);
  assert.equal(candidates(method, eight, ids).fit, 1);
  assert.deepEqual(transfer(method), source);
});

test('第九次同读异答。加一个独立读数后旧树的所有换位仍失败，重选问题才够用', () => {
  const t = current(2), basis = current(3);
  assert.deepEqual(planInquiry(t).witness, ['take1', 'take9']);
  assert.equal(candidates(source, t, available(t)).wrong, 6);
  const {total, wrong} = candidates(source, basis, available(basis));
  assert.deepEqual([total, wrong], [24, 24]);
  const p = planInquiry(basis);
  assert.equal(p.depth, 3);
  const fresh = transfer(makeMethod('重听', audioClaim(3)));
  assert.ok(applyMethod(fresh, basis, identity(fresh), available(basis)).every(r => r.status === 'correct'));
});

test('同样拟合九件的两种换位，读数填全时处处同答。拿走音量读数，能走到的地方却有不同', () => {
  const m = transfer(makeMethod('重听', audioClaim(3)));
  const t = current(3), ids = available(t);
  const {fit, examples} = candidates(m, t, ids);
  assert.equal(fit, 2);
  const {trials, witness} = testReadings(m, t, examples, ids);
  assert.equal(witness.kind, 'same');
  assert.deepEqual(trials.map(trial => trial.correct), [9, 9]);
  const restricted = testReadings(m, t, examples, ids.filter(id => id !== 'volume'));
  assert.equal(restricted.witness.kind, 'partial');
  assert.notEqual(restricted.trials[0].undetermined, restricted.trials[1].undetermined);
});

test('看过九件后构造第十件，另一个同样符合旧材料的解释给出不同预判', () => {
  const trained = audioClaim(3), method = transfer(makeMethod('分路与音量', trained));
  const ten = parseClaimRecord(serializeClaim(audioClaim(4))).bundle.current;
  assert.deepEqual(ten.rows.slice(0, 9), trained.bundle.current.rows);
  assert.ok(ten.rows.every(row => bothTracks(row.values) === row.answer));
  const trace = applyMethod(method, ten, identity(method), available(ten));
  assert.deepEqual(trace.filter(r => r.status === 'wrong').map(r => r.id), ['take10']);
  assert.equal(trace.at(-1).output, true);
  assert.equal(trace.at(-1).steps.some(step => step.column === 'volume'), false);
  assert.equal(candidates(method, ten, available(ten)).fit, 0);
});

test('恢复旧对应须另经确认，改了词义或列名就不能恢复。路径上缺列要说明停因', () => {
  const old = audioClaim(3), changed = audioClaim(4);
  const binding = [identity(makeMethod('试播', old))];
  assert.equal(canRestore(old, changed, binding), true);
  assert.equal(canRestore(old, {...changed, meaning: '别的结果'}, binding), false);
  const t = changed.bundle.current;
  t.columns[0].label = '主轨无声';
  assert.equal(canRestore(old, changed, binding), false);
  t.columns.shift();
  const trace = applyMethod(makeMethod('试播', old), t, binding[0], available(t));
  assert.match(traceWords(t, trace[0]), /已移除的列 \[track\]/);
});
