import assert from 'node:assert/strict';
import test from 'node:test';
import {libraryClaim} from '../web/inquiry_plan.mjs';
import {audioClaim} from '../web/method_example.mjs';
import {discover} from '../web/reason_discovery.mjs';
import {factor} from '../web/reason_factor.mjs';
import {evaluateForm, forms} from '../web/reason_forms.mjs';
import {renameTree} from '../web/reason_transfer.mjs';

function checkAll(part, candidate, rewrite) {
  const {op, rest} = rewrite;
  const root = op ? {op, left: part, right: rest} : part;
  for (let i = 0; i < 16; i++) {
    const values = [1, 2, 4, 8].map(bit => Boolean(i & bit));
    assert.equal(evaluateForm(root, values), Boolean(candidate.bits & (1 << i)));
  }
}

test('第十次试播后三种候选都能复用分路判断，连未试的六种输入也保持同答', () => {
  const source = discover(libraryClaim().bundle.current).fits[0];
  const part = renameTree(source.root, [1, 0, 2]);
  const report = discover(audioClaim(4).bundle.current);
  assert.equal(report.fits.length, 3);
  assert.equal(report.missing, 6);
  const original = structuredClone(report.fits);
  for (const candidate of report.fits) {
    const rewrite = factor(4, part, candidate);
    assert.equal(rewrite?.op, 'and');
    checkAll(part, candidate, rewrite);
  }
  assert.deepEqual(report.fits, original);
});

test('第九次补查音量后六种候选中四种能改写。未找到的两种中有一种补三项就行', () => {
  const part = renameTree(discover(libraryClaim().bundle.current).fits[0].root, [1, 0, 2]);
  const {fits} = discover(audioClaim(3).bundle.current);
  const unmatched = [];
  for (const candidate of fits) {
    const rewrite = factor(4, part, candidate);
    if (rewrite) checkAll(part, candidate, rewrite);
    else unmatched.push(candidate.bits);
  }
  assert.equal(fits.length, 6);
  assert.deepEqual(new Set(unmatched), new Set([0xb833, 0xb838]));
  // 放宽到“音量打开或没选主轨或备用轨无声”便能写出其中一个。
  const rest = {op: 'or', left: {slot: 3, positive: true}, right: {
    op: 'or', left: {slot: 1, positive: false}, right: {slot: 2, positive: false},
  }};
  checkAll(part, fits.find(f => f.bits === 0xb838), {op: 'and', rest});
});

test('原段相同无需补充，优先用一项，可接且或接或，补充独自足够时不算复用', () => {
  const x = {slot: 0, positive: true}, y = {slot: 1, positive: true};
  const entry = bits => forms(2).find(f => f.bits === bits);
  assert.deepEqual(factor(2, x, entry(0b1010)), {op: null, rest: null});
  assert.deepEqual(factor(2, x, entry(0b1000)), {op: 'and', rest: y});
  assert.deepEqual(factor(2, x, entry(0b1110)), {op: 'or', rest: y});
  assert.equal(factor(2, {value: true}, entry(0b1010)), null);
  assert.equal(factor(2, {value: false}, entry(0b1010)), null);
  assert.throws(() => factor(2, x, {...entry(0b1000), bits: 0b1010}), /不一致/);
});

test('允许补充两次条件，超过上限则留空', () => {
  const x = {slot: 0, positive: true};
  const entry = bits => forms(4).find(f => f.bits === bits);
  const three = entry(0x8080);
  const rewrite = factor(4, x, three);
  assert.equal(rewrite.rest.op, 'and');
  checkAll(x, three, rewrite);
  assert.equal(factor(4, x, entry(0x8000)), null);
});
