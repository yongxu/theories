import assert from 'node:assert/strict';
import test from 'node:test';
import {libraryClaim, planInquiry} from '../web/inquiry_plan.mjs';
import {replayInquiry} from '../web/inquiry_replay.mjs';

const row = (id, code, ready, answer, site = true) => ({
  id, label: '同名情形', values: {site, late: false, spare: null, code, ready}, answer,
});
const before = {
  question: '现在能取件吗？', observer: '收件人', scope: '只问自助取件',
  columns: ['site', 'late', 'spare', 'code', 'ready'].map(id => ({id, label: id})),
  visible: ['late', 'spare', 'site'],
  rows: [row('a', false, true, false), row('b', true, false, false),
    row('c', true, true, true), row('d', true, true, false, false)],
};
const leaf = (answer, id) => ({answer, rows: [id]});
const plan = {
  kind: 'plan', visible: ['site', 'late'], allowed: ['code', 'ready'],
  groups: [
    {seen: [true, false], root: {column: 'code', no: leaf(false, 'a'),
      yes: {column: 'ready', yes: leaf(true, 'c'), no: leaf(false, 'b')}}},
    {seen: [false, false], root: leaf(false, 'd')},
  ],
};
const check = (current, tree = plan) => replayInquiry(before, current, tree);
const step = (column, value) => ({column, value});
const result = (id, status, output = null, ...steps) => ({id, status, output, steps});

test('复用原分组顺序，忽略未用的可见列，叶子中的旧行号不能左右新判断', () => {
  const current = {...before, visible: ['late', 'site'], rows: [
    row('c', false, null, true), row('new', true, true, false),
    row('b', true, false, false), row('x', null, null, false, false),
  ]};
  const copy = structuredClone({before, current, plan});
  assert.deepEqual(check(current), [
    result('c', 'wrong', false, step('code', false)),
    result('new', 'wrong', true, step('code', true), step('ready', true)),
    result('b', 'correct', false, step('code', true), step('ready', false)),
    result('x', 'correct', false),
  ]);
  assert.deepEqual({before, current, plan}, copy);
});

test('缺读数、未见过的组合、追问无答和到了叶子还不知对错各自停在原处', () => {
  const fresh = row('fresh', true, true, true);
  fresh.values.late = true;
  const rows = [row('free', true, true, true, null), fresh,
    row('open', true, null, false), row('leaf', false, true, null)];
  assert.deepEqual(check({...before, rows}), [
    result('free', 'unknown'), result('fresh', 'unseen'),
    result('open', 'unknown', null, step('code', true)),
    result('leaf', 'unknown', false, step('code', false)),
  ]);
});

test('问句、范围、观察者或原分组所需的列改变，不能沿用答案', () => {
  for (const key of ['question', 'scope', 'observer']) {
    assert.deepEqual(check({...before, [key]: '另一种约定'}), before.rows.map(r => result(r.id, 'changed')));
  }
  const selected = structuredClone(before);
  selected.columns.find(c => c.id === 'site').label = '另一个站点';
  assert.deepEqual(check(selected), before.rows.map(r => result(r.id, 'changed')));
  assert.deepEqual(check({...before, visible: ['late']}), before.rows.map(r => result(r.id, 'unavailable')));
});

test('改名或缺列只截断实际走到这一步的路径，先前答复保留', () => {
  for (const status of ['changed', 'unavailable']) {
    const table = structuredClone(before);
    if (status === 'changed') table.columns.find(c => c.id === 'ready').label = '明天可用';
    else {
      table.columns = table.columns.filter(c => c.id !== 'ready');
      for (const item of table.rows) delete item.values.ready;
    }
    assert.deepEqual(check(table), [
      result('a', 'correct', false, step('code', false)),
      result('b', status, null, step('code', true)),
      result('c', status, null, step('code', true)),
      result('d', 'correct', false),
    ]);
  }
});

test('在叶子前不看结果，只读实际走到的列，不看行名', () => {
  const forbidden = () => assert.fail('读了无关字段');
  const r = row('q', false, true, false);
  const reads = [];
  Object.defineProperties(r.values, {
    spare: {get: forbidden}, ready: {get: forbidden},
    code: {get() { reads.push('code'); return false; }},
  });
  Object.defineProperties(r, {
    label: {get: forbidden},
    answer: {get() { reads.push('answer'); return false; }},
  });
  assert.deepEqual(check({...before, rows: [r]}), [result('q', 'correct', false, step('code', false))]);
  assert.deepEqual(reads, ['code', 'answer']);
  const open = row('u', true, null, true);
  Object.defineProperty(open, 'answer', {get: forbidden});
  assert.deepEqual(check({...before, rows: [open]}), [result('u', 'unknown', null, step('code', true))]);
});

test('无免费读数也可沿空组合走到叶子；没有方案则拒绝', () => {
  const tree = {kind: 'plan', visible: [], allowed: [], groups: [{seen: [], root: leaf(false, 'd')}]};
  const table = {...before, rows: [before.rows[3]], visible: []};
  assert.deepEqual(replayInquiry(table, table, tree), [result('d', 'correct', false)]);
  assert.throws(() => check(before, {kind: 'blocked'}), /追问方案/);
});

test('撤回追问许可时先停再读，未走到该问题的路径照旧；已可见的消息仍可读', () => {
  const current = structuredClone(before);
  for (const item of current.rows) {
    Object.defineProperty(item.values, 'ready', {get() { assert.fail('提前读了已撤回的消息'); }});
  }
  assert.deepEqual(replayInquiry(before, current, plan, ['code']), [
    result('a', 'correct', false, step('code', false)),
    result('b', 'unavailable', null, step('code', true)),
    result('c', 'unavailable', null, step('code', true)),
    result('d', 'correct', false),
  ]);
  const publicCode = {...before, visible: ['site', 'late', 'code']};
  assert.deepEqual(replayInquiry(before, publicCode, plan, ['ready']), check(before));
  const hiddenSite = {...before, visible: ['late']};
  assert.deepEqual(replayInquiry(before, hiddenSite, plan, ['site', 'code', 'ready']),
    before.rows.map(r => result(r.id, 'unavailable')));
});

test('东馆的旧问法遇到西馆留书，在两馆开闭不同时失效', () => {
  const {before, current} = libraryClaim().bundle;
  const old = planInquiry(before);
  const replay = replayInquiry(before, current, old);
  assert.deepEqual(replay.filter(r => r.status === 'wrong'), [
    result('r6', 'wrong', true, step('eastopen', true)),
    result('r7', 'wrong', false, step('eastopen', false)),
  ]);
  assert.equal(replay.filter(r => r.status === 'correct').length, 6);
});
