import assert from 'node:assert/strict';
import test from 'node:test';
import {libraryClaim} from '../web/inquiry_plan.mjs';
import {makeMethod} from '../web/method_record.mjs';
import {applyMethod, bindMethod, checkBinding, methodSlots} from '../web/method_apply.mjs';

const method = makeMethod('先问书在哪一馆', libraryClaim());
const binding = {east: 'local', eastopen: 'desk', westopen: 'counter'};
const permitted = ['counter', 'local', 'desk'];
const target = () => ({
  question: '现在能取件吗？', observer: '收件人', scope: '按分派的取件点判断',
  columns: [{id: 'counter', label: '营业'}, {id: 'desk', label: '营业'}, {id: 'local', label: '在本站'}],
  visible: [],
  rows: [
    {id: 'b', label: '同名', values: {counter: false, desk: true, local: true}, answer: true},
    {id: 'a', label: '同名', values: {counter: false, desk: true, local: false}, answer: true},
  ],
});
const step = (column, value) => ({column, value});
const result = (id, status, output, stop, ...steps) => ({id, status, output, steps, stop});
const forbidden = () => assert.fail('不应读取此项');

test('实际用列按原分组顺序、先是后否列一次，重复列的另一支仍须遍历', () => {
  assert.deepEqual(methodSlots(method), ['east', 'eastopen', 'westopen']);
  const ask = (column, yes = {answer: true}, no = {answer: false}) => ({column, yes, no});
  const program = {visible: ['v', 'u'], groups: [
    {seen: [true, false], root: ask('a', ask('b', ask('c')), ask('b', ask('d')))},
    {seen: [false, true], root: ask('e')},
  ]};
  assert.deepEqual(methodSlots({program}), ['v', 'u', 'a', 'b', 'c', 'd', 'e']);
});

test('异地同名、列序相反也只按绑定走，错答照记；对换绑定会改答', () => {
  const table = target();
  const copy = structuredClone({method, table, binding, permitted});
  assert.deepEqual(applyMethod(method, table, binding, permitted), [
    result('b', 'correct', true, null, step('local', true), step('desk', true)),
    result('a', 'wrong', false, null, step('local', false), step('counter', false)),
  ]);
  const swapped = {...binding, eastopen: 'counter', westopen: 'desk'};
  assert.deepEqual(applyMethod(method, table, swapped, permitted), [
    result('b', 'wrong', false, null, step('local', true), step('counter', false)),
    result('a', 'correct', true, null, step('local', false), step('desk', true)),
  ]);
  assert.deepEqual({method, table, binding, permitted}, copy);
});

test('必须明确一一对应并单列追问许可，不能凭列名补齐', () => {
  const table = target();
  assert.deepEqual(checkBinding(method, table, binding, permitted), new Map(Object.entries(binding)));
  for (const bad of [null, [], {}, Object.create(binding), {...binding, extra: 'desk'},
    {...binding, east: ''}, {...binding, eastopen: 'counter'}]) {
    assert.throws(() => applyMethod(method, table, bad, permitted), TypeError);
  }
  for (const bad of [undefined, null, 'desk', ['desk', 'desk'], ['missing']]) {
    assert.throws(() => applyMethod(method, table, binding, bad), TypeError);
  }
  table.visible = ['local'];
  assert.throws(() => applyMethod(method, table, binding, permitted), /可见/);
});

test('免费列不能改成临时追问；原追问变得可见时仍照原顺序走', () => {
  const source = libraryClaim();
  source.bundle.current.visible = ['east'];
  const grouped = makeMethod('已知地点', source);
  const table = target();
  assert.deepEqual(applyMethod(grouped, table, binding, permitted), [
    result('b', 'unavailable', null, 'local'), result('a', 'unavailable', null, 'local'),
  ]);
  table.visible = ['desk', 'local'];
  assert.deepEqual(applyMethod(grouped, table, binding, ['counter']), [
    result('b', 'correct', true, null, step('desk', true)),
    result('a', 'wrong', false, null, step('counter', false)),
  ]);
});

test('未获许、未走到的列与行名都不得偷看，没到叶子也不能看答案', () => {
  const table = target();
  for (const row of table.rows) {
    Object.defineProperty(row, 'label', {get: forbidden});
    Object.defineProperty(row.values, 'counter', {get: forbidden});
  }
  const [first, second] = table.rows;
  Object.defineProperty(second, 'answer', {get: forbidden});
  Object.defineProperty(second.values, 'desk', {get: forbidden});
  const reads = [];
  Object.defineProperty(first.values, 'desk', {get() { reads.push('desk'); return true; }});
  Object.defineProperty(first, 'answer', {get() { reads.push('answer'); return true; }});
  assert.deepEqual(applyMethod(method, table, binding, ['local', 'desk']), [
    result('b', 'correct', true, null, step('local', true), step('desk', true)),
    result('a', 'unavailable', null, 'counter', step('local', false)),
  ]);
  assert.deepEqual(reads, ['desk', 'answer']);
});

test('绑定后列消失只截断相关路径，另一条仍能走到未知结果', () => {
  const table = target();
  table.columns.shift();
  for (const row of table.rows) delete row.values.counter;
  table.rows[0].answer = null;
  assert.deepEqual(applyMethod(method, table, binding, ['local', 'desk']), [
    result('b', 'unknown', true, null, step('local', true), step('desk', true)),
    result('a', 'unavailable', null, 'counter', step('local', false)),
  ]);
});

test('初读缺值、未见过的初读组合与追问时缺值分开，未用到的许可列不用绑定', () => {
  const source = libraryClaim();
  source.bundle.current = structuredClone(source.bundle.before);
  source.bundle.current.visible = ['east'];
  const old = makeMethod('只有东馆留书时', source);
  assert.deepEqual(methodSlots(old), ['east', 'eastopen']);
  const table = target();
  table.visible = ['local'];
  const run = bindMethod(old, table, {east: 'local', eastopen: 'desk'}, ['desk']);
  assert.deepEqual(run({local: null}), {status: 'unknown', output: null, steps: [], stop: 'local'});
  assert.deepEqual(run({local: false}), {status: 'unseen', output: null, steps: [], stop: null});
  assert.deepEqual(run({local: true, desk: null}), {status: 'unknown', output: null, steps: [], stop: 'desk'});
  assert.deepEqual(run({local: true, desk: false}), {
    status: 'answered', output: false, steps: [step('desk', false)], stop: null,
  });
});
