import assert from 'node:assert/strict';
import test from 'node:test';
import {libraryClaim} from '../web/inquiry_plan.mjs';
import {makeMethod} from '../web/method_record.mjs';
import {candidates} from '../web/method_candidates.mjs';

const method = makeMethod('先问馆别', libraryClaim());
const ids = ['s', 'a', 'b'];
const row = (s, a, b, answer) => ({values: {s, a, b}, answer});
const table = rows => ({columns: ids.map(id => ({id})), visible: [], rows});
const none = {kind: 'complete', total: 0, fit: 0, pending: 0, wrong: 0, examples: []};
const forbidden = () => assert.fail('这里不应读取');

test('三列六种接法，同答的一行全部通过，补齐八种记录只留一种', () => {
  const target = table([row(false, false, false, false)]);
  const first = candidates(method, target, ids);
  assert.deepEqual([first.total, first.fit, first.pending, first.wrong], [6, 6, 0, 0]);
  assert.equal(first.examples.length, 2);
  assert.notDeepEqual(...first.examples);
  for (const binding of first.examples) {
    assert.deepEqual(Object.keys(binding), ['east', 'eastopen', 'westopen']);
    assert.deepEqual(new Set(Object.values(binding)), new Set(ids));
  }
  for (let n = 1; n < 8; n++) {
    const s = !!(n & 4), a = !!(n & 2), b = !!(n & 1);
    target.rows.push(row(s, a, b, s ? a : b));
  }
  target.columns.push({id: 'east'});
  for (const column of target.columns) Object.defineProperty(column, 'label', {get: forbidden});
  for (const item of target.rows) {
    Object.defineProperty(item.values, 'east', {get: forbidden});
    Object.defineProperty(item, 'label', {get: forbidden});
    Object.defineProperty(item, 'id', {get: forbidden});
  }
  const stored = {program: method.program, get source() { return forbidden(); }};
  assert.deepEqual(candidates(stored, target, ['b', 's', 'a']), {
    ...none, total: 6, fit: 1, wrong: 5, examples: [{east: 's', eastopen: 'a', westopen: 'b'}],
  });
});

test('缺值只影响经过它的分支，已有错答不会被另一行的未知遮住', () => {
  const target = table([row(true, false, null, true)]);
  assert.deepEqual(candidates(method, target, ids), {
    ...none, total: 6, fit: 1, pending: 4, wrong: 1,
    examples: [{east: 'a', eastopen: 'b', westopen: 's'}],
  });
  target.rows.unshift(row(true, true, true, null));
  assert.deepEqual(candidates(method, target, ids), {...none, total: 6, pending: 5, wrong: 1});
  target.rows.reverse();
  assert.deepEqual(candidates(method, target, ids), {...none, total: 6, pending: 5, wrong: 1});
});

test('原先已见的列只能接到现表已见列，原追问可接剩下的已见列，未见分组待定', () => {
  const source = libraryClaim();
  source.bundle.current = structuredClone(source.bundle.before);
  source.bundle.current.visible = ['east'];
  const grouped = makeMethod('已知馆别', source);
  const target = table([row(false, true, true, true)]);
  assert.deepEqual(candidates(grouped, target, ids), none);
  target.visible = ['s', 'a'];
  assert.deepEqual(candidates(grouped, target, ['b']), {
    ...none, total: 4, fit: 1, pending: 2, wrong: 1, examples: [{east: 'a', eastopen: 'b'}],
  });
  target.rows[0].values.a = false;
  Object.defineProperty(target.rows[0], 'answer', {get: forbidden});
  assert.deepEqual(candidates(grouped, target, ['b']), {...none, total: 4, pending: 4});
});

test('常答只有一份空接法，列不足没有接法，许可在两种情况下都必须有效', () => {
  const source = libraryClaim();
  source.bundle.current.rows.length = 1;
  const constant = makeMethod('直接答是', source);
  const target = table([row(null, null, null, true)]);
  assert.deepEqual(candidates(constant, target, []), {...none, total: 1, fit: 1, examples: [{}]});
  assert.deepEqual(candidates(method, target, ['a', 's']), none);
  target.visible = ['s'];
  for (const bad of [undefined, null, 'a', ['a', 'a'], ['s'], ['missing'], Array(1)]) {
    for (const plan of [constant, method]) assert.throws(() => candidates(plan, target, bad), TypeError);
  }
});

test('八列选五列有 6720 种，读行之前就报告超限。九列接八列仍算零种', () => {
  const source = libraryClaim(), current = source.bundle.current;
  current.rows.length = 1;
  for (let i = 0; i < 6; i++) {
    const id = 'v' + i;
    current.columns.push({id, label: id});
    current.rows[0].values[id] = false;
  }
  const columns = current.columns.slice(0, 8);
  const target = {columns, visible: columns.map(c => c.id), get rows() { return forbidden(); }};
  current.visible = target.visible.slice(0, 5);
  const many = makeMethod('先看五条记录', source);
  assert.deepEqual(candidates(many, target, []), {kind: 'limit'});
  assert.throws(() => candidates(many, target, ['missing']), TypeError);
  current.visible = current.columns.map(c => c.id);
  assert.deepEqual(candidates(makeMethod('先看九条记录', source), target, []), none);
});
