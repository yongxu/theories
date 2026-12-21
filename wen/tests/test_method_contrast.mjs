import assert from 'node:assert/strict';
import test from 'node:test';
import {libraryClaim} from '../web/inquiry_plan.mjs';
import {applyMethod} from '../web/method_apply.mjs';
import {contrastBindings} from '../web/method_contrast.mjs';
import {makeMethod} from '../web/method_record.mjs';

function table(ids, readings, visible = []) {
  return {
    question: '能取到吗？', scope: '只看这两处', observer: '取书人',
    columns: ids.map(id => ({id, label: id})), visible,
    rows: readings.map((values, i) => ({id: 'r' + i, label: '记录' + i, values, answer: null})),
  };
}

const library = makeMethod('先看书在哪里', libraryClaim());
const first = {east: 'route', eastopen: 'near', westopen: 'far'};
const second = {east: 'route', eastopen: 'far', westopen: 'near'};
const ids = ['route', 'near', 'far'];

test('两处恰好同开同关时，追问能分开两种对应的情形，保留新旧之别', () => {
  const t = table(ids, [
    {route: false, near: true, far: true}, {route: true, near: false, far: false},
  ]);
  const before = structuredClone(t);
  const split = contrastBindings(library, t, first, second, ids);
  assert.equal(split.kind, 'split');
  assert.equal(split.id, null);
  assert.notEqual(split.values.near, split.values.far);
  assert.deepEqual(t, before);
  t.rows.push({id: 'added', label: '补问后', values: split.values, answer: null});
  assert.deepEqual(contrastBindings(library, t, first, second, ids), {...split, id: 'added'});
});

test('先用已有记录。答案、无权读取的列和未走的分支都不参与选择', () => {
  const denied = () => assert.fail('不应读取');
  const t = table([...ids, 'secret'], [{route: true, near: false, far: true, get secret() { return denied(); }}]);
  Object.defineProperty(t.rows[0], 'answer', {get: denied});
  const swap = {...second, westopen: 'secret'};
  assert.deepEqual(contrastBindings(library, t, first, swap, ids), {
    kind: 'split', id: 'r0', values: {route: true, near: false, far: true}, left: false, right: true,
  });
  // The observed path still answers. The other branch would need permission.
  assert.deepEqual(contrastBindings(library, t, swap, swap, ids), {kind: 'partial'});
  assert.deepEqual(contrastBindings(library, t, first, {...first, westopen: 'gone'}, ids), {kind: 'partial'});
});

test('免费分组必须在原先就可见，未知分组不能当作同答，另一组仍能给出分歧', () => {
  const source = libraryClaim();
  const old = source.bundle.current;
  old.visible = ['east'];
  old.rows = old.rows.filter(r => r.values.east);
  const method = makeMethod('只见过东馆', source);
  const a = {east: 'route', eastopen: 'near'}, b = {...a, eastopen: 'far'};
  const t = table(ids, [{route: true, near: false, far: true}]);
  assert.deepEqual(contrastBindings(method, t, a, b, ids), {kind: 'partial'});
  t.visible = ['route'];
  const allowed = ['near', 'far'];
  assert.deepEqual(contrastBindings(method, t, a, a, allowed), {kind: 'partial'});
  assert.deepEqual(contrastBindings(method, t, a, b, allowed), {
    kind: 'split', id: 'r0', values: t.rows[0].values, left: false, right: true,
  });
  t.rows[0].values.near = null;
  assert.deepEqual(contrastBindings(method, t, a, b, allowed).id, null);
});

test('交换对称条件仍处处同答。现表的空白不等于程序在完整读数上缺答', () => {
  const source = libraryClaim();
  for (const r of source.bundle.current.rows) r.answer = r.values.eastopen && r.values.westopen;
  const method = makeMethod('两馆都开', source);
  const a = {eastopen: 'near', westopen: 'far'}, b = {eastopen: 'far', westopen: 'near'};
  const t = table(ids, [{route: true, near: null, far: null}]);
  assert.deepEqual(contrastBindings(method, t, a, b, ['near', 'far']), {kind: 'same'});
  assert.throws(() => contrastBindings(method, t, a, {...b, westopen: 'far'}, ids), TypeError);
  assert.throws(() => contrastBindings(method, t, a, {}, ids), TypeError);
});

test('四列全部换位。逐一重放完整记录，核对每个追问在所有补全上都分开两边', () => {
  const keys = [...ids, 'constructor'];
  const full = table(keys, Array.from({length: 16}, (_, mask) =>
    Object.fromEntries(keys.map((id, i) => [id, Boolean(mask & (1 << i))]))));
  const blank = table(keys, [Object.fromEntries(keys.map(id => [id, null]))]);
  const bindings = [];
  for (const east of keys) for (const eastopen of keys) for (const westopen of keys) {
    if (new Set([east, eastopen, westopen]).size === 3) bindings.push({east, eastopen, westopen});
  }
  for (const allowed of [keys, ids, ['near', 'far']]) {
    const runs = bindings.map(binding => ({
      binding, answers: applyMethod(library, full, binding, allowed).map(step => step.output),
    }));
    for (const a of runs) for (const b of runs) {
      const observed = contrastBindings(library, full, a.binding, b.binding, allowed);
      const question = contrastBindings(library, blank, a.binding, b.binding, allowed);
      const i = a.answers.findIndex((v, j) => v !== null && b.answers[j] !== null && v !== b.answers[j]);
      if (i < 0) {
        const kind = a.answers.includes(null) || b.answers.includes(null) ? 'partial' : 'same';
        assert.deepEqual(observed, {kind});
        assert.deepEqual(question, {kind});
        continue;
      }
      assert.equal(observed.id, full.rows[i].id);
      assert.equal(question.id, null);
      for (const result of [observed, question]) {
        assert.equal(result.kind, 'split');
        const fields = Object.entries(result.values);
        assert.ok(fields.every(([id, value]) => allowed.includes(id) && typeof value === 'boolean'));
        assert.equal(typeof result.left, 'boolean');
        assert.equal(typeof result.right, 'boolean');
        assert.notEqual(result.left, result.right);
        const matches = full.rows.filter(r => fields.every(([id, v]) => r.values[id] === v));
        assert.ok(matches.length);
        if (result.id !== null) assert.ok(matches.includes(full.rows[i]));
        for (const row of matches) {
          const j = full.rows.indexOf(row);
          assert.equal(result.left, a.answers[j]);
          assert.equal(result.right, b.answers[j]);
        }
      }
    }
  }
});
