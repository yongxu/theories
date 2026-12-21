import assert from 'node:assert/strict';
import test from 'node:test';
import {evaluateForm, forms} from '../web/reason_forms.mjs';

function inspect(node, inputs) {
  assert.ok(Object.isFrozen(node));
  if ('value' in node) {
    assert.equal(typeof node.value, 'boolean');
    return {cost: 0, answers: inputs.map(() => node.value)};
  }
  if ('slot' in node) {
    assert.ok(Number.isInteger(node.slot) && node.slot >= 0 && node.slot < inputs[0].length);
    assert.equal(typeof node.positive, 'boolean');
    return {cost: 1, answers: inputs.map(row => node.positive ? row[node.slot] : !row[node.slot])};
  }
  assert.ok(node.op === 'and' || node.op === 'or');
  const a = inspect(node.left, inputs), b = inspect(node.right, inputs);
  const answers = a.answers.map((yes, i) => node.op === 'or' ? yes || b.answers[i] : yes && b.answers[i]);
  return {cost: a.cost + b.cost, answers};
}

const pack = answers => answers.reduce((sum, yes, i) => sum + (yes ? 2 ** i : 0), 0);

test('一至四个变量逐式复读所有输入，按出现次数计费，同一真值向量只留一式', () => {
  for (let n = 1; n <= 4; n++) {
    const inputs = Array.from({length: 2 ** n}, (_, i) =>
      Array.from({length: n}, (_, j) => Math.floor(i / 2 ** j) % 2 === 1));
    const list = forms(n);
    assert.ok(Object.isFrozen(list));
    const costs = new Map();
    let last = 0;
    for (const entry of list) {
      assert.ok(Object.isFrozen(entry));
      const {bits, cost, root} = entry;
      assert.ok(last <= cost && cost <= 6);
      last = cost;
      assert.ok(!costs.has(bits));
      costs.set(bits, cost);
      const actual = inspect(root, inputs);
      assert.equal(actual.cost, cost);
      assert.equal(pack(actual.answers), bits);
      inputs.forEach((row, i) => assert.equal(evaluateForm(root, row), actual.answers[i]));
    }

    // Check closure instead of regenerating the list. By induction every
    // allowed expression must have a representative no more expensive.
    assert.equal(costs.get(0), 0);
    assert.equal(costs.get(2 ** inputs.length - 1), 0);
    for (let j = 0; j < n; j++) {
      assert.equal(costs.get(pack(inputs.map(row => row[j]))), 1);
      assert.equal(costs.get(pack(inputs.map(row => !row[j]))), 1);
    }
    for (const a of list) for (const b of list) {
      const budget = a.cost + b.cost;
      if (budget > 6) break;
      assert.ok(costs.get(a.bits & b.bits) <= budget);
      assert.ok(costs.get(a.bits | b.bits) <= budget);
    }
  }
});

test('可重用变量，次数恰为六仍收录，超出范围的函数不补猜', () => {
  assert.equal(forms(2).length, 16);
  assert.equal(forms(2).find(f => f.bits === 0b0110).cost, 4); // x xor y
  assert.equal(forms(4).find(f => f.bits === 0x6000).cost, 6); // (x xor y) and z and w
  assert.ok(!forms(3).some(f => f.bits === 0x96)); // odd parity
});

test('拒绝越界槽数、未填读数和短路分支中的缺项', () => {
  for (const n of [0, 5, 2.5, '2', NaN]) assert.throws(() => forms(n), RangeError);
  const atom = {slot: 0, positive: false};
  for (const values of [[], [null], [0], Array(1), [false, undefined]]) {
    assert.throws(() => evaluateForm(atom, values), TypeError);
  }
  const branch = {op: 'or', left: atom, right: {slot: 1, positive: true}};
  assert.throws(() => evaluateForm(branch, [false]), TypeError);
});
