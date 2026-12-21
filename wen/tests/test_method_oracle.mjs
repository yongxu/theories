import assert from 'node:assert/strict';
import test from 'node:test';
import {makeMethod, parseMethod, serializeMethod} from '../web/method_record.mjs';
import {applyMethod} from '../web/method_apply.mjs';

const inputs = [0, 1, 2, 3, 4, 5, 6, 7];
const variables = ['x', 'y', 'z'];
const permutations = [
  ['desk', 'code', 'box'], ['desk', 'box', 'code'],
  ['code', 'desk', 'box'], ['code', 'box', 'desk'],
  ['box', 'desk', 'code'], ['box', 'code', 'desk'],
];
const truth = (mask, index) => Boolean(mask & (1 << index));

function transfer(mask, visible) {
  const current = {
    question: '能借书吗？', observer: '读者', scope: '只看这八种情况',
    columns: [{id: 'x', label: '馆开门'}, {id: 'y', label: '书在馆'}, {id: 'z', label: '持证'}],
    visible,
    rows: inputs.map(i => ({
      id: 'r' + i, label: '原例' + i,
      values: {x: Boolean(i & 1), y: Boolean(i & 2), z: Boolean(i & 4)},
      answer: truth(mask, i),
    })),
  };
  const record = {
    schema: 'wen-claim-v1', sentence: '只要「馆开门」，就「能借书」。', meaning: '能借书',
    bundle: {schema: 'dao-reading-v1', before: structuredClone(current), current},
  };
  const permitted = variables.filter(id => !visible.includes(id));
  return parseMethod(serializeMethod(makeMethod('查借书条件', record, permitted)));
}

function checkTransfers(mask, visible) {
  const method = transfer(mask, visible);
  // On the full cube a hidden bit matters exactly when flipping it alone
  // changes some answer. Derive both slots and outputs without reading the tree.
  const used = variables.filter((id, bit) => visible.includes(id) ||
    inputs.some(i => truth(mask, i) !== truth(mask, i ^ (1 << bit))));
  for (const [x, y, z] of permutations) {
    const names = {x, y, z};
    const binding = Object.fromEntries(used.map(id => [id, names[id]]));
    const table = {
      question: '能取件吗？', observer: '收件人', scope: '只看这八种情况',
      columns: [{id: 'box', label: '柜开'}, {id: 'desk', label: '有人值班'}, {id: 'code', label: '有码'}],
      visible: visible.map(id => names[id]).reverse(),
      rows: [4, 1, 6, 0, 7, 2, 5, 3].map(i => ({
        id: 't' + i, label: '新例' + i,
        values: {desk: Boolean(i & 1), code: Boolean(i & 2), box: Boolean(i & 4)},
      })),
    };
    const permitted = table.columns.map(c => c.id).filter(id => !table.visible.includes(id));
    const expected = table.rows.map(({values}) =>
      truth(mask, Number(values[x]) + 2 * Number(values[y]) + 4 * Number(values[z])));
    for (const flip of [false, true]) {
      const rows = table.rows.map((row, i) => ({...row, answer: expected[i] !== flip}));
      const result = applyMethod(method, {...table, rows}, binding, permitted);
      assert.equal(result.length, rows.length);
      for (const [i, row] of rows.entries()) {
        const context = [mask, x, y, z, row.id, flip].join('/');
        assert.equal(result[i].id, row.id, context);
        assert.equal(result[i].output, expected[i], context);
        assert.equal(result[i].status, flip ? 'wrong' : 'correct', context);
      }
    }
  }
}

test('三变量全部 256 张真值表逐一换名换序，六种绑定下翻转目标答案只影响对错', () => {
  for (let mask = 0; mask < 256; mask++) checkTransfers(mask, []);
});

test('原表先知 z、x，目标表倒序列出这两项，仍应按 x 决定取 y 还是 z', () => {
  checkTransfers(0b11011000, ['z', 'x']);
});

test('只用 x 的问法不接受原表虽准问却未用到的 y', () => {
  const method = transfer(0b10101010, []);
  const table = method.source.bundle.current;
  assert.throws(() => applyMethod(method, table, {x: 'x', y: 'y'}, variables), TypeError);
});
