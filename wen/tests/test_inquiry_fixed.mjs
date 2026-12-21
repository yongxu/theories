import assert from 'node:assert/strict';
import test from 'node:test';
import {fixedQuestions} from '../web/inquiry_fixed.mjs';

// All labels may coincide. Only the recorded bits can distinguish rows.
function snapshot(ids, visible, cases) {
  return {
    question: '现在能取件吗？', observer: '收件人', scope: '本次记录',
    columns: ids.map(id => ({id, label: id})), visible,
    rows: cases.map(([id, bits, answer]) => ({
      id, label: '现场', answer,
      values: Object.fromEntries(ids.map((key, i) => [key, bits[i] === '?' ? null : bits[i] === '1'])),
    })),
  };
}

test('免费消息分两组，每组单问一项就够，事先写定的同一份清单却须两项', () => {
  const table = snapshot(['site', 'code', 'key'], ['site'], [
    ['n1', '000', false], ['y1', '010', true],
    ['n2', '100', false], ['y2', '101', true],
  ]);
  const original = structuredClone(table);
  assert.deepEqual(fixedQuestions(table, ['key', 'code']), {
    kind: 'fixed', columns: ['code', 'key'], essential: [
      {column: 'code', witness: ['y1', 'n1']},
      {column: 'key', witness: ['y2', 'n2']},
    ],
  });
  assert.deepEqual(fixedQuestions(table, ['code']), {kind: 'blocked', witness: ['y2', 'n2']});
  assert.deepEqual(table, original);
});

test('先扣免费消息再比长度，禁问的捷径和未填的无关列都不借用', () => {
  const table = snapshot(['x', 'y', 'f', 'g', 'secret', 'other'], ['f', 'g'], [
    ['yes', '00000?', true], ['nf', '10101?', false],
    ['ng', '10011?', false], ['ny', '01001?', false],
  ]);
  assert.deepEqual(fixedQuestions(table, ['x', 'y']), {
    kind: 'fixed', columns: ['y'], essential: [{column: 'y', witness: ['yes', 'ny']}],
  });
  assert.deepEqual(fixedQuestions(table, ['x']), {kind: 'blocked', witness: ['yes', 'ny']});
  assert.deepEqual(fixedQuestions(table, ['secret']).columns, ['secret']);
});

test('两份最短清单互不相交，平局按表的列次序，删项见证只针对所选方案', () => {
  const table = snapshot(['z', 'b', 'c', 'a'], [], [
    ['zb', '1100', false], ['zc', '1010', false], ['ba', '0101', false],
    ['ca', '0011', false], ['yes', '0000', true],
  ]);
  assert.deepEqual(fixedQuestions(table, ['c', 'b', 'a', 'z']), {
    kind: 'fixed', columns: ['z', 'a'], essential: [
      {column: 'z', witness: ['yes', 'zb']},
      {column: 'a', witness: ['yes', 'ba']},
    ],
  });
  assert.deepEqual(fixedQuestions(table, ['c', 'b']).columns, ['b', 'c']);
});

test('可追加零项时，已知足够、答案恒定与同记录异答分别处理', () => {
  const table = snapshot(['code'], ['code'], [['no', '0', false], ['yes', '1', true]]);
  const none = {kind: 'fixed', columns: [], essential: []};
  assert.deepEqual(fixedQuestions(table, []), none);
  table.visible = [];
  assert.deepEqual(fixedQuestions(table, []), {kind: 'blocked', witness: ['yes', 'no']});
  table.rows[0].values.code = true;
  assert.deepEqual(fixedQuestions(table, ['code']), {kind: 'blocked', witness: ['yes', 'no']});
  table.rows[0].answer = true;
  assert.deepEqual(fixedQuestions(table, []), none);
});

test('不把漏填当作不可行，拒绝重复、未知或已免费可见的问题', () => {
  const table = snapshot(['site', 'code'], ['site'], [['p', '00', true], ['n', '00', false]]);
  for (const allowed of [['code', 'code'], ['site'], ['other'], 'code']) {
    assert.throws(() => fixedQuestions(table, allowed), TypeError);
  }
  for (const row of [
    ['blank', '00', null], ['blank', '?0', true], ['blank', '0?', false],
  ]) {
    const incomplete = snapshot(['site', 'code'], ['site'], [['p', '00', true], ['n', '00', false], row]);
    assert.throws(() => fixedQuestions(incomplete, ['code']), /补全/);
  }
});
