import assert from 'node:assert/strict';
import test from 'node:test';
import {classify} from '../web/word_classes.mjs';
import {actionNames, compareWords} from '../web/word_actions.mjs';

test('空杯时倒空和不动同答，先倒入再试就能分开。两种装满只换内部状态', () => {
  const machine = {
    step: [[0, 0, 1, 2, 0], [0, 1, 1, 2, 2], [0, 2, 1, 2, 1]],
    read: [[10, 1], [10, 2], [10, 2]],
  };
  const learned = classify(machine);
  assert.deepEqual(actionNames(machine, learned), {
    classes: [[0], [1, 4, 5], [2, 3]], of: [0, 1, 2, 2, 1, 1],
  });
  assert.deepEqual(compareWords(machine, learned, [0], []),
    {prefix: [2], suffix: [], question: 1, left: 1, right: 2});
  assert.equal(compareWords(machine, learned, [2, 0, 3], [0, 2]), null);
  assert.equal(compareWords(machine, learned, Array(100).fill(4), []), null);
});

test('须同时补上前文和后文，平局依次取最早的前文、后文和问题', () => {
  const machine = {
    step: [[0, 0, 1, 1], [2, 0, 0, 0], [2, 2, 3, 3], [3, 3, 3, 3]],
    read: [[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 7, 8]],
  };
  const learned = classify(machine);
  assert.deepEqual(compareWords(machine, learned, [0], [1]),
    {prefix: [2], suffix: [2], question: 1, left: 7, right: 0});
  assert.deepEqual(compareWords(machine, learned, [1], [0]),
    {prefix: [2], suffix: [2], question: 1, left: 0, right: 7});
});

test('空前文要再走两步才分开，换一字前文却能当场分开', () => {
  const machine = {
    step: [[1, 2, 3], [3, 0, 0], [0, 0, 0], [4, 0, 0], [4, 4, 4]],
    read: [[0], [0], [0], [0], [1]],
  };
  const learned = classify(machine);
  assert.deepEqual(learned.distinguish(1, 2).actions, [0, 0]);
  assert.deepEqual(compareWords(machine, learned, [0], [1]),
    {prefix: [2], suffix: [], question: 0, left: 1, right: 0});
});

test('合计等长时先取较短的前文，即使后文会更长', () => {
  const machine = {step: [[1], [2], [3], [3]], read: [[0], [0], [0], [1]]};
  assert.deepEqual(compareWords(machine, classify(machine), [0], []),
    {prefix: [], suffix: [0, 0], question: 0, left: 1, right: 0});
});

test('无动作时仍有空词。拒绝把越界、缺项或文字编号当作动作', () => {
  const machine = {step: [[]], read: [[0]]};
  const learned = classify(machine);
  assert.deepEqual(actionNames(machine, learned), {classes: [[0]], of: [0]});
  assert.equal(compareWords(machine, learned, [], []), null);
  assert.throws(() => compareWords(machine, learned, null, []), TypeError);
  for (const word of [[0], [-1], [0.5], ['0'], Array(1)]) {
    assert.throws(() => compareWords(machine, learned, [], word), RangeError);
  }
});

test('走不到的前态不能作为必须分词的证据', () => {
  const machine = {step:[[0],[0]],read:[[0],[1]]};
  const learned = classify(machine);
  assert.equal(compareWords(machine,learned,[0],[]),null);
  assert.deepEqual(actionNames(machine,learned).classes,[[0,1]]);
});
