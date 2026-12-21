import assert from 'node:assert/strict';
import test from 'node:test';
import {classify} from '../web/word_classes.mjs';

// Independent oracle: visit reachable ordered pairs in breadth-first order.
// A repeated pair cannot improve on its earliest path, even around a cycle.
function search({step, read}, i, j) {
  const queue = [[i, j, []]], seen = new Set();
  for (const [x, y, actions] of queue) {
    const pair = x * step.length + y;
    if (seen.has(pair)) continue;
    seen.add(pair);
    for (let question = 0; question < read[x].length; question++) {
      const left = read[x][question], right = read[y][question];
      if (left !== right) return {actions, question, left, right};
    }
    for (let a = 0; a < step[x].length; a++) {
      queue.push([step[x][a], step[y][a], [...actions, a]]);
    }
  }
  return null;
}

test('穷举三状态、两动作、一个真假问题的 5832 张表，逐对核对同类和最短见证', () => {
  const states = [0, 1, 2];
  for (let code = 0; code < 3 ** 6; code++) {
    const step = states.map(s => [0, 1].map(a => Math.floor(code / 3 ** (2 * s + a)) % 3));
    for (let bits = 0; bits < 8; bits++) {
      const read = states.map(s => [(bits >> s) & 1]);
      const {classes, of, distinguish} = classify({step, read});
      for (const i of states) {
        for (const j of states) {
          const expected = search({step, read}, i, j);
          assert.deepEqual(distinguish(i, j), expected);
          assert.equal(of[i] === of[j], expected === null);
        }
        assert.deepEqual(classes[of[i]], states.filter(j => of[i] === of[j]));
      }
    }
  }
});

test('各自重复都分不开，交替才分开。两串同长时先比动作串，再比问题编号', () => {
  const step = [[0, 0], [2, 3], [0, 4], [5, 0], [4, 4], [5, 5]];
  const read = [[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 2, 7], [1, 0, 0]];
  for (const a of [0, 1]) {
    const alone = classify({step: step.map(row => [row[a]]), read});
    assert.equal(alone.distinguish(0, 1), null);
  }
  // [1, 0] separates on question 0, but [0, 1] takes priority.
  const {distinguish} = classify({step, read});
  assert.deepEqual(distinguish(0, 1), {actions: [0, 1], question: 1, left: 0, right: 2});
  assert.deepEqual(distinguish(1, 0), {actions: [0, 1], question: 1, left: 2, right: 0});
});

test('零动作时只比当下，按状态首次出现编号，读数不能拼接混淆', () => {
  const read = [[12, 3], [1, 23], [12, 3], [0, 0], [1, 23]];
  const {classes, of, distinguish} = classify({step: read.map(() => []), read});
  assert.deepEqual(classes, [[0, 2], [1, 4], [3]]);
  assert.deepEqual(of, [0, 1, 0, 2, 1]);
  assert.equal(distinguish(0, 2), null);
  assert.deepEqual(distinguish(0, 1), {actions: [], question: 0, left: 12, right: 1});
});

test('63 个状态每轮只多一类，直到同走 61 步才能分开头两个状态', () => {
  const step = Array.from({length: 63}, (_, i) => [...Array(7).fill(i), Math.min(62, i + 1)]);
  const read = step.map(() => Array(8).fill(0));
  read[62][7] = Number.MAX_SAFE_INTEGER;
  const {classes, distinguish} = classify({step, read});
  assert.equal(classes.length, 63);
  assert.deepEqual(distinguish(0, 1), {
    actions: Array(61).fill(7), question: 7, left: 0, right: Number.MAX_SAFE_INTEGER,
  });
});

test('改原表或旧见证不改变判断，类表和编号不可改', () => {
  const step = [[0], [2], [2]], read = [[0], [0], [1]];
  const {classes, of, distinguish} = classify({step, read});
  step[1][0] = 0;
  read[2][0] = 0;
  assert.throws(() => { of[0] = 1; }, TypeError);
  assert.throws(() => { classes[0].push(1); }, TypeError);
  assert.throws(() => { classes.pop(); }, TypeError);
  distinguish(0, 1).actions.pop();
  assert.deepEqual(distinguish(0, 1), {actions: [0], question: 0, left: 0, right: 1});
});

test('拒收缺项、不齐、越界与非整数。查询两边都须是现有状态', () => {
  const one = {step: [[]], read: [[0]]};
  const {distinguish} = classify(one);
  assert.equal(distinguish(0, 0), null);
  for (const bad of [null, '0', true, -1, 0.5, NaN, Infinity, Number.MAX_SAFE_INTEGER + 1]) {
    assert.throws(() => classify({...one, read: [[bad]]}));
    assert.throws(() => classify({...one, step: [[bad]]}));
    assert.throws(() => distinguish(bad, 0));
    assert.throws(() => distinguish(0, bad));
  }
  assert.throws(() => distinguish(1, 1));
  for (const bad of [null, {}, {step: [[]]}, {read: [[0]]}]) assert.throws(() => classify(bad));
  for (const bad of [
    {step: [], read: []}, {step: Array(64).fill([]), read: Array(64).fill([0])},
    {step: [[], [0]], read: [[0], [1]]}, {step: [[], []], read: [[0], [1, 2]]},
    {step: [[1]]}, {step: [Array(9).fill(0)]}, {read: [Array(9).fill(0)]},
    {read: []}, {read: [[]]}, {read: [Array(1)]}, {step: Array(1)}, {step: [Array(1)]},
  ]) assert.throws(() => classify({...one, ...bad}));
});
