import assert from 'node:assert/strict';
import test from 'node:test';
import {extraQuestions} from '../web/word_basis.mjs';

function check(machine, oldOf, questions) {
  for (const q of questions) {
    const values = machine.step.map((_, s) => {
      const end = q.actions.reduce((t, a) => machine.step[t][a], s);
      return machine.read[end][q.question];
    });
    assert.deepEqual(q.values, values);
    const [i, j] = q.witness;
    assert.equal(oldOf[i], oldOf[j]);
    for (const other of questions) assert.equal(other.values[i] !== other.values[j], q === other);
  }
  return [questions.length, questions.reduce((n, q) => n + q.actions.length, 0)];
}

test('actions replay in forward order, and equal vectors share a shortest representative', () => {
  const machine = {step: [[0, 0], [0, 0], [0, 1], [2, 0]], read: [[0, 0], [1, 1], [0, 0], [0, 0]]};
  assert.deepEqual(extraQuestions(machine, [0, 1, 2, 0]), {
    total: 4, questions: [{actions: [0, 1], question: 0, values: [0, 0, 0, 1], witness: [0, 3]}],
  });
  assert.deepEqual(extraQuestions(machine, [0, 1, 2, 3]), {total: 4, questions: []});
  const same = {step: [[], []], read: [[0, 7], [0, 7]]};
  assert.deepEqual(extraQuestions(same, [0, 0]), {total: 2, questions: []});
});

test('one delayed question beats two immediate questions', () => {
  const step = [[0], [1], [3], [3]];
  const read = [[0, 0], [1, 0], [0, 1], [2, 1]];
  const {questions} = extraQuestions({step, read}, [0, 0, 0, 1]);
  assert.equal(questions.length, 1);
  assert.deepEqual(questions[0].actions, [0]);
  assert.equal(questions[0].question, 0);
});

// Independent small oracle: append actions to state transformations, then
// check every subset of distinct readings (at most eight binary vectors).
function brute({step, read}, oldOf) {
  const paths = new Map([['0,1,2', {ends: [0, 1, 2], cost: 0}]]);
  const readings = new Map();
  for (const {ends, cost} of paths.values()) {
    const vector = ends.map(s => read[s][0]).join('');
    if (!readings.has(vector)) readings.set(vector, cost);
    for (const a of step[0].keys()) {
      const next = ends.map(s => step[s][a]);
      if (!paths.has(next.join())) paths.set(next.join(), {ends: next, cost: cost + 1});
    }
  }
  const all = [...readings.keys()];
  const classes = vectors => new Set(oldOf.map((old, i) => [old, ...vectors.map(v => v[i])].join())).size;
  const target = classes(all);
  let score = [Infinity, Infinity];
  for (let mask = 0; mask < 2 ** all.length; mask++) {
    const subset = all.filter((_, i) => mask & (1 << i));
    if (classes(subset) !== target) continue;
    const cost = subset.reduce((n, v) => n + readings.get(v), 0);
    if (subset.length < score[0] || (subset.length === score[0] && cost < score[1])) {
      score = [subset.length, cost];
    }
  }
  const {total, questions} = extraQuestions({step, read}, oldOf);
  assert.equal(total, all.length);
  assert.equal(classes(questions.map(q => q.values)), target);
  assert.deepEqual(check({step, read}, oldOf, questions), score);
}

test('minimum count and total action cost agree with enumeration for 216 three-state machines', () => {
  for (let f = 0; f < 27; f++) {
    const step = [0, 1, 2].map(s => [Math.floor(f / 3 ** s) % 3, (s + 1) % 3]);
    for (let r = 0; r < 8; r++) {
      const read = [0, 1, 2].map(s => [(r >> s) & 1]);
      brute({step, read}, [0, 0, 0]);
      brute({step, read}, read.flat());
    }
  }
});

test('deleting the last item splits the 17 former classes into all 31 histories', () => {
  const words = [''];
  for (const w of words) if (w.length < 4) words.push(w + '1', w + '2');
  const step = words.map(w => [(w + 1).slice(-4), (w + 2).slice(-4), '1', '2', '', w.slice(0, -1)]
    .map(v => words.indexOf(v)));
  const read = words.map(w => [Number(w.at(-1) ?? 0), Number(w[0] ?? 0)]);
  const tail = read.map(([last]) => last);
  function labels(oldOf, questions) {
    const keys = words.map((_, s) => [oldOf[s], ...questions.map(q => q.values[s])].join());
    return keys.map(key => keys.indexOf(key));
  }
  const before = {step: step.map(row => row.slice(0, -1)), read};
  const prior = extraQuestions(before, tail);
  assert.equal(prior.total, 11);
  assert.deepEqual(check(before, tail, prior.questions), [3, 3]);
  const plan = questions => questions.map(q => [q.actions, q.question]);
  assert.deepEqual(plan(prior.questions), [[[], 1], [[0], 1], [[0, 0], 1]]);
  const former = labels(tail, prior.questions);
  assert.equal(new Set(former).size, 17);
  assert.equal(former[words.indexOf('1')], former[words.indexOf('11')]);
  for (const oldOf of [tail, former]) {
    const {total, questions} = extraQuestions({step, read}, oldOf);
    assert.equal(total, 31);
    assert.deepEqual(check({step, read}, oldOf, questions), [3, 6]);
    assert.deepEqual(plan(questions), [[[5], 0], [[5, 5], 0], [[5, 5, 5], 0]]);
    assert.equal(new Set(labels(oldOf, questions)).size, 31);
  }
});

test('oversized closures and searches fail explicitly', () => {
  const states = Array.from({length: 17}, (_, i) => i);
  const step = states.map(i => [i === 7 ? 0 : i === 16 ? 8 : i + 1]);
  const read = states.map(i => [Number(i === 0 || i === 8)]);
  // Independent rotations of lengths 8 and 9 give 72 answer vectors.
  assert.throws(() => extraQuestions({step, read}, states), {name: 'RangeError', message: /64/});
  const cycle = Array.from({length: 31}, (_, i) => [(i + 1) % 31]);
  const blocks = cycle.map((_, i) => [Number(i < 8), Number(i < 9)]);
  const full = {step: cycle.map(([next]) => [next, 0, 30]), read: blocks};
  assert.equal(extraQuestions(full, cycle.flat()).total, 64);
  assert.throws(() => extraQuestions({step: cycle, read: blocks}, cycle.map(() => 0)),
    {name: 'RangeError', message: /50000/});
});

test('旧名不得少行或缺格', () => {
  const m = {step:[[1],[0]],read:[[0],[1]]};
  for (const ids of [[0],[0,,],[-1,0]]) assert.throws(()=>extraQuestions(m,ids));
});
