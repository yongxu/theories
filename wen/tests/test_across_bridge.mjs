import assert from 'node:assert/strict';
import test from 'node:test';
import {allLaws, bridge} from '../web/across_bridge.mjs';

test('四拍能译成两拍，反过来空词与走两步就分开了', () => {
  const four = [[1], [2], [3], [0]], two = [[1], [0]];
  assert.deepEqual(bridge(four, two), {ok: true, map: [0, 1, 0, 1], preimage: [0, 1], onto: true});
  assert.deepEqual(bridge(two, four), {
    ok: false, source: 0, left: {path: [], end: 0}, right: {path: [0, 0], end: 2},
  });
  assert.deepEqual(allLaws(four, two), {ok: true, count: 4});
  assert.deepEqual(allLaws(two, four), {
    ok: false, start: 0, left: {path: [], end: 0}, right: {path: [0, 0], end: 2},
  });
});

test('原来先甲后乙与先乙后甲同态，译后各到一处', () => {
  const source = [[1, 2], [1, 3], [3, 2], [3, 3]];
  const target = [[1, 2], [1, 3], [4, 2], [3, 3], [4, 4]];
  assert.deepEqual(bridge(source, target), {
    ok: false, source: 3, left: {path: [0, 1], end: 3}, right: {path: [1, 0], end: 4},
  });
});

test('译不到的新状态保留空缺，不能据此声称覆盖了新机的全部起点', () => {
  assert.deepEqual(bridge([[1], [0]], [[2], [1], [0]]), {
    ok: true, map: [0, 2], preimage: [0, null, 1], onto: false,
  });
  assert.deepEqual(bridge([[]], [[], []]), {ok: true, map: [0], preimage: [0, null], onto: false});
  assert.deepEqual(allLaws([[]], [[], []]), {ok: true, count: 1});
  const target = [[0, 0], [0, 1]];
  assert.deepEqual(bridge([[0, 0]], target), {ok: true, map: [0], preimage: [0, null], onto: false});
  assert.notEqual(target[1][0], target[1][1]); // 旧机同用的两字只在外加起点分开。
  assert.deepEqual(allLaws([[0, 0]], target), {
    ok: false, start: 1, left: {path: [], end: 1}, right: {path: [0], end: 0},
  });
});

test('两机都由末字决定非空词的作用。保起点失败，不能推出全前文同用律失效', () => {
  const source = [[0, 1], [0, 1]], target = [[1, 0], [1, 0]];
  assert.deepEqual(bridge(source, target), {
    ok: false, source: 0, left: {path: [], end: 0}, right: {path: [0], end: 1},
  });
  // Exchanging states respects every action, but takes 0 to 1.
  for (const s of [0, 1]) {
    for (const a of [0, 1]) assert.equal(1 - source[s][a], target[1 - s][a]);
  }
  assert.deepEqual(allLaws(source, target), {ok: true, count: 3});
});

test('拒绝缺行、缺格、错列、非法编号。先有冲突也不能略过不可达行或坏行', () => {
  for (const check of [bridge, allLaws]) {
    for (const bad of [null, {}, [], [null], Array(1), [Array(1)], [[0], []],
      [[-1]], [[1]], [[0.5]], [['0']], [[NaN]], [[Infinity]]]) {
      assert.throws(() => check(bad, [[0]]));
      assert.throws(() => check([[0]], bad));
    }
    assert.throws(() => check([[0]], [[0, 0]]), RangeError);
    assert.throws(() => check([[], []], [[]]), /无法到达原状态 1/);
    assert.throws(() => check([[0], [1]], [[1], [0]]), /无法到达原状态 1/);
    assert.throws(() => check([[0]], [[1], [0], [3]]), /新动作表\[2\]\[0\]/);
  }
});

function* vectors(n, count) {
  for (let i = 0; i < count ** n; i++) {
    yield Array.from({length: n}, (_, k) => Math.floor(i / count ** k) % count);
  }
}

function* machines(max) {
  for (let n = 1; n <= max; n++) {
    for (const v of vectors(2 * n, n)) {
      yield Array.from({length: n}, (_, s) => [v[2 * s], v[2 * s + 1]]);
    }
  }
}

function replay(step, path, start = 0) {
  return path.reduce((s, a) => step[s][a], start);
}

test('两动作，原机至多三态，新机至多两态。逐一试遍所有函数，再重放每个反例', () => {
  for (const source of machines(3)) {
    // Any reachable state admits a simple path of length at most n - 1.
    const seen = new Set();
    for (let d = 0; d < source.length; d++) {
      for (const word of vectors(d, 2)) seen.add(replay(source, word));
    }
    if (seen.size !== source.length) {
      assert.throws(() => bridge(source, [[0, 0]]), /无法到达/);
      continue;
    }
    for (const target of machines(2)) {
      const maps = [...vectors(source.length, target.length)].filter(h =>
        h[0] === 0 && source.every((row, s) => row.every((t, a) => h[t] === target[h[s]][a])));
      const result = bridge(source, target);
      assert.equal(maps.length, result.ok ? 1 : 0);
      if (result.ok) {
        assert.deepEqual(result.map, maps[0]);
        const preimage = target.map((_, t) => maps[0].includes(t) ? maps[0].indexOf(t) : null);
        assert.deepEqual(result.preimage, preimage);
        assert.equal(result.onto, new Set(maps[0]).size === target.length);
      } else {
        for (const {path, end} of [result.left, result.right]) {
          assert.equal(replay(source, path), result.source);
          assert.equal(replay(target, path), end);
        }
        assert.notEqual(result.left.end, result.right.end);
      }
    }
  }
});

// Independently prepend actions to transformations of the disjoint union.
// Projection to the source effects is always onto. It preserves the count
// exactly when no two joint effects agree only on the source.
function jointEffects(source, target) {
  const n = source.length;
  const union = [...source, ...target.map(row => row.map(t => t + n))];
  const effects = [[...union.keys()]];
  const keys = new Set([effects[0].join(',')]);
  for (const ends of effects) {
    for (const a of [0, 1]) {
      const next = union.map(row => ends[row[a]]);
      const key = next.join(',');
      if (!keys.has(key)) {
        effects.push(next);
        keys.add(key);
      }
    }
  }
  const count = new Set(effects.map(ends => ends.slice(0, n).join(','))).size;
  return {ok: count === effects.length, count};
}

test('两动作，原机至多两态，新机至多三态。与两机合列的全部作用核对，逐条重放失效的律', () => {
  for (const source of machines(2)) {
    if (source.length === 2 && !source[0].includes(1)) continue;
    for (const target of machines(3)) {
      const expected = jointEffects(source, target);
      const result = allLaws(source, target);
      assert.equal(result.ok, expected.ok);
      if (result.ok) {
        assert.equal(result.count, expected.count);
      } else {
        const {start, left, right} = result;
        for (const s of source.keys()) {
          assert.equal(replay(source, left.path, s), replay(source, right.path, s));
        }
        assert.equal(replay(target, left.path, start), left.end);
        assert.equal(replay(target, right.path, start), right.end);
        assert.notEqual(left.end, right.end);
      }
    }
  }
});

test('恰好 1024 种原作用仍然可判。超出时明确停下', () => {
  // Four rotating blocks. A swap and reset in block 0 generate all four
  // local maps in each block independently, hence 4 * 4^4 effects.
  const step = Array.from({length: 8}, (_, s) => [(s + 2) % 8, s < 2 ? 1 - s : s, s === 1 ? 0 : s]);
  assert.deepEqual(allLaws(step, step), {ok: true, count: 1024});
  const more = step.map((row, s) => [...row, s === 1 ? 2 : s === 2 ? 1 : s]);
  assert.throws(() => allLaws(more, more), {name: 'RangeError', message: /超过 1024/});
});
