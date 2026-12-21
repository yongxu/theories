import assert from 'node:assert/strict';
import test from 'node:test';
import {nextProbe, observations, support, valuesAt} from '../web/reason_evidence.mjs';

function row(id, values, answer) {
  return {id, values, answer, get label() { assert.fail('不可读取行名'); }};
}

function table(ids, rows) {
  return {
    get question() { assert.fail('不可读取问句'); },
    columns: ids.map(id => ({id, get label() { assert.fail('不可读取列名'); }})),
    visible: [], rows,
  };
}

test('按原列顺序读数，不读名称，不把漏填当作否，不因重复记录多记一次', () => {
  const t = table(['z', 'a', 'q'], [
    row('last', {a: true, q: true, z: false}, false),
    row('open', {z: true, a: false, q: null}, true),
    row('first', {q: false, a: false, z: true}, true),
    row('repeat', {a: true, q: true, z: false}, false),
    row('unknown', {a: true, z: true, q: false}, null),
  ]);
  assert.deepEqual(observations(t), {
    n: 3, ids: ['z', 'a', 'q'], yes: 1 << 1, no: 1 << 6, ignored: ['open', 'unknown'], conflict: null,
  });
  assert.deepEqual(valuesAt(['z', 'a', 'q'], 6), {z: false, a: true, q: true});
});

test('同读异答保留双方与首对原行。冲突之后仍收集未填的行', () => {
  const t = table(['x'], [
    row('yes_a', {x: true}, true), row('yes_b', {x: false}, true),
    row('no_b', {x: false}, false), row('no_a', {x: true}, false),
    row('again', {x: true}, false), row('open', {x: null}, false),
  ]);
  assert.deepEqual(observations(t), {
    n: 1, ids: ['x'], yes: 3, no: 3, ignored: ['open'], conflict: ['yes_a', 'no_a'],
  });
  t.rows[0].answer = false;
  assert.deepEqual(observations(t).conflict, ['yes_b', 'no_b']);
  t.rows[1].answer = false;
  assert.equal(observations(t).conflict, null);
});

test('先平分候选，平局取小编号。翻转一次回答会改变下一问', () => {
  const ids = ['x', 'y'];
  const t = table(ids, [row('both', {x: true, y: true}, false)]);
  const candidates = [0, 2, 4, 7];
  function probe() {
    const {n, yes, no} = observations(t);
    const remaining = candidates.filter(bits => (bits & yes) === yes && !(bits & no));
    return nextProbe(n, remaining, yes | no);
  }
  const first = probe();
  assert.deepEqual(first, {index: 1, yesCount: 2, noCount: 2, yesBits: 2, noBits: 0});
  t.rows.push(row('answer', valuesAt(ids, first.index), true));
  assert.equal(probe().index, 0);
  t.rows[1].answer = false;
  assert.equal(probe().index, 2);
  t.rows.push(row('settled', valuesAt(ids, 2), true));
  assert.equal(probe(), null);
  assert.equal(nextProbe(2, [], 0), null);
});

test('四列最高位可区分两个候选，列或组合超界时不截断', () => {
  const ids = ['a', 'b', 'c', 'constructor'];
  const values = valuesAt(ids, 15);
  assert.deepEqual(values, {a: true, b: true, c: true, constructor: true});
  assert.equal(observations(table(ids, [row('all', values, true)])).yes, 32768);
  assert.deepEqual(nextProbe(4, [0, 32768], 32767),
    {index: 15, yesCount: 1, noCount: 1, yesBits: 32768, noBits: 0});
  assert.throws(() => observations(table([...ids, 'e'], [])), RangeError);
  assert.throws(() => observations(table([], [])), RangeError);
  assert.throws(() => valuesAt(ids, 16), RangeError);
  assert.throws(() => nextProbe(5, [], 0), RangeError);
  assert.throws(() => nextProbe(2, [2, 2], 0), TypeError);
  assert.throws(() => nextProbe(2, new Array(1), 0), TypeError);
});

test('穷举八个函数的所有子集，逐个核对人数差、平局次序及正反见证', () => {
  for (let mask = 0; mask < 256; mask++) {
    const bits = [14, 0, 5, 3, 8, 12, 1, 7].filter((_, i) => mask & (1 << i));
    const choices = [0, 1, 2, 3].map(index => {
      const yes = bits.filter(b => b & (1 << index)), no = bits.filter(b => !(b & (1 << index)));
      return {index, yes, no, gap: Math.abs(yes.length - no.length)};
    }).filter(c => c.yes.length && c.no.length).sort((a, b) => a.gap - b.gap || a.index - b.index);
    const probe = nextProbe(2, bits, 0);
    if (!choices.length) assert.equal(probe, null);
    else {
      const {index, yes, no} = choices[0];
      assert.equal(probe.index, index);
      assert.equal(probe.yesCount, yes.length);
      assert.equal(probe.noCount, no.length);
      assert.ok(yes.includes(probe.yesBits) && no.includes(probe.noBits));
    }
  }
});

test('无效读数不能悄悄变成否', () => {
  assert.throws(() => observations(table(['x'], [row('a', {x:'true'}, true)])));
});

test('一条解释据何这样答。三列全部答法的每个输入都给出最少的一组充分读数', () => {
  const indices = Array.from({length:8}, (_,i) => i);
  for (let bits = 0; bits < 256; bits++) for (const i of indices) {
    const enough = mask => indices.filter(k => (k & mask) === (i & mask))
      .every(k => Boolean(bits & (1 << k)) === Boolean(bits & (1 << i)));
    const size = mask => [1,2,4].filter(bit => bit & mask).length;
    const mask = support(3,bits,i);
    assert.ok(enough(mask));
    assert.equal(size(mask), Math.min(...indices.filter(enough).map(size)));
  }
  assert.equal(support(4, 0xb830, 5), 6);
  assert.equal(support(4, 0xb800, 5), 8);
});
