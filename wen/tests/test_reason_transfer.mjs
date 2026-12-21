import assert from 'node:assert/strict';
import test from 'node:test';
import {occurrences, renameTree} from '../web/reason_transfer.mjs';

function vector(n, answer) {
  let bits = 0;
  for (let i = 0; i < 2 ** n; i++) {
    const input = Array.from({length: n}, (_, j) => Boolean(i & (1 << j)));
    if (answer(...input)) bits += 2 ** i;
  }
  return bits;
}

test('图书馆的八种组合只在音量打开时重现。反向接不进，改掉一行也不再同答', () => {
  const book = vector(3, (east, eastOpen, westOpen) => east ? eastOpen : westOpen);
  assert.equal(book, 0b11011000);
  const sound = vector(4, (volume, wired, radio, wireless) => volume && (wireless ? radio : wired));
  const target = {n: 4, bits: sound, get names() { assert.fail('不应读取名称'); }};
  assert.deepEqual(occurrences(book, 3, target), [
    {mapping: [3, 2, 1], fixed: [true, null, null, null]},
  ]);
  assert.deepEqual(occurrences(sound, 4, {n: 3, bits: book}), []);
  assert.deepEqual(occurrences(book, 3, {n: 4, bits: sound ^ (1 << 15)}), []);
});

test('换位可以双向重现，不能借取反或合并变量来凑相同', () => {
  const source = vector(3, (s, a, b) => s ? a : b);
  const target = vector(3, (b, s, a) => s ? a : b);
  const fixed = [null, null, null];
  assert.deepEqual(occurrences(source, 3, {n: 3, bits: target}), [{mapping: [1, 2, 0], fixed}]);
  assert.deepEqual(occurrences(target, 3, {n: 3, bits: source}), [{mapping: [2, 0, 1], fixed}]);
  assert.deepEqual(occurrences(0b10, 1, {n: 1, bits: 0b01}), []);
  assert.deepEqual(occurrences(0b1000, 2, {n: 2, bits: 0b1010}), []);
  assert.deepEqual(occurrences(0b10, 1, {n: 2, bits: 0b0110}), [
    {mapping: [0], fixed: [null, false]}, {mapping: [1], fixed: [false, null]},
  ]);
});

test('常真仍列出每一种接法和余列的每一种固定取值，含四列真值向量上界', () => {
  for (const [n, count] of [[1, 32], [2, 48], [3, 48], [4, 24]]) {
    const found = occurrences(2 ** (2 ** n) - 1, n, {n: 4, bits: 65535});
    assert.equal(found.length, count);
    assert.equal(new Set(found.map(item => JSON.stringify(item))).size, count);
    for (const {mapping, fixed} of found) {
      assert.equal(mapping.length, n);
      assert.equal(new Set(mapping).size, n);
      assert.equal(fixed.length, 4);
      fixed.forEach((value, j) => {
        if (mapping.includes(j)) assert.equal(value, null);
        else assert.equal(typeof value, 'boolean');
      });
    }
  }
});

test('换位保留每次提及和正反，允许共用子树，不改原式', () => {
  const slot = (i, positive = true) => ({slot: i, positive});
  const and = (left, right) => ({op: 'and', left, right});
  const or = (left, right) => ({op: 'or', left, right});
  const common = slot(1);
  const root = or(and(slot(0), common), and(slot(0, false), common));
  const original = structuredClone(root);
  const renamed = renameTree(root, [3, 0]);
  assert.deepEqual(renamed, or(and(slot(3), slot(0)), and(slot(3, false), slot(0))));
  renamed.left.right.positive = false;
  assert.deepEqual(root, original);
  assert.deepEqual(renameTree({value: false}, [2]), {value: false});
});

test('拒绝越界或残缺向量、重复下标和含混或循环的表达式', () => {
  for (const [bits, n] of [[0, 0], [0, 5], [0, 1.5], [null, 1], [-1, 1], [1.5, 1], [4, 1], [65536, 4]]) {
    assert.throws(() => occurrences(bits, n, {n: 4, bits: 0}), TypeError);
    assert.throws(() => occurrences(0, 1, {n, bits}), TypeError);
  }
  assert.throws(() => occurrences(0, 1, null), TypeError);
  const leaf = {slot: 0, positive: true};
  for (const mapping of [null, [], [0, 0], [4], [-1], [0.5], ['0'], Array(1)]) {
    assert.throws(() => renameTree(leaf, mapping), TypeError);
  }
  const cycle = {op: 'and', left: leaf};
  cycle.right = cycle;
  for (const root of [
    null, {value: 1}, {...leaf, value: true}, {...leaf, slot: 1}, {...leaf, positive: 1},
    {op: 'xor', left: leaf, right: leaf}, {op: 'or', left: leaf}, cycle,
  ]) assert.throws(() => renameTree(root, [0]), TypeError);
});
