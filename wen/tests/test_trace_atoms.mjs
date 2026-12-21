import assert from 'node:assert/strict';
import test from 'node:test';
import {atoms, readAtom} from '../web/trace_atoms.mjs';

test('跨记录按首次遇见排事件，未曾同现的两项也各问两种先后', () => {
  assert.deepEqual(atoms([[]]), []);
  assert.deepEqual(atoms([['z', 'z'], [], ['a', 'b', 'a']]), [
    {kind: 'seen', a: 'z'}, {kind: 'seen', a: 'a'}, {kind: 'seen', a: 'b'},
    {kind: 'first', a: 'z', b: 'a'}, {kind: 'last', a: 'z', b: 'a'},
    {kind: 'first', a: 'z', b: 'b'}, {kind: 'last', a: 'z', b: 'b'},
    {kind: 'first', a: 'a', b: 'b'}, {kind: 'last', a: 'a', b: 'b'},
  ]);
});

test('原记录中两问始终同答，重现一次就能分开首次和末次', () => {
  const questions = atoms([['甲', '乙'], ['乙', '甲']]);
  const read = word => questions.map(atom => readAtom(atom, word));
  assert.deepEqual(read(['甲', '乙']), [true, true, true, true]);
  assert.deepEqual(read(['乙', '甲']), [true, true, false, false]);
  assert.deepEqual(read(['甲', '乙', '甲']), [true, true, true, false]);
  assert.deepEqual(read(['乙', '甲', '乙']), [true, true, false, true]);
});

test('事件没出现可以答否，少任一项的先后都未定', () => {
  const questions = atoms([['甲'], ['乙']]);
  const read = word => questions.map(atom => readAtom(atom, word));
  assert.deepEqual(read([]), [false, false, null, null]);
  assert.deepEqual(read(['甲']), [true, false, null, null]);
  assert.deepEqual(read(['乙']), [false, true, null, null]);
});

test('上限内保留全部 64 问，越界时不截短记录或事件表', () => {
  const names = ['z', '10', '2', '__proto__', 'constructor', '!', '甲', '乙'];
  const word = Array(4).fill(names).flat();
  const words = Array(128).fill(word);
  const questions = atoms(words);
  assert.equal(questions.length, 64);
  assert.equal(new Set(questions.map(q => JSON.stringify(q))).size, 64);
  for (const q of questions) assert.equal(readAtom(q, word), true);
  assert.throws(() => atoms([...words, []]), RangeError);
  assert.throws(() => atoms([names, ['丙']]), RangeError);
  for (const bad of [[...word, '甲'], [...names, '丙']]) {
    assert.throws(() => atoms([bad]), RangeError);
    assert.throws(() => readAtom(questions[0], bad), RangeError);
  }
});

test('拒绝空记录集、无效事件、残缺的问法和自比', () => {
  assert.throws(() => atoms([]), RangeError);
  assert.throws(() => atoms('甲'), TypeError);
  for (const bad of [null, '甲', [''], [1], [null], Array(1)]) {
    assert.throws(() => atoms([bad]), TypeError);
    assert.throws(() => readAtom({kind: 'seen', a: '甲'}, bad), TypeError);
  }
  for (const bad of [null, {}, {kind: 'seen', a: ''}, {kind: 'other', a: '甲', b: '乙'},
    {kind: 'first', a: '甲'}, {kind: 'last', a: '甲', b: '甲'}]) {
    assert.throws(() => readAtom(bad, []), TypeError);
  }
});
