import assert from 'node:assert/strict';
import test from 'node:test';
import {exchange} from '../web/trace_exchange.mjs';

function readings(...cases) {
  return {
    question: '图案保留了吗？', observer: '制作者', scope: '这些纸张',
    columns: [{id: 'dry', label: '已干'}, {id: 'thick', label: '厚纸'}],
    visible: ['dry'],
    rows: cases.map(([answer, thick = false], i) => ({
      id: 'r' + i, label: '纸张' + i, values: {dry: true, thick}, answer,
    })),
  };
}

const first = {kind: 'first', a: '染', b: '洗'};
const last = {kind: 'last', a: '染', b: '洗'};
const wax = {kind: 'seen', a: '蜡'};

test('first and last disagree only after a swap, with first witnesses in the same full group', () => {
  const table = readings([true, true], [false], [true], [true]);
  const words = [['染', '洗', '染', '洗'], ['染', '洗', '染', '洗'], ['洗', '染', '洗', '染'], ['洗', '染', '洗', '染']];
  const inputs = [table, words, [first, last]];
  const copy = structuredClone(inputs);
  // The thick sheet has no witness for a reversed order. On thin sheets
  // both atoms originally read true for a *negative* outcome.
  assert.deepEqual(exchange(...inputs), {
    row: 1, at: 0, word: ['洗', '染', '染', '洗'],
    votes: [{answer: true, witness: 2}, {answer: false, witness: 1}],
  });
  assert.deepEqual(inputs, copy);
});

test('prefer 2 against 2 over 1 against 3, then the earliest row before the earliest position', () => {
  const words = [['染', '洗', '晒', '蜡'], ['晒', '洗', '染']];
  const candidates = [first, {kind: 'first', a: '洗', b: '晒'}, {kind: 'last', a: '洗', b: '晒'}, wax];
  assert.deepEqual(exchange(readings([true], [false]), words, candidates), {
    row: 0, at: 1, word: ['染', '晒', '洗', '蜡'],
    votes: [
      {answer: true, witness: 0}, {answer: false, witness: 1},
      {answer: false, witness: 1}, {answer: true, witness: 0},
    ],
  });
});

test('a missing combination cannot borrow another group’s answer or default to no', () => {
  const words = [['染', '洗', '染', '洗'], ['洗', '染', '洗', '染']];
  assert.equal(exchange(readings([true], [false, true]), words, [first, last]), null);
});

test('unanimity and disagreements requiring more than one adjacent exchange are both inconclusive', () => {
  const table = readings([true], [false]);
  assert.equal(exchange(table, [['染', '洗'], ['洗', '染']], [first, last]), null);
  assert.equal(exchange(table, [['染', '蜡', '洗'], ['洗', '晒', '染']], [first, wax]), null);
  assert.equal(exchange(table, [[], ['蜡']], [wax]), null);
});

test('reject even one conflicting candidate before selecting a proposal', () => {
  const table = readings([true], [false]);
  assert.throws(() => exchange(table, [['染', '洗'], ['洗', '染']], [first, wax]), /同读异答/u);
});
