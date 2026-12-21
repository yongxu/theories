import assert from 'node:assert/strict';
import test from 'node:test';
import {shorter} from '../web/letter_short.mjs';
import {compareWords} from '../web/word_actions.mjs';
import {classify} from '../web/word_classes.mjs';
import {buildForm} from '../web/word_form.mjs';

const compare = (lab,p,q) => compareWords(lab.machine,lab.learned,p,q);

test('四次追加东，双读时能缩成只填东，能撤末项后须保留四笔', () => {
  const both = buildForm(4,1), undo = buildForm(4,2);
  const four = Object.freeze([0,0,0,0]);
  assert.deepEqual(shorter(both,four),[2]);
  assert.equal(compare(both,four,[2]),null);
  assert.deepEqual(compare(undo,four,[2]).suffix,[5]);
  assert.equal(shorter(undo,four),null);
  assert.deepEqual(shorter(undo,[...four,0]),four);
});

test('空表上追加再撤似乎没动，装满后会丢掉首项。再做一遍才可省', () => {
  const lab = buildForm(4,2);
  assert.equal(compare(lab,[0,5],[]).prefix.length,4);
  assert.equal(shorter(lab,[0,5]),null);
  assert.deepEqual(shorter(lab,[0,5,0,5]),[0,5]);
  assert.deepEqual(shorter(lab,[5,5,5,5]),[4]);
});

test('同长不改，较短写法并列时按编号取首个。改动建议不会污染后一次查询', () => {
  const lab = buildForm(2,0);
  assert.equal(shorter(lab,[]),null);
  assert.equal(shorter(lab,[2]),null);
  const suggestion = shorter(lab,[4,2]);
  assert.deepEqual(suggestion,[0]);
  suggestion.push(1);
  assert.deepEqual(shorter(lab,[4,2]),[0]);
});

test('九种表单逐一穷举到三笔，用 compareWords 独立找首个更短的同用写法', () => {
  for (const limit of [2,3,4]) for (const stage of [0,1,2]) {
    const lab = buildForm(limit,stage);
    const candidates = [];
    let words = [[]];
    for (let n = 0; n <= 3; n++) {
      for (const path of words) {
        const first = candidates.find(p => compare(lab,path,p) === null);
        assert.deepEqual(shorter(lab,path),first ?? null,`${limit}/${stage} [${path}]`);
      }
      if (n < 3) {
        candidates.push(...words);
        words = words.flatMap(p => lab.actions.map((_,a) => [...p,a]));
      }
    }
  }
});

test('只在不可达的状态改变读数，整串可省成不动', () => {
  const machine = {step:[[0],[0]],read:[[0],[1]]};
  const lab = {machine,learned:classify(machine)};
  assert.deepEqual(shorter(lab,[0]),[]);
  assert.equal(compare(lab,[0],[]),null);
});

test('拒绝缺笔、越界和文字编号，不把超出表单范围的搜索中止当作没有短写法', () => {
  const lab = buildForm(2,1);
  assert.throws(() => shorter(lab,null),TypeError);
  for (const path of [[-1],[5],[0.5],['0'],Array(1)]) {
    assert.throws(() => shorter(lab,path),RangeError);
  }
  // A cycle and an adjacent swap generate all 7! permutations.
  const machine = {
    step:Array.from({length:7},(_,i) => [(i+1)%7,i < 2 ? 1-i : i]),
    read:Array.from({length:7},(_,i) => [i]),
  };
  assert.throws(() => shorter({machine,learned:classify(machine)},[0,1]),/未能穷尽/u);
});
