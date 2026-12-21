import assert from 'node:assert/strict';
import test from 'node:test';
import {citationState, readingCopy} from '../web/citation_copy.mjs';

const old = {path: 'formal/A.lean', name: 'A.step', line: 11, header: 'theorem step (n : Nat) :\n    n ≤ n'};
const next = {...old, path: 'formal/B.lean', name: 'B.step'};
const same = {line: 4, column: 31, label: 'step', before: old, after: next, landed: 'theorem step (n : Nat) :'};
const moved = {...same, column: 7, after: {...next, line: 27}, landed: ''};
const changed = {...moved, line: 6, label: '修订', after: {...moved.after, header: 'theorem step (n : Nat) :\n    n ≤ n + 1'}};
const snapshot = {doc: 'docs/note.md', before: 'ab12', after: 'cd34', items: [same, moved, changed]};

test('声明头逐字比较优先于行号，文件和全名的变化另列', () => {
  assert.equal(citationState(same), 'same');
  assert.equal(citationState(moved), 'moved');
  assert.equal(citationState(changed), 'changed');
  assert.equal(citationState({...same, after: {...next, header: next.header + ' '}}), 'changed');
  const text = readingCopy(snapshot, [0]);
  assert.match(text, /文件路径已变。声明全名已变/);
  assert.match(text, /不能据此认定同义/);
  assert.match(text, /不代表同意或授权/);
});

test('同一行的两处同名引文按列区分，只摘所选，不改输入', () => {
  const original = structuredClone(snapshot);
  const indices = Object.freeze([0, 1]);
  const text = readingCopy(snapshot, indices);
  assert.deepEqual(snapshot, original);
  assert.deepEqual(text.match(/^## .+$/gm), ['## 原文第 4 行第 7 列 · `step`', '## 原文第 4 行第 31 列 · `step`']);
  assert.doesNotMatch(text, /修订|n ≤ n \+ 1/);
  assert.equal(text.match(/theorem step/g).length, 2);
  assert.equal(readingCopy(snapshot, [2, 1]), readingCopy(snapshot, [1, 2]));
});

test('原文取自后版。声明头有变时保留两版原文和各自的复查命令', () => {
  const text = readingCopy(snapshot, [2]);
  assert.match(text, /git show cd34:docs\/note\.md/);
  assert.match(text, /旧版第 11 行 .*A\.step.*git show ab12:formal\/A\.lean/);
  assert.match(text, /新版第 27 行 .*B\.step.*git show cd34:formal\/B\.lean/);
  assert.match(text, /不能直接当作同一句/);
  const blocks = [...text.matchAll(/```lean\n([\s\S]*?)\n```/g)];
  assert.deepEqual(blocks.map(m => m[1]), [old.header, changed.after.header]);
});

test('空选、重复、越界或非整数均拒绝整次摘录', () => {
  for (const indices of [null, [], [1, 1], [0, -1], [0, 3], [0.5], ['1'], [NaN], [false], new Array(1)]) {
    assert.throws(() => readingCopy(snapshot, indices), /引文/);
  }
});
