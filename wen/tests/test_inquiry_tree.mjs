import assert from 'node:assert/strict';
import test from 'node:test';
import {decisionTree} from '../web/inquiry_tree.mjs';

function row(ids, bits, answer) {
  const values = Object.fromEntries(ids.map((id, i) => [id, Boolean(bits & (1 << i))]));
  return {id: 'r' + bits, values, answer};
}

test('不问也能判对时保留所有行。同读数异答时交回是、否各一行', () => {
  const rows = [row(['x'], 0, false), row(['x'], 1, false)];
  assert.deepEqual(decisionTree(rows, []), {
    kind: 'tree', depth: 0, root: {answer: false, rows: ['r0', 'r1']},
  });
  const copy = {...rows[1], id: 'copy'};
  assert.deepEqual(decisionTree([...rows, copy], ['x']).root.rows, ['r0', 'r1', 'copy']);
  copy.answer = true;
  assert.deepEqual(decisionTree([...rows, copy], ['x']), {kind: 'blocked', witness: ['copy', 'r1']});
  assert.deepEqual(decisionTree([...rows, copy], []), {kind: 'blocked', witness: ['copy', 'r0']});
});

test('先问在哪个馆，再问对应的馆是否开门，最坏只用两问', () => {
  const ids = ['eastOpen', 'westOpen', 'atEast'];
  const rows = Array.from({length: 8}, (_, n) => row(ids, n, Boolean(n & (n & 4 ? 1 : 2))));
  const original = structuredClone(rows);
  assert.deepEqual(decisionTree(rows, ids), {
    kind: 'tree', depth: 2,
    root: {
      column: 'atEast',
      yes: {column: 'eastOpen', yes: {answer: true, rows: ['r5', 'r7']}, no: {answer: false, rows: ['r4', 'r6']}},
      no: {column: 'westOpen', yes: {answer: true, rows: ['r2', 'r3']}, no: {answer: false, rows: ['r0', 'r1']}},
    },
  });
  assert.deepEqual(rows, original);
});

test('三列的 256 种真假函数，逐节点独立检查最少预算和平局顺序', () => {
  const ids = ['z', 'a', 'b'];
  // Ask whether a fixed budget suffices, without caching or bit partitions.
  function fits(group, budget) {
    if (group.every(r => r.answer === group[0].answer)) return true;
    return budget > 0 && ids.some(column => works(group, column, budget));
  }
  function works(group, column, budget) {
    return [true, false].every(value => {
      const child = group.filter(row => row.values[column] === value);
      return child.length && fits(child, budget - 1);
    });
  }
  function verify(group, node) {
    const budget = [0, 1, 2, 3].find(n => fits(group, n));
    if (budget === 0) {
      assert.deepEqual(node, {answer: group[0].answer, rows: group.map(r => r.id)});
    } else {
      assert.equal(node.column, ids.find(id => works(group, id, budget)));
      const yes = verify(group.filter(r => r.values[node.column]), node.yes);
      const no = verify(group.filter(r => !r.values[node.column]), node.no);
      assert.equal(1 + Math.max(yes, no), budget);
    }
    return budget;
  }
  for (let mask = 0; mask < 256; mask++) {
    const rows = Array.from({length: 8}, (_, n) => row(ids, n, Boolean(mask & (1 << n))));
    const result = decisionTree(rows, ids);
    assert.equal(result.depth, verify(rows, result.root));
  }
});

test('128 行、12 列，全部答是的路径少问一列就会判错', t => {
  const ids = Array.from({length: 12}, (_, i) => 'c' + i);
  const full = (1 << ids.length) - 1;
  const patterns = new Set([full, ...ids.map((_, i) => full ^ (1 << i))]);
  for (let i = 0; patterns.size < 128; i++) patterns.add((i * 1759) & full);
  const rows = Array.from(patterns, bits => row(ids, bits, bits.toString(2).split('1').length % 2 === 1));
  const start = performance.now();
  const result = decisionTree(rows, ids);
  t.diagnostic(`128 × 12 用时 ${Math.round(performance.now() - start)} 毫秒`);
  assert.equal(result.depth, 12);
  for (const r of rows) {
    let node = result.root;
    while (node.column) node = r.values[node.column] ? node.yes : node.no;
    assert.equal(node.answer, r.answer);
    assert.ok(node.rows.includes(r.id));
  }
});

test('拒绝把未知当作否，未选列上的空白不影响判定', () => {
  const rows = [{id: 'r', values: {x: null}, answer: false}];
  assert.equal(decisionTree(rows, []).depth, 0);
  assert.throws(() => decisionTree(rows, ['x']), TypeError);
  assert.throws(() => decisionTree([{...rows[0], answer: null}], []), TypeError);
  assert.throws(() => decisionTree([], []), TypeError);
});
