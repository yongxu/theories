import assert from 'node:assert/strict';
import test from 'node:test';
import {decisionTree} from '../web/inquiry_tree.mjs';
import {fixedQuestions} from '../web/inquiry_fixed.mjs';

const ids = ['left', 'right', 'select'];
const cube = Array.from({length: 8}, (_, i) => ({
  id: 'r' + i, label: '情形' + i,
  values: Object.fromEntries(ids.map((id, j) => [id, Boolean(i & (1 << j))])),
}));
const vector = (rows, value) => rows.reduce((n, row, i) => n | (Number(value(row)) << i), 0);

// Generate functions, without an answer column or an optimization objective.
// A test combines any two previously expressible vectors on the whole domain.
function byDepth(rows, allowed) {
  const levels = [new Set([0, (1 << rows.length) - 1])];
  const masks = allowed.map(id => vector(rows, r => r.values[id]));
  for (let d = 0; d < allowed.length; d++) {
    const next = new Set(levels[d]);
    for (const mask of masks) for (const yes of levels[d]) for (const no of levels[d]) {
      next.add((mask & yes) | (~mask & no));
    }
    levels.push(next);
  }
  return levels;
}

// Independently try every lookup program on every subset plus the free
// inputs. Three inputs mean at most 256 programs, including unseen readings.
function fixedPrograms(rows, visible, allowed) {
  return Array.from({length: 1 << allowed.length}, (_, mask) => {
    const columns = allowed.filter((_, i) => mask & (1 << i));
    const inputs = [...visible, ...columns];
    const indices = rows.map(r => inputs.reduce((n, id) => 2 * n + Number(r.values[id]), 0));
    const outputs = new Set();
    for (let program = 0; program < 2 ** (2 ** inputs.length); program++) {
      outputs.add(vector(indices, i => (program >> i) & 1));
    }
    return {columns, outputs};
  });
}

function checkWitness(rows, known, witness, omitted) {
  assert.equal(witness.length, 2);
  const [yes, no] = witness.map(id => rows.find(r => r.id === id));
  assert.equal(yes.answer, true);
  assert.equal(no.answer, false);
  for (const id of known) assert.equal(yes.values[id], no.values[id], id);
  if (omitted) assert.notEqual(yes.values[omitted], no.values[omitted]);
}

function walk(node, rows, available) {
  assert.ok(rows.length);
  if (Object.hasOwn(node, 'answer')) {
    assert.deepEqual([...node.rows].sort(), rows.map(r => r.id).sort());
    for (const row of rows) assert.equal(node.answer, row.answer, row.id);
    return 0;
  }
  assert.ok(available.includes(node.column));
  const rest = available.filter(id => id !== node.column);
  const branch = value => rows.filter(r => r.values[node.column] === value);
  return 1 + Math.max(walk(node.yes, branch(true), rest), walk(node.no, branch(false), rest));
}

function checkTree(rows, allowed, levels = byDepth(rows, allowed)) {
  const target = vector(rows, r => r.answer);
  const minimum = levels.findIndex(set => set.has(target));
  const result = decisionTree(rows, allowed);
  assert.equal(result.kind, minimum < 0 ? 'blocked' : 'tree', 'vector ' + target);
  if (minimum < 0) return checkWitness(rows, allowed, result.witness);
  assert.equal(result.depth, minimum, 'vector ' + target);
  assert.equal(walk(result.root, rows, allowed), minimum);
  return minimum;
}

function checkFixed(rows, visible, allowed, programs = fixedPrograms(rows, visible, allowed)) {
  const target = vector(rows, r => r.answer);
  const possible = programs.filter(p => p.outputs.has(target));
  const table = {question: '答案是吗？', observer: '读者', scope: '这些行',
    columns: ids.map(id => ({id, label: id})), rows, visible};
  const result = fixedQuestions(table, allowed);
  assert.equal(result.kind, possible.length ? 'fixed' : 'blocked', 'vector ' + target);
  if (!possible.length) return checkWitness(rows, [...visible, ...allowed], result.witness);
  const {columns, essential} = result;
  assert.equal(columns.length, Math.min(...possible.map(p => p.columns.length)), 'vector ' + target);
  assert.ok(possible.some(p => p.columns.length === columns.length && p.columns.every(id => columns.includes(id))));
  assert.deepEqual(essential.map(e => e.column).sort(), [...columns].sort());
  for (const {column, witness} of essential) {
    checkWitness(rows, [...visible, ...columns.filter(id => id !== column)], witness, column);
  }
  return columns.length;
}

function allAnswers(domain, allowed) {
  const levels = byDepth(domain, allowed), programs = fixedPrograms(domain, [], allowed);
  let savings = 0;
  for (let target = 0; target < 1 << domain.length; target++) {
    const rows = domain.map((row, i) => ({...row, answer: Boolean(target & (1 << i))}));
    const depth = checkTree(rows, allowed, levels);
    const count = checkFixed(rows, [], allowed, programs);
    if (depth !== undefined && depth < count) savings++;
  }
  return {sizes: levels.map(set => set.size), savings};
}

test('三列八行的全部 256 种函数中，24 种按回答再问可少问一列', () => {
  assert.deepEqual(allAnswers(cube, ids), {sizes: [2, 8, 62, 256], savings: 24});
});

test('选择位已经可见时，每组只需再问一列，事先固定仍需两列', () => {
  const rows = cube.map(r => ({...r, answer: r.values.select ? r.values.left : r.values.right}));
  assert.equal(checkTree(rows, ids), 2);
  assert.equal(checkFixed(rows, [], ids), 3);
  const options = ['left', 'right'];
  for (const flag of [true, false]) {
    assert.equal(checkTree(rows.filter(r => r.values.select === flag), options), 1);
  }
  assert.equal(checkFixed(rows, ['select'], options), 2);
  checkFixed(rows, ['select'], ['left']);
  assert.equal(checkFixed(rows, ids, []), 0);
});

test('稀疏表的不可再删方案未必最短。重复行和不可问的列均不得偷作读数', () => {
  // On 000, 101, 110, both {left, right} and {select} are inclusion-minimal.
  const sparse = [cube[6], cube[0], cube[5]];
  const rows = sparse.map(r => ({...r, answer: r.values.select}));
  assert.equal(checkFixed(rows, [], ids), 1);
  checkTree(rows, []);
  checkFixed(rows, [], []);
  const repeated = [...sparse, cube[4], {...cube[0], id: 'again'}];
  allAnswers(repeated, ids);
  allAnswers(repeated, ['right', 'left']);
});
