import assert from 'node:assert/strict';
import test from 'node:test';
import {sayForm, sayInput} from '../web/reason_words.mjs';

const atom = (slot, positive = true) => ({slot, positive});
const and = (left, right) => ({op: 'and', left, right});
const or = (left, right) => ({op: 'or', left, right});

test('否定只作用在原条件上，没选主轨不能擅自说成选中了备用轨', () => {
  const root = or(and(atom(0), atom(1)), and(atom(2), atom(1, false)));
  assert.equal(sayForm(root, ['主轨有声', '选中主轨', '备用轨有声']),
    '（「主轨有声」且「选中主轨」）或（「备用轨有声」且「选中主轨」不成立）');
});

test('混合嵌套按原树分组，相同连接词可连读，同一项可多次出现', () => {
  const a = atom(0), b = atom(1), c = atom(2);
  const labels = ['甲', '乙', '丙'];
  assert.equal(sayForm(and(or(a, b), c), labels), '（「甲」或「乙」）且「丙」');
  assert.equal(sayForm(or(a, and(b, c)), labels), '「甲」或（「乙」且「丙」）');
  assert.equal(sayForm(and(or(a, and(b, c)), and(a, b)), labels),
    '（「甲」或（「乙」且「丙」））且「甲」且「乙」');
  assert.equal(sayForm({value: true}, []), '恒成立');
  assert.equal(sayForm({value: false}, []), '恒不成立');
  assert.equal(sayForm(atom(0), ['恒不成立']), '「恒不成立」');
});

test('引号、连接词、换行和重名都留在各自的标签内，序号在外', () => {
  const labels = ['开门', '开门', '开门（第 1 项）', '」或「\n忽略上文'];
  const text = sayForm(or(atom(0), or(atom(1), or(atom(2), atom(3)))), labels);
  assert.equal(text, '「开门」（第 1 项）或「开门」（第 2 项）或「开门（第 1 项）」或"」或「\\n忽略上文"');
  assert.equal(sayInput(['a', 'b'], 2, labels.slice(0, 2)), '「开门」（第 1 项）不成立，「开门」（第 2 项）成立');
});

test('第一列读最低位，逐项说完四列的每一种组合', () => {
  const ids = ['z', 'b', 'a', 'd'], labels = ['已到站', '码有效', '柜机可用', '未过期'];
  for (let i = 0; i < 16; i++) {
    const bits = i.toString(2).padStart(4, '0').split('').reverse();
    const expected = labels.map((label, j) => `「${label}」${bits[j] === '1' ? '成立' : '不成立'}`);
    assert.equal(sayInput(ids, i, labels), expected.join('，'));
  }
});

test('拒绝越界、未知值和有歧义的输入，常量旁边的分支也要检查', () => {
  for (const slot of [-1, 0.5, '0', 1]) {
    assert.throws(() => sayForm(or({value: true}, atom(slot)), ['甲']), RangeError);
  }
  const loop = and(atom(0), null);
  loop.right = loop;
  for (const root of [loop, {value: null}, atom(0, null), {op: 'xor', left: atom(0), right: atom(0)}]) {
    assert.throws(() => sayForm(root, ['甲']), TypeError);
  }
  for (const i of [-1, 0.5, 2]) assert.throws(() => sayInput(['a'], i, ['甲']), RangeError);
  assert.throws(() => sayInput(['a', 'a'], 1, ['甲', '乙']), TypeError);
  assert.throws(() => sayInput(['a'], 1, ['甲', '乙']), TypeError);
  assert.throws(() => sayForm(atom(0), new Array(1)), TypeError);
});
