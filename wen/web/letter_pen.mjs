import {isName} from './letter_text.mjs';

function same(a, b) {
  return a.name === b.name && a.args.length === b.args.length &&
    a.args.every((arg, i) => same(arg, b.args[i]));
}

function fresh(used) {
  for (const c of '甲乙丙丁戊己庚辛壬癸') if (!used.has(c)) return c;
  for (let code = 0x4e00; code <= 0x9fff; code++) {
    const c = String.fromCharCode(code);
    if (!used.has(c)) return c;
  }
  throw new Error('没有空闲的单字可给空位取名。');
}

// Check the two substitutions on syntax, before expanding any earlier words.
function restores(def, call, example) {
  function fill(term) {
    const i = def.args.indexOf(term.name);
    if (i >= 0) return call.args[i];
    return {name:term.name, args:term.args.map(fill)};
  }
  return def.name === call.name && def.args.length === call.args.length &&
    def.body.length === example.body.length &&
    def.body.every((term, i) => same(fill(term), example.body[i]));
}

// Both examples must already have been checked in the same vocabulary.
// Neither choice of sharing is determined by these two examples alone.
export function abstractPair(leftDef, rightDef, name, split = false, reserved = []) {
  if (!isName(name)) throw new Error('请用一至八个汉字给新字取名，避开“不动”。');
  if (typeof split !== 'boolean') throw new Error('请选择相同的空位要联动还是分开。');
  const used = new Set(reserved);
  function copy(term) {
    used.add(term.name);
    return {name:term.name, args:term.args.map(copy)};
  }
  function example(d) {
    if (!Array.isArray(d?.args) || d.args.length) throw new Error('请选两个没有空位的字作例子。');
    if (!Array.isArray(d.body) || !d.body.length) throw new Error('每个例子至少要有一步动作。');
    used.add(d.name);
    return d.body.map(copy);
  }
  const first = example(leftDef), second = example(rightDef);
  if (first.length !== second.length) throw new Error('两个例子的步数不同，请选步数相同的两个字。');
  if (used.has(name)) throw new Error('“' + name + '”已经用过，请给新字换个名字。');
  used.add(name);

  const args = [], left = {name, args:[]}, right = {name, args:[]};
  function match(a, b) {
    if (a.name === b.name) {
      if (a.args.length !== b.args.length) throw new Error('两例给“' + a.name + '”填的个数不同，请核对定义。');
      return {name:a.name, args:a.args.map((arg, i) => match(arg, b.args[i]))};
    }
    // A disagreement takes the whole subtree. The pair is ordered.
    const i = split ? -1 : left.args.findIndex((x, j) => same(x, a) && same(right.args[j], b));
    if (i >= 0) return {name:args[i], args:[]};
    if (args.length === 3) throw new Error('新字最多留三个空位。请先把一段动作另取个名字，再试一次。');
    const slot = fresh(used);
    used.add(slot);
    args.push(slot);
    left.args.push(a);
    right.args.push(b);
    return {name:slot, args:[]};
  }
  const body = first.map((term, i) => match(term, second[i]));
  if (!args.length) throw new Error('两例写法完全相同，没有可留的空位。请换一个例子。');
  const def = {name, args, body};
  if (!restores(def, left, leftDef) || !restores(def, right, rightDef)) {
    throw new Error('把两例填回新字后，动作与原稿不符。没有生成新字。');
  }
  return {def, left, right};
}
