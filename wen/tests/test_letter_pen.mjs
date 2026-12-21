import test from 'node:test';
import assert from 'node:assert/strict';
import {abstractPair} from '../web/letter_pen.mjs';
import {parseBook, printBook, printDef} from '../web/letter_text.mjs';

const term = (name, ...args) => ({name, args});
const example = (name, ...body) => ({name, args:[], body});
const east = term('追加东'), west = term('追加西'), clear = term('清空');
const a = term('甲'), b = term('乙'), c = term('丙');
const twiceEast = example('两东', east, east), twiceWest = example('两西', west, west);

function apply(def, call) {
  assert.equal(call.name, def.name);
  assert.equal(call.args.length, def.args.length);
  const values = new Map(def.args.map((name, i) => [name, call.args[i]]));
  const fill = t => values.get(t.name) ?? term(t.name, ...t.args.map(fill));
  return def.body.map(fill);
}

test('两种抽法都能还原两东、两西，只有分开后能填成先东后西', () => {
  const linked = abstractPair(twiceEast, twiceWest, '叠');
  const split = abstractPair(twiceEast, twiceWest, '连', true);
  assert.deepEqual(linked, {
    def:{name:'叠', args:['甲'], body:[a, a]},
    left:term('叠', east), right:term('叠', west),
  });
  assert.deepEqual(split, {
    def:{name:'连', args:['甲', '乙'], body:[a, b]},
    left:term('连', east, east), right:term('连', west, west),
  });
  for (const {def, left, right} of [linked, split]) {
    assert.deepEqual(apply(def, left), twiceEast.body);
    assert.deepEqual(apply(def, right), twiceWest.body);
  }
  assert.deepEqual(apply(linked.def, term('叠', clear)), [clear, clear]);
  assert.deepEqual(apply(split.def, term('连', east, west)), [east, west]);
});

test('同名往里找，异名整项留空。不同深度的同一对也联动', () => {
  const x = term('连', east, west), y = term('叠', clear);
  const first = example('前', term('连', x, clear), term('连', east, west));
  const second = example('后', term('连', y, clear), {args:[term('清空')], name:'叠'});
  const {def, left, right} = abstractPair(first, second, '绕');
  assert.deepEqual(def, {name:'绕', args:['甲'], body:[term('连', a, clear), a]});
  assert.deepEqual(left, term('绕', x));
  assert.deepEqual(right, term('绕', y));
  assert.deepEqual(apply(def, left), first.body);
  assert.deepEqual(apply(def, right), second.body);
  const split = abstractPair(first, second, '绕', true);
  assert.deepEqual(split.def.body, [term('连', a, clear), b]);
  split.left.args[0].args[0].name = '已改';
  assert.equal(first.body[0].args[0].args[0].name, '追加东');
});

test('把抽出的字写回正文，从使用它的新例子中再抽一次', () => {
  const pair = abstractPair(twiceEast, twiceWest, '叠');
  const book = parseBook(printDef(pair.def) + '\n三东＝叠（追加东），追加东。\n三西＝叠（追加西），追加西。');
  const [twice, first, second] = book.defs;
  const {def, left, right} = abstractPair(first, second, '复');
  assert.equal(printDef(def), '复（甲）＝叠（甲），甲。');
  assert.deepEqual(apply(def, left), first.body);
  assert.deepEqual(apply(def, right), second.body);
  const next = {defs:[twice, first, second, def], claims:[
    {left, right:term('三东')}, {left:right, right:term('三西')},
  ]};
  assert.deepEqual(parseBook(printBook(next)), next);
});

test('次序相反、只同一边都须分开。三个空位用完仍可复用', () => {
  const one = example('一', east, west, east, east);
  const two = example('二', west, east, clear, west);
  const {def, left, right} = abstractPair(one, two, '合');
  assert.deepEqual(def, {name:'合', args:['甲', '乙', '丙'], body:[a, b, c, a]});
  assert.deepEqual(apply(def, left), one.body);
  assert.deepEqual(apply(def, right), two.body);
  assert.throws(() => abstractPair(one, two, '合', true), /三个空位/);
  assert.throws(() => abstractPair(one, example('三', west, east, clear, term('只填西')), '合'), /三个空位/);
});

test('避开两例名称、嵌套用字、新字和旧字表，空位各用一个汉字', () => {
  const one = example('甲', term('丙', term('丁', clear)), east);
  const two = example('乙', term('戊', term('己', clear)), west);
  const reserved = ['辛', '壬', '癸', '一'];
  const {def, left, right} = abstractPair(one, two, '庚', false, reserved);
  assert.equal(new Set(def.args).size, 2);
  for (const name of def.args) {
    assert.match(name, /^[\u4e00-\u9fff]$/u);
    assert.ok(!'甲乙丙丁戊己庚辛壬癸一'.includes(name));
  }
  assert.deepEqual(apply(def, left), one.body);
  assert.deepEqual(apply(def, right), two.body);
  for (const name of ['甲', '己', '辛']) {
    assert.throws(() => abstractPair(one, two, name, false, reserved), /已经用过/);
  }
});

test('无差别、步数对不上、已有空位或新字名不可用时说明缘由', () => {
  const make = other => abstractPair(twiceEast, other, '叠');
  assert.throws(() => make(example('也两东', east, east)), /完全相同/);
  assert.throws(() => make(example('空')), /至少.*一步/);
  assert.throws(() => make(example('一西', west)), /步数/);
  assert.throws(() => make({name:'连', args:['甲'], body:[a, a]}), /没有空位/);
  for (const name of ['', '不动', 'abc', '一二三四五六七八九']) {
    assert.throws(() => abstractPair(twiceEast, twiceWest, name), /汉字/);
  }
  assert.throws(() => abstractPair(example('一', term('连', east)), example('二', term('连', east, west)), '叠'), /个数/);
});
