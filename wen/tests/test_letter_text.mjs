import test from 'node:test';
import assert from 'node:assert/strict';
import {isName,parseBook,printBook,printTerm,printDef,printClaim} from '../web/letter_text.mjs';

const term = (name,...args) => ({name,args});
const bad = (text,message = SyntaxError) => assert.throws(() => parseBook(text),message);

test('从叠写出两东、四东。换保留顺序，歇保留空步骤，问句保留两端的调用',() => {
  const text = `叠（甲）＝甲，甲。
两东＝叠（追加东）。
四东＝叠（两东）。
换（甲，乙）＝乙，甲。
歇＝不动。
两东 ≡ 追加东？
四东 和 叠（叠（追加东）） 同用吗？`;
  const book = parseBook(text);
  const east = term('追加东');
  assert.deepEqual(book,{
    defs:[
      {name:'叠',args:['甲'],body:[term('甲'),term('甲')]},
      {name:'两东',args:[],body:[term('叠',east)]},
      {name:'四东',args:[],body:[term('叠',term('两东'))]},
      {name:'换',args:['甲','乙'],body:[term('乙'),term('甲')]},
      {name:'歇',args:[],body:[]},
    ],
    claims:[
      {left:term('两东'),right:east},
      {left:term('四东'),right:term('叠',term('叠',east))},
    ],
  });
  assert.equal(printDef(book.defs[4]),'歇＝不动。');
  assert.equal(printTerm(book.claims[1].right),'叠（叠（追加东））');
  assert.equal(printClaim(book.claims[0]),'两东 和 追加东 同用吗？');
  assert.equal(printBook(book),text.replace('≡ 追加东','和 追加东 同用吗'));
  assert.deepEqual(parseBook(printBook(book)),book);
});

test('“和”和“同用吗”也能作名字。只有分开写的连接词才分隔问句',() => {
  const book = parseBook('\n 和（甲） = 甲\r\n同用吗＝ 和 （ 和平 ） 。\r和（和平）≡同用吗？\n');
  const printed = '和（甲）＝甲。\n同用吗＝和（和平）。\n和（和平） 和 同用吗 同用吗？';
  assert.equal(printBook(book),printed);
  assert.deepEqual(parseBook(printed),book);
  assert.deepEqual(parseBook('\t　\r\n'),{defs:[],claims:[]});
  bad('两东与追加东同用吗？',/甲 和 乙 同用吗.*空格/);
  for (const s of ['甲和乙同用吗？','叠（甲）和 乙 同用吗？',
    '甲 和乙 同用吗？','甲 和 叠（乙）同用吗？','甲 ≡ 乙 同用吗？','甲≡乙','甲 和 乙？']) bad(s);
});

test('不动只写在等号右边，不能隐去空项或把不动夹在步骤里',() => {
  for (const s of ['不动＝甲','甲（不动）＝乙','甲＝不动，乙','甲＝乙，不动',
    '甲＝不动（乙）','甲＝复（不动）','不动≡甲？','甲 和 不动 同用吗？']) bad(s,/不动/);
  assert.equal(printBook(parseBook('不动点＝不动')),'不动点＝不动。');
  bad('甲＝。',/右边/);
  bad('甲＝乙（）',/没有参数/);
  bad('甲（乙（丙））＝丁',/左边/);
  bad('甲＝乙，，丙',/缺了一个名字或调用/);
  bad('甲＝乙（丙，）',/少了一个参数/);
  for (const s of ['甲＝，乙','甲＝乙，','甲＝乙（丙','甲＝乙,丙','甲＝乙(丙)',
    '甲＝乙 丙','甲＝乙。丙＝丁。','甲＝乙）','甲＝乙。#','甲≡乙？。','甲≡乙？丙≡丁？']) bad(s);
  bad('甲≡乙？\n\n甲＝乙。',/定义移到问句之前/);
});

test('名字只用基本区汉字。报错指回原稿，跨空行、双字符换行和表情仍能选中',() => {
  for (const name of ['一','\u9FFF','甲乙丙丁戊己庚辛']) assert.ok(isName(name));
  for (const name of ['',null,['甲'],'甲乙丙丁戊己庚辛壬','不动','甲2','２','a','㐀','𠀀','甲 乙','甲\u200B乙']) {
    assert.ok(!isName(name));
    if (typeof name === 'string') bad(name+'＝乙。');
  }
  const text = '叠（甲）＝甲，甲。\r\n\r\n　歇＝🙂。';
  assert.throws(() => parseBook(text),error => {
    assert.ok(error instanceof SyntaxError);
    assert.match(error.message,/第 3 行第 4 列.*汉字/);
    assert.equal(text.slice(error.start,error.end),'🙂');
    return true;
  });
  assert.throws(() => printTerm(term('甲，乙')),/汉字/);
  assert.throws(() => printDef({name:'歇',args:[],body:{}}),/列出/);
});

test('每一项上限可取，超限时整份退回。名字能否引用留给语义检查',() => {
  const body = Array(16).fill('叠（甲，乙，丙）').join('，');
  const def = '换（甲，乙，丙）＝'+body+'。\n';
  const nest = n => '叠（'.repeat(n)+'甲'+'）'.repeat(n);
  const claim = nest(8)+'≡甲？\n';
  const text = def.repeat(24) + claim.repeat(8);
  const book = parseBook(text);
  assert.equal(book.defs.length,24);
  assert.equal(book.claims.length,8);
  assert.deepEqual(parseBook(printBook(book)),book);
  bad(def+text,/24/);
  bad(text+claim,/8 个问句/);
  bad('甲＝'+body+'，甲。',/16/);
  bad('叠（甲，乙，丙，丁）＝丁',/3 个参数/);
  bad('甲＝'+nest(9),/8 层/);
  bad('甲≡'+nest(9)+'？',/8 层/);
});

test('紧写能放下的一行，补回句号后也要能复读',() => {
  const step = '并排（'+Array(3).fill('甲'.repeat(8)).join('，')+'）';
  const body = Array(16).fill(step).join('，');
  const text = '甲乙丙＝'+body+'。';
  assert.equal(text.length,500);
  assert.equal(printBook(parseBook(text)),text);
  bad(text+' ',/500/);
  bad('甲乙丙丁＝'+body,/完整写法/);
});
