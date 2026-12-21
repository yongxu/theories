import assert from 'node:assert/strict';
import test from 'node:test';
import {libraryClaim} from '../web/inquiry_plan.mjs';
import {makeMethod} from '../web/method_record.mjs';
import {unfoldMethod} from '../web/method_words.mjs';

function example() {
  const record = libraryClaim();
  const source = record.bundle.current;
  source.visible = ['east'];
  const method = makeMethod('先找书，再查开门', record);
  const table = {
    question: '能在对应窗口办完手续吗？', observer: '办事人', scope: '只在本周内',
    columns: [{id: 'south', label: '窗口开放'}, {id: 'north', label: '窗口开放'}, {id: 'at', label: '在北楼'}],
    visible: ['at'],
  };
  const binding = {east: 'at', eastopen: 'north', westopen: 'south'};
  return {method, table, binding};
}

test('直接展开带名字的问法，保留原话、适用前提和每个分支', () => {
  const {method} = example();
  const source = method.source.bundle.current;
  const text = unfoldMethod(method);
  for (const part of [method.name, source.question, source.observer, source.scope, method.source.meaning,
    '不核验原话', '起初就要看见　「书留在东馆」', '有权问', '来得及', '未定', '不要当作“否”']) {
    assert.ok(text.includes(part), part);
  }
  assert.ok(text.includes('第 1 组　「书留在东馆」为“是” → 〔1〕\n〔1〕问「东馆开门」吗？'));
  assert.ok(text.endsWith('〔2〕问「西馆开门」吗？　是 → 预判为“是”　否 → 预判为“否”'));
  assert.doesNotMatch(text, /[：；:;]/u);
});

test('换境按对应编号展开，读不到原表或新表的行也能照写', () => {
  const {method, table, binding} = example();
  for (const sheet of [method.source.bundle.before, method.source.bundle.current, table]) {
    Object.defineProperty(sheet, 'rows', {get() { assert.fail('不应查看行名或实际结果'); }});
  }
  const text = unfoldMethod(method, table, binding, '能办完手续');
  for (const part of [table.question, table.observer, table.scope, '能办完手续', '逐项核对', '仍可能判错',
    '「东馆开门」 → 「窗口开放 [north]」', '起初就要看见　「在北楼」', '预判为“是”']) {
    assert.ok(text.includes(part), part);
  }
  assert.ok(text.includes('第 1 组　「在北楼」为“是” → 〔1〕\n〔1〕问「窗口开放 [north]」吗？'));
  assert.ok(text.includes('第 2 组　「在北楼」为“否” → 〔2〕\n〔2〕问「窗口开放 [south]」吗？'));
  assert.doesNotMatch(text, /表内结果|\n$/u);
  const swapped = unfoldMethod(method, table, {...binding, eastopen: 'south', westopen: 'north'});
  assert.ok(swapped.includes('〔1〕问「窗口开放 [south]」吗？'));
  assert.match(swapped, /还未说明/u);
});

test('起步条件缺失会注明停下，映射不全、重用和缺列都报告问题', () => {
  const {method, table, binding} = example();
  table.visible = [];
  assert.match(unfoldMethod(method, table, binding), /「在北楼」列为已见.*停在“未定”/u);
  for (const bad of [null, {}, {...binding, eastopen: 'south'}, {...binding, eastopen: 'gone'}]) {
    assert.throws(() => unfoldMethod(method, table, bad), TypeError);
  }
});

test('从未用到的列无需对应，直接预判时也保留表外边界', () => {
  const record = libraryClaim();
  record.bundle.current.rows.length = 1;
  const method = makeMethod('只有一件事', record);
  const text = unfoldMethod(method, {columns: [], visible: [], question: '能收到吗？', scope: '今天', observer: '收件人'}, {});
  assert.ok(text.endsWith('从这里开始 → 预判为“是”'));
  assert.match(text, /组合没有列出.*未定/u);
  method.program.groups[0].root.answer = null;
  assert.throws(() => unfoldMethod(method), /未定/u);
});
