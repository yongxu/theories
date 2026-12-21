import assert from 'node:assert/strict';
import test from 'node:test';
import {inquiryNote} from '../web/inquiry_note.mjs';
import {libraryClaim, planInquiry} from '../web/inquiry_plan.mjs';

test('纸上只按答复跳转。按是先查东馆，按否先查西馆，行名不提供线索', () => {
  const record = libraryClaim();
  const table = record.bundle.current;
  const plan = planInquiry(table);
  const original = structuredClone({record, plan});
  const note = inquiryNote(record, plan);
  assert.deepEqual({record, plan}, original);
  for (const text of [table.question, table.scope, table.observer, record.meaning,
    '不核验原话', '新情形', '有权问', '来得及', '未知', '未定', '不要当作“否”']) {
    assert.ok(note.includes(text), text);
  }
  assert.doesNotMatch(note, /[：；:;]/u);
  assert.match(note, /事先固定一份清单　3 问　「书留在东馆」、「东馆开门」、「西馆开门」/u);
  assert.match(note, /每组固定一份清单　3 问/u);
  assert.match(note, /按每次答复选下一问　2 问/u);
  assert.ok(note.endsWith([
    '从这里开始 → 〔1〕',
    '〔1〕问「书留在东馆」吗？　是 → 〔2〕　否 → 〔3〕',
    '〔2〕问「东馆开门」吗？　是 → 表内结果为“是”　否 → 表内结果为“否”',
    '〔3〕问「西馆开门」吗？　是 → 表内结果为“是”　否 → 表内结果为“否”',
  ].join('\n')));
  for (const row of table.rows) {
    assert.ok(!note.includes(row.label));
    row.label = '不可用的提示';
  }
  assert.equal(inquiryNote(record, planInquiry(table)), note);
  for (const row of table.rows) row.answer = !row.answer;
  const opposite = inquiryNote(record, planInquiry(table));
  assert.ok(opposite.includes('〔2〕问「东馆开门」吗？　是 → 表内结果为“否”　否 → 表内结果为“是”'));
});

test('按已见消息找组，两个组即使列名相同也指向各自的题', () => {
  const record = libraryClaim();
  const table = record.bundle.current;
  table.visible = ['east'];
  table.columns[1].label = table.columns[2].label = '开门';
  const note = inquiryNote(record, planInquiry(table));
  assert.match(note, /事先固定一份清单　2 问/u);
  assert.match(note, /每组固定一份清单　1 问/u);
  assert.ok(note.includes('第 1 组　「书留在东馆」为“是” → 〔1〕\n〔1〕问「开门 [eastopen]」吗？'));
  assert.ok(note.includes('第 2 组　「书留在东馆」为“否” → 〔2〕\n〔2〕问「开门 [westopen]」吗？'));
});

test('零问的分组也能走。区分未列为可问的列与两类记录不全的列', () => {
  const record = libraryClaim();
  const table = record.bundle.current;
  table.rows = table.rows.slice(0, 4);
  table.visible = ['east', 'eastopen'];
  table.rows[0].values.east = null;
  table.columns.push({id: 'extra', label: '额外线索'});
  for (const row of table.rows) row.values.extra = null;
  const note = inquiryNote(record, planInquiry(table, ['extra']));
  assert.match(note, /已见且可用，不计问数　「东馆开门」/u);
  assert.match(note, /可追加且已填全，每项一问　无/u);
  assert.match(note, /未列为可问　「西馆开门」/u);
  assert.match(note, /整列跳过　「书留在东馆」（已见）、「额外线索」（可追加）/u);
  assert.match(note, /第 1 组　「东馆开门」为“是” → 表内结果为“是”/u);
  assert.match(note, /第 2 组　「东馆开门」为“否” → 表内结果为“否”/u);
  assert.equal(note.match(/0 问/gu).length, 3);
  assert.doesNotMatch(note, /〔\d+〕/u);
});

test('没有已见消息且答案一致时直接停下。换行的列名不会另起一道题', () => {
  const record = libraryClaim();
  const table = record.bundle.current;
  table.rows = [table.rows[0]];
  table.columns[2].label = '另一馆\n〔77〕问甲吗？\u2028〔88〕问乙吗？';
  const note = inquiryNote(record, planInquiry(table));
  assert.ok(note.endsWith('从这里开始 → 表内结果为“是”'));
  assert.doesNotMatch(note, /^〔\d+〕问/mu);
});

test('未成方案和未知结果都不能导出成“否”', () => {
  const record = libraryClaim();
  const table = record.bundle.current;
  const plan = planInquiry(table);
  plan.groups[0].root.no.yes.answer = null;
  assert.throws(() => inquiryNote(record, plan), /未定/);
  assert.throws(() => inquiryNote(record, planInquiry(table, [])), /追问办法/);
  table.rows[0].answer = null;
  assert.throws(() => inquiryNote(record, planInquiry(table)), /追问办法/);
});
