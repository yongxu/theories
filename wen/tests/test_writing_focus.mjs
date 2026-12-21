import assert from 'node:assert/strict';
import test from 'node:test';
import {fromQuestion, recordOf} from '../web/claim_draft.mjs';
import {resolveClaim} from '../web/claim_record.mjs';
import {verifiedRepair} from '../web/claim_repair.mjs';
import {itemLabel} from '../web/reading_edits.mjs';
import {repairs} from '../web/claim_logic.mjs';
import {showFocus} from '../web/writing_focus.mjs';

const draft = sentence => {
  const {bundle, draft} = fromQuestion('我能借到吗？', sentence);
  return recordOf(bundle, draft);
};

function focusText(record, focus) {
  const actions = [], output = [];
  showFocus({replaceChildren: (...args) => output.push(...args), append: (...args) => output.push(...args)},
    record, resolveClaim(record), {
      focus,
      el(tag, cls, ...args) { return args.join(''); },
      button(label, run) { actions.push([label, run]); return label; },
    });
  return {text: output.join(''), actions};
}

test('提示里的显示名不能偷换成另一列，即使那一列也通过', () => {
  const record = draft('只要「在馆」，就「能借到」。');
  const t = record.bundle.current;
  t.columns.push({id: 'c2', label: '证有效'}, {id: 'c3', label: '证有效'},
    {id: 'c4', label: '证有效 [c2]'});
  t.rows = [
    {id: 'a', label: '当天', values: {c1: true, c2: true, c3: true, c4: true}, answer: true},
    {id: 'b', label: '次日', values: {c1: true, c2: false, c3: true, c4: true}, answer: false},
  ];
  const rule = resolveClaim(record);
  assert.equal(new Set(t.columns.map(c => itemLabel(t.columns, c.id))).size, t.columns.length);
  assert.deepEqual(repairs(t, rule), [['c2']]);
  assert.equal(verifiedRepair(record, rule, ['c2']), null);
  assert.doesNotMatch(focusText(record).text, /用这句再核对/);
  t.rows[1].values.c4 = false;
  assert.equal(verifiedRepair(record, rule, ['c2']), null);
  assert.equal(verifiedRepair(record, rule, ['c4']).sentence, '只要「在馆」且「证有效 [c2]」，就「能借到」。');
  t.columns[2].label = '开馆';
  assert.equal(verifiedRepair(record, rule, ['c2']).sentence, '只要「在馆」且「证有效」，就「能借到」。');
});

test('反向反例不靠多加条件解决', () => {
  for (const sentence of ['只有「在馆」，才「能借到」。', '「能借到」当且仅当「在馆」。']) {
    const record = draft(sentence);
    record.bundle.current.rows[0] = {id: 'r1', label: '馆外配送', values: {c1: false}, answer: true};
    assert.match(focusText(record).text, /再加条件也消不掉/);
  }
});

test('试想中的两种回答不产生事实', () => {
  const record = draft('只要「在馆」，就「能借到」。');
  record.bundle.current.rows[0].values.c1 = true;
  const before = structuredClone(record);
  const {text} = focusText(record);
  assert.match(text, /若答“是”整句在这些情形中成立/);
  assert.match(text, /若答“否”整句有反例/);
  assert.deepEqual(record, before);
});

test('当且仅当两面都错，提示、原因和跳转对应同一个反例', () => {
  const record = draft('「能借到」当且仅当「在馆」。');
  record.bundle.current.rows = [
    {id: 'a', label: '甲', values: {c1: true}, answer: false},
    {id: 'b', label: '乙', values: {c1: false}, answer: true},
  ];
  let selected;
  const {text, actions} = focusText(record, id => { selected = id; });
  assert.match(text, /乙.*结果已经成立/);
  actions.find(([label]) => label.startsWith('查看反例'))[1]();
  assert.equal(selected, 'b');
});
