import assert from 'node:assert/strict';
import test from 'node:test';
import {assessClaim} from '../web/claim_logic.mjs';
import {nextQuestion} from '../web/writing_question.mjs';

const rule = {mode: 'if', columns: ['here'], action: null};
const books = (...rows) => ({
  question: '能借出吗？', observer: '借书人', scope: '馆内借阅',
  columns: [{id: 'here', label: '书在馆'}, {id: 'free', label: '未被预约'}], visible: [],
  rows: rows.map(([here, free, answer], i) => ({
    id: 'r' + i, label: '书' + i, values: {here, free}, answer,
  })),
});

test('只要书在馆就能借出。跳过无关空白，不代填读者的答案', () => {
  const table = books([false, null, null], [true, null, null]);
  const original = structuredClone(table);
  assert.deepEqual(nextQuestion(table, rule), {
    id: 'r1', column: null,
    yes: {kind: 'holds', state: 'support'}, no: {kind: 'refuted', state: 'refuted'},
  });
  assert.deepEqual(table, original);
  table.rows[1].answer = true;
  assert.equal(nextQuestion(table, rule), null);
  table.rows[1].answer = false;
  table.rows[0].values.here = true;
  assert.equal(nextQuestion(table, rule), null); // A counterexample outranks an open row.
});

test('多个缺口优先问能改变整表结论的一格，否则只区分这一行', () => {
  const both = {...rule, columns: ['here', 'free']};
  const table = books([null, null, false], [true, true, null]);
  assert.deepEqual(nextQuestion(table, both), {
    id: 'r1', column: null,
    yes: {kind: 'pending', state: 'support'}, no: {kind: 'refuted', state: 'refuted'},
  });
  table.rows[1].values.here = null;
  assert.deepEqual(nextQuestion(table, both), {
    id: 'r0', column: 'here',
    yes: {kind: 'pending', state: 'pending'}, no: {kind: 'pending', state: 'passes'},
  });
});

test('只有书在馆才能借出。不能借出时仅未被推翻，另有同真实例才算有支持', () => {
  const reverse = {...rule, mode: 'onlyIf'};
  const table = books([false, null, null]);
  assert.deepEqual(nextQuestion(table, reverse), {
    id: 'r0', column: null,
    yes: {kind: 'refuted', state: 'refuted'}, no: {kind: 'vacuous', state: 'passes'},
  });
  table.rows.push({...table.rows[0], id: 'r1', values: {here: true, free: null}, answer: true});
  assert.deepEqual(nextQuestion(table, reverse).no, {kind: 'holds', state: 'passes'});
});

test('当且仅当两侧都空时，补一格仍不能定。行动规则只问指定的选项', () => {
  const table = books([null, null, null]);
  table.actions = [{id: 'hold', label: '保留'}, {id: 'lend', label: '借出'}];
  const [row] = table.rows;
  delete row.answer;
  row.ok = {hold: false, lend: null};
  const iff = {...rule, mode: 'iff', action: 'lend'};
  const pending = {kind: 'pending', state: 'pending'};
  assert.deepEqual(nextQuestion(table, iff), {id: 'r0', column: 'here', yes: pending, no: pending});
  row.values.here = false;
  assert.deepEqual(nextQuestion(table, iff), {
    id: 'r0', column: null,
    yes: {kind: 'refuted', state: 'refuted'}, no: {kind: 'vacuous', state: 'passes'},
  });
  assert.deepEqual(row.ok, {hold: false, lend: null});
});

test('逐格重算两行表，核对三种方向的首问优先级与两种回答', () => {
  const score = q => q.yes.kind !== q.no.kind ? 2 : q.yes.state !== q.no.state ? 1 : 0;
  for (let mask = 0; mask < 3 ** 6; mask++) {
    const bits = Array.from({length: 6}, (_, i) => [true, false, null][Math.floor(mask / 3 ** i) % 3]);
    const table = books(bits.slice(0, 3), bits.slice(3));
    for (const mode of ['if', 'onlyIf', 'iff']) {
      const check = {...rule, mode, columns: ['here', 'free']};
      const initial = assessClaim(table, check);
      const question = nextQuestion(table, check);
      if (initial.kind !== 'pending') {
        assert.equal(question, null);
        continue;
      }
      const all = [];
      for (const [i, row] of table.rows.entries()) {
        if (!initial.unresolved.includes(row.id)) continue;
        for (const column of ['here', 'free', null]) {
          if ((column === null ? row.answer : row.values[column]) !== null) continue;
          const tryValue = value => {
            const copy = structuredClone(table);
            if (column === null) copy.rows[i].answer = value;
            else copy.rows[i].values[column] = value;
            const report = assessClaim(copy, check);
            const state = report.counterexamples.includes(row.id) ? 'refuted'
              : report.unresolved.includes(row.id) ? 'pending'
              : report.support.includes(row.id) ? 'support' : 'passes';
            return {kind: report.kind, state};
          };
          all.push({id: row.id, column, yes: tryValue(true), no: tryValue(false)});
        }
      }
      assert.equal(score(question), Math.max(...all.map(score)));
      assert.deepEqual(question, all.find(q => q.id === question.id && q.column === question.column));
    }
  }
});

test('128 行 × 12 列，末行才有足以推翻整表的空格', () => {
  const ids = Array.from({length: 12}, (_, i) => 'c' + i);
  const table = books();
  table.columns = ids.map(id => ({id, label: id}));
  table.rows = Array.from({length: 128}, (_, i) => ({
    id: 'r' + i, label: '书' + i, answer: false,
    values: Object.fromEntries(ids.map(id => [id, i === 127 && id !== 'c11' ? true : null])),
  }));
  assert.deepEqual(nextQuestion(table, {...rule, columns: ids}), {
    id: 'r127', column: 'c11',
    yes: {kind: 'refuted', state: 'refuted'}, no: {kind: 'pending', state: 'passes'},
  });
});
