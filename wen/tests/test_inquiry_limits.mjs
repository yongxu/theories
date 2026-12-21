import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {isDeepStrictEqual} from 'node:util';
import {assessClaim} from '../web/claim_logic.mjs';
import {parseClaimRecord, resolveClaim} from '../web/claim_record.mjs';
import {inquiryLimits} from '../web/inquiry_limits.mjs';
import {maxColumns, maxRows} from '../web/reading.mjs';

const sample = name => readFileSync(new URL(`../web/${name}.json`, import.meta.url), 'utf8');
const kinds = ['holds', 'refuted', 'vacuous'];
const both = {mode: 'if', columns: ['here', 'free'], action: null};
const books = (...rows) => ({
  question: '能借出吗？', observer: '借书人', scope: '馆内借阅',
  columns: [{id: 'here', label: '书在馆'}, {id: 'free', label: '未被预约'}], visible: ['here'],
  rows: rows.map(([here, free, answer], i) => ({
    id: 'r' + i, label: '书' + i, values: {here, free}, answer,
  })),
});

test('两行六格，逐个枚举布尔补全，核对三种方向下所有可能结论与每份举例', () => {
  const table = bits => books(bits.slice(0, 3), bits.slice(3));
  for (const mode of ['if', 'onlyIf', 'iff']) {
    const rule = {...both, mode};
    const complete = Array.from({length: 64}, (_, n) => {
      const bits = Array.from({length: 6}, (_, i) => Boolean(n & (1 << i)));
      const {kind, rows} = assessClaim(table(bits), rule);
      return {bits, kind, projection: rows.map(({id, left, right}) => ({id, left, right}))};
    });
    for (let n = 0; n < 3 ** 6; n++) {
      const bits = Array.from({length: 6}, (_, i) => [true, false, null][Math.floor(n / 3 ** i) % 3]);
      for (const opened of [[], ['r0'], ['r1'], ['r1', 'r0']]) {
        const seen = bits.map((x, i) => i % 3 === 0 || opened.includes(i < 3 ? 'r0' : 'r1') ? x : null);
        const fits = complete.filter(c => seen.every((x, i) => x === null || x === c.bits[i]));
        const {possible, witnesses} = inquiryLimits(table(bits), rule, opened);
        assert.deepEqual(possible, kinds.filter(kind => fits.some(c => c.kind === kind)));
        assert.deepEqual(Object.keys(witnesses), possible);
        for (const kind of possible) {
          assert.ok(fits.some(c => c.kind === kind && isDeepStrictEqual(c.projection, witnesses[kind])));
        }
      }
    }
  }
});

test('Q10 只打开第 4 行，两种举例只在第 3 行的结果不同。再看第 3 行就能推翻原句', () => {
  const record = parseClaimRecord(sample('revision-brake'));
  const table = record.bundle.current, rule = resolveClaim(record);
  const {possible, witnesses: {holds, refuted}} = inquiryLimits(table, rule, ['v1k1']);
  assert.deepEqual(possible, ['holds', 'refuted']);
  assert.deepEqual(holds[2], {id: 'v1k0', left: true, right: true});
  assert.deepEqual(refuted, holds.with(2, {...holds[2], right: false}));
  assert.deepEqual(inquiryLimits(table, rule, ['v1k0']).possible, ['refuted']);
});

test('打开所有行后，空格仍未知。举例既不改原表，也不影响另一个例子', () => {
  const table = books([true, null, true], [false, null, false]);
  const copy = structuredClone(table);
  assert.equal(assessClaim(table, both).kind, 'vacuous');
  const {possible, witnesses} = inquiryLimits(table, both, ['r0', 'r1']);
  assert.deepEqual(possible, ['holds', 'vacuous']);
  witnesses.holds[1].right = true;
  assert.equal(witnesses.vacuous[1].right, false);
  assert.deepEqual(table, copy);
});

test('未打开的条件和答案整批替换，连举例也不变，取值时禁止触碰它们', () => {
  const table = books([true, false, true], [true, true, true]);
  const check = () => inquiryLimits(table, both, ['r1']);
  const expected = check();
  const row = table.rows[0];
  row.values.free = true;
  row.answer = false;
  assert.deepEqual(check(), expected);
  Object.defineProperty(row.values, 'free', {get: () => assert.fail('未公开的条件')});
  Object.defineProperty(row, 'answer', {get: () => assert.fail('未公开的答案')});
  assert.deepEqual(check(), expected);
});

test('行动表只取打开行里原句指定的行动，隐藏部分即使已有反例也不能先取', () => {
  const record = {schema: 'wen-claim-v1', bundle: JSON.parse(sample('response-rehearsal')),
    sentence: '只有「早上能排练」，才「中午」。', meaning: 'noon'};
  const table = record.bundle.current, rule = resolveClaim(record);
  assert.deepEqual(inquiryLimits(table, rule, ['b']).possible, ['refuted']);
  Object.defineProperty(table.rows[1], 'ok', {get: () => assert.fail('未公开的行动')});
  Object.defineProperty(table.rows[0].ok, 'morning', {get: () => assert.fail('未指定的行动')});
  assert.deepEqual(inquiryLimits(table, rule, []).possible, kinds);
  assert.deepEqual(inquiryLimits(table, rule, ['a']).possible, ['holds', 'refuted']);
  table.rows[0].ok.noon = null;
  assert.deepEqual(inquiryLimits(table, rule, ['a']).possible, kinds);
});

test('拒绝无效或重复行号及与当前表不符的规则', () => {
  const table = books([true, true, true]);
  for (const opened of [null, 'r0', [0], Array(1), ['r1'], ['r0', 'r0'], ['constructor']]) {
    assert.throws(() => inquiryLimits(table, both, opened), TypeError);
  }
  assert.throws(() => inquiryLimits(table, {...both, action: 'noon'}, []), TypeError);
  assert.throws(() => inquiryLimits(table, {...both, columns: ['missing']}, []), TypeError);
});

test('满表所有格都未知，三种可能都给出整表举例', () => {
  const ids = Array.from({length: maxColumns}, (_, i) => 'c' + i);
  const table = {...books(), columns: ids.map(id => ({id, label: id})), visible: ids,
    rows: Array.from({length: maxRows}, (_, i) => ({
      id: 'r' + i, label: '书' + i, values: Object.fromEntries(ids.map(id => [id, null])), answer: null,
    }))};
  const {possible, witnesses} = inquiryLimits(table, {...both, columns: ids}, table.rows.map(row => row.id));
  assert.deepEqual(possible, kinds);
  for (const kind of kinds) assert.equal(witnesses[kind].length, maxRows);
});
