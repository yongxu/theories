import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {assessClaim} from '../web/claim_logic.mjs';
import {explainClaim} from '../web/claim_words.mjs';

const fixture = name => JSON.parse(readFileSync(new URL('../web/' + name + '.json', import.meta.url), 'utf8'));
const pickup = {mode: 'if', columns: ['valid'], action: null};
const rehearsal = {mode: 'iff', columns: ['early'], action: 'noon'};
const explain = (table, rule, outcome = '现在可领') => explainClaim(table, rule, outcome, assessClaim(table, rule));

test('an advance code separates the directions even when the selected claim holds', () => {
  const {before, current} = fixture('reading-pickup');
  assert.match(explain(before, pickup).contrast, /还没分出/);
  const a = explain(current, pickup);
  assert.match(a.reading, /只要.*码有效.*现在可领/);
  assert.match(a.verdict, /2 行反例/);
  assert.deepEqual(a.details.map(d => d.id), ['early', 'down']);
  assert.match(a.details[0].text, /04.*先发码，件未到.*条件已满足.*现在可领.*不成立/);
  const b = explain(current, {...pickup, mode: 'onlyIf'});
  assert.match(b.reading, /只有.*现在可领.*码有效/);
  assert.match(b.verdict, /所列情形.*成立.*1 行/);
  assert.deepEqual(b.details, []);
  assert.equal(a.contrast, b.contrast);
  assert.match(b.contrast, /04.*先发码，件未到.*推翻了“只要”，没推翻“只有”/);
});

test('a choice can fail in both directions, on different rows', () => {
  const {current} = fixture('response-rehearsal');
  const words = explain(current, rehearsal, '中午');
  assert.match(words.reading, /当且仅当.*早上能排练.*选「中午」都可行.*反过来/);
  assert.deepEqual(words.details.map(d => d.id), ['b', 'c']);
  assert.match(words.details[0].text, /02.*名单乙.*只有.*选「中午」可行.*早上能排练.*否/);
  assert.match(words.details[1].text, /03.*名单丙.*只要.*选「中午」却不可行/);
  assert.match(words.contrast, /02.*推翻了“只有”，没推翻“只要”/);
});

test('name only undecided cells and keep pending rows alongside counterexamples', () => {
  const {current} = fixture('reading-pickup');
  const rule = {...pickup, mode: 'iff', columns: ['here', 'valid']};
  const [route, ready] = current.rows;
  route.values.valid = null; // “here” already false
  route.answer = null;
  ready.values.here = ready.values.valid = ready.values.ready = ready.answer = null;
  const words = explain(current, rule);
  assert.match(words.verdict, /1 行反例.*2 行待核/);
  assert.deepEqual(words.details.map(d => d.id), ['route', 'pickup', 'down']);
  assert.match(words.details[0].text, /待核.*答案「现在可领」/);
  assert.doesNotMatch(words.details[0].text, /码有效/);
  assert.match(words.details[1].text, /已到站.*码有效.*答案「现在可领」/);
  assert.doesNotMatch(words.details[1].text, /柜机可用/);
});

test('unknown is neither a counterexample nor an observed joint occurrence', () => {
  const {before} = fixture('reading-pickup');
  before.rows[1].values.valid = null;
  const empty = explain(before, pickup);
  assert.match(empty.verdict, /没有一行能确认/);
  assert.deepEqual(empty.details, []);
  assert.match(empty.contrast, /还没分出/);
  const open = explain(before, {...pickup, mode: 'onlyIf'});
  assert.match(open.verdict, /1 行待核/);
  assert.match(open.details[0].text, /请核对「码有效」/);
  assert.match(open.contrast, /还没分出/);
});

test('a pending action is located by row and action even with repeated labels', () => {
  const {before} = fixture('response-rehearsal');
  before.actions[2].label = '中午';
  before.rows[1].label = before.rows[0].label;
  before.rows[1].ok.noon = null;
  const report = assessClaim(before, rehearsal);
  const original = structuredClone({before, rehearsal, report});
  const words = explainClaim(before, rehearsal, '中午', report);
  assert.equal(words.details[0].id, 'b');
  assert.match(words.details[0].text, /02.*名单甲.*选项「中午 \[noon\]」/);
  assert.deepEqual({before, rehearsal, report}, original);
});
