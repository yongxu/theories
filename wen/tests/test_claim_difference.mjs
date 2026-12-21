import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {distinguish} from '../web/claim_difference.mjs';
import {assessClaim} from '../web/claim_logic.mjs';
import {resolveClaim} from '../web/claim_record.mjs';
import {parseBundle as reading} from '../web/reading.mjs';
import {parseBundle as response} from '../web/response.mjs';

const pickup = () => reading(readFileSync(new URL('../web/reading-pickup.json', import.meta.url), 'utf8'));
const rule = (mode, columns, action = null) => ({mode, columns, action});

test('the pickup question becomes an observed difference only when the early code is recorded', () => {
  const bundle = pickup();
  const resolve = sentence => resolveClaim({schema: 'wen-claim-v1', bundle, sentence, meaning: '现在能取件'});
  const left = resolve('只要「码有效」，就「现在能取件」。');
  const right = resolve('只要「码有效」且「已到站」，就「现在能取件」。');
  assert.deepEqual(distinguish(bundle.before, left, right), {
    kind: 'question', values: {here: false, valid: true}, yes: [true, true], no: [false, true],
  });
  assert.deepEqual(distinguish(bundle.current, left, right), {
    kind: 'observed', id: 'early', left: false, right: true,
  });
  assert.deepEqual(bundle, pickup());
});

test('necessity can require revisiting a listed combination with the other outcome', () => {
  const {current} = pickup();
  const left = rule('onlyIf', ['valid']), right = rule('onlyIf', ['valid', 'here']);
  const row = current.rows.find(r => r.id === 'early');
  for (const answer of [false, null]) {
    row.answer = answer;
    assert.deepEqual(distinguish(current, left, right), {
      kind: 'question', values: {here: false, valid: true}, yes: [true, false], no: [true, true],
    });
  }
  row.answer = true;
  assert.deepEqual(distinguish(current, left, right), {kind: 'observed', id: 'early', left: true, right: false});
});

test('prefer a new condition even when a listed one could distinguish the claims', () => {
  const {before} = pickup();
  before.rows = [before.rows[0]];
  const left = rule('if', ['valid']), right = rule('onlyIf', ['valid']);
  const question = {kind: 'question', values: {valid: true}, yes: [true, true], no: [false, true]};
  assert.deepEqual(distinguish(before, left, right), question);
  before.rows[0].label = '另一处境';
  before.rows[0].values.here = null;
  before.visible = [];
  assert.deepEqual(distinguish(before, left, right), question);
  before.rows[0].values.valid = null;
  assert.deepEqual(distinguish(before, left, right).values, {valid: false});
});

test('a false and an unknown verdict do not count as an observed disagreement', () => {
  const {current} = pickup();
  const left = rule('if', ['valid']), right = rule('if', ['here', 'valid']);
  const row = current.rows.find(r => r.id === 'early');
  row.values.here = null;
  assert.equal(distinguish(current, left, right).kind, 'question');
  // Another known false conjunct can settle the implication despite the blank.
  row.values.ready = false;
  assert.deepEqual(distinguish(current, left, rule('if', ['valid', 'here', 'ready'])),
    {kind: 'observed', id: 'early', left: false, right: true});
});

test('only the bound action matters, and stale rules or different actions are refused', () => {
  const {current} = response(readFileSync(new URL('../web/response-rehearsal.json', import.meta.url), 'utf8'));
  const left = rule('if', ['early'], 'noon'), right = rule('iff', ['early'], 'noon');
  assert.deepEqual(distinguish(current, left, right), {kind: 'observed', id: 'b', left: true, right: false});
  current.rows[1].ok.noon = null;
  assert.deepEqual(distinguish(current, left, right), {
    kind: 'question', values: {early: false}, yes: [true, false], no: [true, true],
  });
  assert.throws(() => distinguish(current, left, {...right, action: 'morning'}), TypeError);
  assert.throws(() => distinguish(current, left, {...right, columns: ['gone']}), TypeError);
  assert.throws(() => distinguish(current, {...left, mode: 'unless'}, right), TypeError);
});

test('every pair of three-column rules agrees with direct assessment on all complete rows', () => {
  const {current} = pickup();
  const ids = current.columns.map(c => c.id);
  const blank = {...current, rows: [{id: 'open', label: '待查', answer: null,
    values: Object.fromEntries(ids.map(id => [id, null]))}]};
  current.rows = Array.from({length: 16}, (_, i) => ({
    id: 'r' + i, label: '情形' + i, answer: i >= 8,
    values: Object.fromEntries(ids.map((id, j) => [id, Boolean(i & (1 << j))])),
  }));
  const rules = [];
  for (let mask = 1; mask < 8; mask++) {
    for (const mode of ['if', 'onlyIf', 'iff']) {
      const claim = rule(mode, ids.filter((_, i) => mask & (1 << i)));
      rules.push({claim, failed: new Set(assessClaim(current, claim).counterexamples)});
    }
  }
  for (const a of rules) for (const b of rules) {
    const first = current.rows.find(r => a.failed.has(r.id) !== b.failed.has(r.id));
    const question = distinguish(blank, a.claim, b.claim);
    if (!first) {
      assert.deepEqual(question, {kind: 'equivalent'});
      continue;
    }
    assert.deepEqual(distinguish(current, a.claim, b.claim), {
      kind: 'observed', id: first.id, left: !a.failed.has(first.id), right: !b.failed.has(first.id),
    });
    assert.equal(question.kind, 'question');
    const used = new Set([...a.claim.columns, ...b.claim.columns]);
    assert.deepEqual(new Set(Object.keys(question.values)), used);
    assert.ok(question.yes[0] !== question.yes[1] || question.no[0] !== question.no[1]);
    const matches = current.rows.filter(r => Object.entries(question.values).every(([id, v]) => r.values[id] === v));
    assert.ok(matches.length >= 2);
    for (const {id, answer} of matches) {
      assert.deepEqual(answer ? question.yes : question.no, [!a.failed.has(id), !b.failed.has(id)]);
    }
  }
});

test('column order is immaterial and a difference may require all twelve conditions', () => {
  const {before} = pickup();
  const ids = Array.from({length: 12}, (_, i) => 'c' + i);
  before.columns = ids.map(id => ({id, label: id}));
  before.visible = [];
  for (const row of before.rows) row.values = Object.fromEntries(ids.map(id => [id, null]));
  const left = rule('iff', ids), right = rule('iff', [...ids].reverse());
  assert.deepEqual(distinguish(before, left, right), {kind: 'equivalent'});
  assert.deepEqual(distinguish(before, left, {...right, mode: 'onlyIf'}), {
    kind: 'question', values: Object.fromEntries(ids.map(id => [id, true])),
    yes: [true, true], no: [false, true],
  });
});
