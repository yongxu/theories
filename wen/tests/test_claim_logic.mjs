import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {assessClaim, repairs} from '../web/claim_logic.mjs';
import {parseBundle as reading} from '../web/reading.mjs';
import {parseBundle as response} from '../web/response.mjs';

const doors = () => reading(readFileSync(new URL('../web/reading-doors.json', import.meta.url), 'utf8'));
const booking = () => response(readFileSync(new URL('../web/response-rehearsal.json', import.meta.url), 'utf8'));
const west = {mode: 'if', columns: ['west'], action: null};
const trits = (n, count) => Array.from({length: count}, (_, i) => [false, true, null][Math.floor(n / 3 ** i) % 3]);

test('the repair row defeats sufficiency but leaves necessity intact', () => {
  const {before, current} = doors();
  assert.equal(assessClaim(before, west).kind, 'holds');
  const report = assessClaim(current, west);
  assert.equal(report.kind, 'refuted');
  assert.deepEqual(report.counterexamples, ['repair']);
  assert.deepEqual(report.support, ['both', 'west_only']);
  assert.equal(assessClaim(current, {...west, mode: 'onlyIf'}).kind, 'holds');
  assert.deepEqual(repairs(current, west), [['ramp']]); // recorded, still invisible
  assert.deepEqual(repairs(current, {...west, mode: 'iff'}), []);
  const bothWays = {mode: 'iff', columns: ['east'], action: null};
  assert.deepEqual(assessClaim(current, bothWays).counterexamples, ['east_only', 'west_only', 'repair']);
  assert.deepEqual(current, doors().current);
});

test('an action claim checks the proposed slot on every row, not a common choice', () => {
  const {current} = booking();
  const noon = {mode: 'if', columns: ['early'], action: 'noon'};
  assert.deepEqual(assessClaim(current, noon).counterexamples, ['c']);
  assert.deepEqual(assessClaim(current, {...noon, mode: 'onlyIf'}).counterexamples, ['b']);
  assert.equal(assessClaim(current, {...noon, action: 'morning', mode: 'iff'}).kind, 'holds');
  assert.deepEqual(repairs(current, noon), []);
  current.columns.push({id: 'weekday', label: '工作日'});
  for (const row of current.rows) row.values.weekday = row.id !== 'c';
  assert.deepEqual(repairs(current, noon), [['weekday']]);
  current.rows[0].ok.noon = null;
  assert.deepEqual(assessClaim(current, noon).unresolved, ['a']);
  assert.deepEqual(repairs(current, noon), []);
});

test('every partial two-signal row agrees with all compatible Boolean completions', () => {
  const {current} = doors();
  const row = current.rows[0];
  current.rows = [row];
  const complete = Array.from({length: 8}, (_, n) => [Boolean(n & 1), Boolean(n & 2), Boolean(n & 4)]);
  for (let n = 0; n < 27; n++) {
    const flags = trits(n, 3);
    [row.values.east, row.values.west, row.answer] = flags;
    const possible = complete.filter(bits => flags.every((x, i) => x === null || x === bits[i]));
    const truth = predicate => possible.every(predicate) ? true : possible.some(predicate) ? null : false;
    const left = truth(([a, b]) => a && b);
    const right = row.answer;
    const forward = truth(([a, b, c]) => !(a && b) || c);
    const backward = truth(([a, b, c]) => !c || (a && b));
    const iff = truth(([a, b, c]) => (a && b) === c);
    const support = left && right ? [row.id] : [];
    for (const [mode, value] of Object.entries({if: forward, onlyIf: backward, iff})) {
      assert.deepEqual(assessClaim(current, {mode, columns: ['east', 'west'], action: null}), {
        kind: value === false ? 'refuted' : value === null ? 'pending' : support.length ? 'holds' : 'vacuous',
        rows: [{id: row.id, left, right, forward, backward}],
        counterexamples: value === false ? [row.id] : [],
        unresolved: value === null ? [row.id] : [], support,
      });
    }
  }
});

test('repairs must settle open rows and preserve a joint witness, even for longer minimal sets', () => {
  const {current} = doors();
  const ids = ['west', 'x', 'y', 'z', 'never', 'unknown'];
  current.columns = ids.map(id => ({id, label: id}));
  current.visible = ['west'];
  current.rows = [
    {id: 'hit', label: '通过', values: {west: true, x: true, y: true, z: true, never: false, unknown: null}, answer: true},
    {id: 'miss', label: '反例', values: {west: true, x: false, y: true, z: false, never: false, unknown: false}, answer: false},
    {id: 'open', label: '未定', values: {west: true, x: null, y: false, z: false, never: false, unknown: false}, answer: null},
  ];
  const report = assessClaim(current, west);
  assert.equal(report.kind, 'refuted');
  assert.deepEqual(report.unresolved, ['open']);
  assert.deepEqual(repairs(current, west), [['x', 'y'], ['z']]);
  for (const extra of ['never', 'unknown']) {
    assert.equal(assessClaim(current, {...west, columns: ['west', extra]}).kind, 'vacuous');
  }
  current.rows[1].answer = true;
  assert.equal(assessClaim(current, west).kind, 'pending');
  assert.deepEqual(repairs(current, west), []);
});

test('all minimal repairs match direct reassessment on 3^8 small tables', () => {
  const {before} = doors();
  const [hit, miss, other] = before.rows;
  hit.values.west = miss.values.west = true;
  hit.answer = true;
  miss.answer = false;
  const candidates = [['east'], ['ramp'], ['east', 'ramp']];
  for (let n = 0; n < 3 ** 8; n++) {
    [hit.values.east, hit.values.ramp, miss.values.east, miss.values.ramp,
      other.values.east, other.values.ramp, other.values.west, other.answer] = trits(n, 8);
    const works = candidates.filter(extra =>
      assessClaim(before, {...west, columns: ['west', ...extra]}).kind === 'holds');
    const minimal = works.filter(s => !works.some(t => t.length < s.length && t.every(id => s.includes(id))));
    assert.deepEqual(repairs(before, west), minimal);
  }
});

test('reject stale or ill-typed rules before evaluating either entry point', () => {
  const {current} = doors();
  const slots = booking().current;
  for (const check of [assessClaim, repairs]) {
    for (const columns of [[], ['west', 'west'], [null], Array(1), ['constructor'], 'west']) {
      assert.throws(() => check(current, {...west, columns}), TypeError);
    }
    for (const rule of [null, {...west, mode: 'unless'}, {...west, action: 'west'}, {...west, kind: 'holds'}]) {
      assert.throws(() => check(current, rule), TypeError);
    }
    for (const action of [null, 'early', 0, undefined]) {
      assert.throws(() => check(slots, {mode: 'onlyIf', columns: ['early'], action}), TypeError);
    }
  }
});
