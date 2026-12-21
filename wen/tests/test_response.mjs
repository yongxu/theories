import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {evaluate, maxActions, maxBytes, parseBundle, serializeBundle} from '../web/response.mjs';

const sample = readFileSync(new URL('../web/response-rehearsal.json', import.meta.url), 'utf8');
const rehearsal = () => parseBundle(sample);

test('every pair can rehearse together, but the three lists share no slot', () => {
  const bundle = rehearsal();
  const {current, replay} = evaluate(bundle);
  assert.deepEqual(current, {
    kind: 'blocked', unresolved: [], noAction: [],
    cells: [{
      seen: [], rows: ['a', 'b', 'c'], lower: [], upper: [], missing: [],
      rejects: [
        {action: 'morning', row: 'b'}, {action: 'noon', row: 'c'}, {action: 'evening', row: 'a'},
      ],
    }],
  });
  for (const row of bundle.current.rows) {
    const pair = bundle.current.rows.filter(r => r !== row);
    assert.equal(evaluate({...bundle, current: {...bundle.current, rows: pair}}).current.kind, 'rule');
  }
  assert.deepEqual(replay.at(-1), {id: 'c', output: 'noon', status: 'wrong'});
  assert.deepEqual(evaluate({...bundle, before: bundle.current}).replay, []);
  bundle.current.visible = ['early'];
  const repaired = evaluate(parseBundle(serializeBundle(bundle)));
  assert.equal(repaired.current.kind, 'rule');
  assert.deepEqual(repaired.current.cells.map(c => c.lower), [['morning'], ['noon', 'evening']]);
  assert.deepEqual(repaired.replay, replay);
});

test('only unresolved candidates need evidence, and one confirmed choice suffices', () => {
  const bundle = rehearsal();
  const [a, b, c] = bundle.current.rows;
  a.ok = {morning: null, noon: null, evening: null};
  b.ok.noon = null;
  c.ok = {morning: false, noon: true, evening: null};
  const {current} = evaluate(bundle);
  assert.equal(current.kind, 'pending');
  assert.deepEqual(current.cells[0], {
    seen: [], rows: ['a', 'b', 'c'], lower: [], upper: ['noon', 'evening'],
    rejects: [{action: 'morning', row: 'b'}],
    missing: [
      {action: 'noon', row: 'a'}, {action: 'noon', row: 'b'},
      {action: 'evening', row: 'a'}, {action: 'evening', row: 'c'},
    ],
  });
  assert.deepEqual(evaluate({...bundle, before: bundle.current}).replay, []);
  a.ok.noon = b.ok.noon = true;
  assert.equal(evaluate(bundle).current.kind, 'rule');
});

test('missing readings cannot conceal a row that alone rules out the whole menu', () => {
  const bundle = rehearsal();
  bundle.current.visible = ['early'];
  const last = bundle.current.rows.at(-1);
  last.values.early = null;
  assert.equal(evaluate(bundle).current.kind, 'pending');
  last.ok = {morning: false, noon: false, evening: false};
  const {current} = evaluate(bundle);
  assert.equal(current.kind, 'blocked');
  assert.deepEqual(current.noAction, ['c']);
  assert.deepEqual(current.unresolved, ['c']);
  assert.deepEqual(current.cells.map(c => c.rows), [['a'], ['b']]);
  last.values.early = true;
  assert.deepEqual(evaluate(bundle).current.noAction, ['c']);
});

function replayCase() {
  const bundle = rehearsal();
  const {before, current} = bundle;
  before.visible = ['late', 'early'];
  before.rows.pop();
  current.rows[2].ok.morning = null;
  current.rows.push({id: 'd', label: '名单丁', values: {early: null}, ok: {...current.rows[0].ok}});
  for (const table of [before, current]) {
    table.columns.push({id: 'late', label: '订场时已过中午'});
    for (const row of table.rows) row.values.late = false;
  }
  current.actions.reverse();
  return bundle;
}

test('old choices use the original menu and signals, and retain context changes', () => {
  const bundle = replayCase();
  const {replay} = evaluate(bundle);
  assert.deepEqual(replay, [
    {id: 'a', output: 'morning', status: 'correct'},
    {id: 'b', output: null, status: 'unseen'},
    {id: 'c', output: 'morning', status: 'unknown'},
    {id: 'd', output: null, status: 'unknown'},
  ]);
  for (const change of [
    t => t.question += '?', t => t.scope += '!', t => t.observer += '!',
    t => t.columns[0].label += '!', t => t.actions[0].label += '!',
    t => { t.actions.shift(); for (const row of t.rows) delete row.ok.evening; },
  ]) {
    const next = structuredClone(bundle);
    change(next.current);
    assert.deepEqual(evaluate(next).replay, replay.map(r => ({...r, status: 'changed'})));
  }
  bundle.current.columns[0].id = 'other';
  for (const row of bundle.current.rows) row.values = {other: true, late: false};
  assert.ok(evaluate(bundle).replay.every(r => r.status === 'unknown' && r.output === null));
});

test('the handoff accepts inputs only and never defaults a missing action', () => {
  for (const change of [
    b => b.schema = 'dao-reading-v1',
    b => b.current.kind = 'rule',
    b => b.current.actions = [],
    b => b.current.actions[0].id = 'noon',
    b => b.current.actions[1].label = '\u0085',
    b => {
      b.before.actions = Array.from({length: maxActions + 1}, (_, i) => ({id: 'a' + i, label: 'a'}));
      for (const row of b.before.rows) row.ok = Object.fromEntries(b.before.actions.map(a => [a.id, null]));
    },
    b => delete b.current.rows[0].ok.noon,
    b => b.current.rows[0].ok.extra = true,
    b => b.before.rows[0].ok.evening = 0,
    b => b.current.rows[0].answer = true,
    b => b.current.visible = ['morning'],
    b => b.current.visible = Array(1),
  ]) {
    const b = rehearsal();
    change(b);
    assert.throws(() => evaluate(b));
    assert.throws(() => serializeBundle(b));
    assert.throws(() => parseBundle(JSON.stringify(b)));
  }
  const json = serializeBundle(rehearsal());
  assert.throws(() => parseBundle(json.replace('"noon":true', '"n\\u006fon":false,"noon":true')));
  assert.throws(() => parseBundle(' '.repeat(maxBytes) + sample));
});

test('bounds match all completions, and Mirror agrees on both snapshots and replay', () => {
  const changed = replayCase();
  changed.current.scope += '!';
  const missing = rehearsal();
  missing.current.visible = ['early'];
  missing.current.rows[2].values.early = null;
  missing.current.rows[2].ok = {morning: false, noon: false, evening: false};
  const inputs = [rehearsal(), replayCase(), changed, missing, {...missing, before: missing.current}];
  // Dao.Test.BookingClient.unknownReading. Both known groups have a
  // choice, yet neither assignment of the last reading works.
  for (const answer of [null, true, false]) {
    const b = rehearsal(), t = b.current;
    t.columns = [{id: 'red', label: '红牌'}];
    t.visible = ['red'];
    t.rows.forEach((row, i) => {
      row.values = {red: [true, false, answer][i]};
      row.ok = {morning: i < 2, noon: false, evening: i === 2};
    });
    assert.equal(evaluate(b).current.kind, answer === null ? 'pending' : 'blocked');
    inputs.push(b);
  }
  const actions = rehearsal().current.actions.map(a => a.id);
  const complete = Array.from({length: 64}, (_, n) =>
    Array.from({length: 6}, (_, i) => Boolean(n & (1 << i))));
  // Two lists, three slots. Enumerate the compatible complete tables separately.
  for (let n = 0; n < 3 ** 6; n++) {
    const bundle = rehearsal();
    const flags = Array.from({length: 6}, (_, i) => [true, false, null][Math.floor(n / 3 ** i) % 3]);
    bundle.current.rows.pop();
    flags.forEach((x, i) => bundle.current.rows[Math.floor(i / 3)].ok[actions[i % 3]] = x);
    const possible = complete.filter(bits => flags.every((x, i) => x === null || x === bits[i]));
    const lower = actions.filter((_, i) => possible.every(bits => bits[i] && bits[i + 3]));
    const upper = actions.filter((_, i) => possible.some(bits => bits[i] && bits[i + 3]));
    const {current} = evaluate(bundle);
    assert.deepEqual(current.cells[0].lower, lower);
    assert.deepEqual(current.cells[0].upper, upper);
    assert.equal(current.kind, lower.length ? 'rule' : upper.length ? 'pending' : 'blocked');
    inputs.push(bundle);
  }
  const reports = JSON.parse(execFileSync('python3', ['-B', '-c',
    'import json, sys\nfrom mirror.response import evaluate\nprint(json.dumps([evaluate(b) for b in json.load(sys.stdin)]))'],
    {cwd: new URL('../../', import.meta.url), input: JSON.stringify(inputs), encoding: 'utf8'}));
  inputs.forEach((input, i) => assert.deepEqual(evaluate(input), reports[i]));
});
