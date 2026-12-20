import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {
  alternatives, changeContext, evaluate, maxBytes, newCase, parseBundle, serializeBundle,
} from '../web/reading.mjs';

const sample = readFileSync(new URL('../web/reading-doors.json', import.meta.url), 'utf8');
const doors = () => parseBundle(sample);

test('unseen west-only vs a familiar but now wrong answer, before and after a repair', () => {
  const bundle = doors();
  const report = evaluate(bundle);
  assert.equal(report.before.kind, 'rule');
  assert.deepEqual(report.current.witness, ['both', 'repair']);
  assert.deepEqual(report.replay.slice(3), [
    {id: 'west_only', status: 'unseen', output: null},
    {id: 'repair', status: 'wrong', output: true},
  ]);
  const table = bundle.current;
  assert.deepEqual(alternatives(table), [['west', 'ramp']]);
  table.visible = ['west', 'ramp'];
  assert.equal(evaluate(bundle).current.kind, 'rule');
  assert.deepEqual(evaluate(bundle).replay, report.replay);
  // Make the repair itself the next reader's baseline.
  bundle.before = structuredClone(table);
  changeContext(table, {...table, scope: 'Threshold height can vary.'}, true);
  const sixth = newCase(table, 'threshold', 'A high threshold', table.rows[2]);
  assert.deepEqual(sixth.values, {east: null, west: true, ramp: true});
  table.rows.push(sixth);
  assert.equal(evaluate(bundle).current.kind, 'pending');
  assert.deepEqual(evaluate(bundle).replay.at(-1), {id: 'threshold', status: 'unknown', output: true});
  sixth.answer = false;
  assert.deepEqual(evaluate(bundle).current.witness, ['both', 'threshold']);
  assert.deepEqual(evaluate(bundle).replay.at(-1), {id: 'threshold', status: 'wrong', output: true});
  assert.deepEqual(alternatives(table), []);
  const reopened = parseBundle(serializeBundle(bundle));
  assert.deepEqual(evaluate(reopened), evaluate(bundle));
  assert.equal(evaluate({...bundle, before: table, current: bundle.before}).replay.length, 0);
});

test('changing purpose or scope cannot silently inherit answers', () => {
  const bundle = doors();
  const table = bundle.current;
  changeContext(table, {...table, scope: 'East also has a ramp.'});
  assert.ok(table.rows.every(r => r.answer === null));
  assert.equal(evaluate(bundle).replay[3].status, 'unseen');
  assert.equal(evaluate(bundle).replay[2].status, 'unknown');
  assert.equal(alternatives(table), null);
  table.rows[1].answer = true;
  changeContext(table, {...table, observer: 'Passerby'}, true);
  assert.equal(table.rows[1].answer, true);
  assert.ok(evaluate(bundle).replay.every(r => r.status === 'changed'));
  changeContext(table, {...table, question: 'At least one open?'}, true);
  assert.ok(table.rows.every(r => r.answer === null));
  assert.equal(evaluate(bundle).before.kind, 'rule');
});

test('an honest joke needs zero signals, a partially known pair can still refute a rule', () => {
  const bundle = doors();
  const table = bundle.current;
  table.visible = [];
  for (const row of table.rows) row.answer = true;
  assert.deepEqual(alternatives(table), [[]]);
  assert.deepEqual(evaluate(bundle).current.rule, [{seen: [], answer: true}]);
  table.rows[0].answer = null;
  table.rows[2].answer = false;
  const {current} = evaluate(bundle);
  assert.deepEqual(current.unresolved, ['closed']);
  assert.deepEqual(current.witness, ['east_only', 'both']);
  assert.deepEqual(current.rule, []);
});

test('reject untrusted conclusions, duplicate keys and accidental defaults', () => {
  for (const change of [
    b => b.current.report = {kind: 'rule'},
    b => b.current.rows[0].answer = 0,
    b => delete b.current.rows[0].values.ramp,
    b => b.current.rows[1].id = b.current.rows[0].id,
    b => b.current.visible = ['east', 'east'],
    b => b.current.visible = ['answer'],
    b => b.current.columns[1].label = '\u0085',
    b => b.current.rows[0].label = '\uD800',
    b => b.current.rows = [],
    b => b.schema = 'dao-reading-v2',
  ]) {
    const b = doors();
    change(b);
    assert.throws(() => parseBundle(JSON.stringify(b)));
  }
  assert.throws(() => parseBundle(sample.replace('"east":false', '"e\\u0061st":true,"east":false')));
  assert.throws(() => parseBundle(' '.repeat(maxBytes) + sample));
  const b = doors();
  b.before.columns.push({id: 'constructor', label: 'constructor'});
  b.before.rows.forEach(r => r.values.constructor = true);
  b.before.visible.push('constructor');
  b.current.question += ' ": \\" : 😀 ';
  b.before.question = b.current.question;
  assert.ok(evaluate(parseBundle(serializeBundle(b))).replay.every(r => r.status === 'unknown'));
});

test('browser and Mirror independently agree on both tables and every old output', () => {
  const inputs = [];
  // Vary the selected signals, answer pattern, and order independently of the fixtures.
  for (let i = 0; i < 256; i++) {
    const b = doors();
    const table = b.current;
    const ids = table.columns.map(c => c.id);
    table.visible = ids.filter((_, j) => i & (1 << j));
    table.rows.forEach((r, j) => r.answer = Boolean(i & (8 << j)));
    const works = subset => table.rows.every(a => table.rows.every(b =>
      a.answer === b.answer || subset.some(id => a.values[id] !== b.values[id])));
    const minimal = Array.from({length: 8}, (_, mask) => ids.filter((_, j) => mask & (1 << j)))
      .filter(s => works(s) && s.every(id => !works(s.filter(other => other !== id))));
    assert.deepEqual(alternatives(table), minimal);
    assert.equal(evaluate(b).current.kind === 'rule', works(table.visible));
    inputs.push(b);
    if (i % 8 === 0) {
      const extra = structuredClone(b);
      extra.current.rows[3].answer = null;
      extra.current.rows[4].values.east = null;
      extra.current.visible.reverse();
      if (i % 16 === 0) extra.before.visible = ['east'];
      inputs.push(extra);
    }
  }
  const reports = JSON.parse(execFileSync('python3', ['-B', '-c',
    'import json, sys\nfrom mirror.reading import evaluate\nprint(json.dumps([evaluate(b) for b in json.load(sys.stdin)]))'],
    {cwd: new URL('../../', import.meta.url), input: JSON.stringify(inputs), encoding: 'utf8'}));
  inputs.forEach((input, i) => {
    const other = reports[i];
    for (const snapshot of [other.before, other.current]) {
      assert.equal(snapshot.probe, snapshot.kind === 'split' ? 'SPLIT' : 'UNMAPPED_YET');
      delete snapshot.probe;
    }
    assert.deepEqual(evaluate(input), other);
  });
});
