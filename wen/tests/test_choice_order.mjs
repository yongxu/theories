import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {orderPair, orderViews} from '../web/choice_order.mjs';
import {evaluate, parseBundle, schema, serializeBundle} from '../web/response.mjs';

const sample = readFileSync(new URL('../web/response-rehearsal.json', import.meta.url), 'utf8');
const rehearsal = () => parseBundle(sample);

test('each list has a slot, no fixed slot works, and one signal can suffice', () => {
  const {before, current} = rehearsal();
  const {each, common, late, early} = orderViews(current, 'early');
  assert.equal(each.kind, 'rule');
  assert.deepEqual(each.cells.map(c => [c.seen, c.rows, c.lower]), [
    [[], ['a'], ['morning', 'noon']],
    [[], ['b'], ['noon', 'evening']],
    [[], ['c'], ['morning', 'evening']],
  ]);
  assert.equal(common.kind, 'blocked');
  assert.deepEqual(common.cells[0].rows, ['a', 'b', 'c']);
  assert.deepEqual(common, late);
  assert.equal(early.kind, 'rule');
  assert.deepEqual(early.cells.map(c => [c.rows, c.lower]), [
    [['a', 'c'], ['morning']], [['b'], ['noon', 'evening']],
  ]);
  assert.deepEqual(orderViews(before, 'early').common.cells[0].lower, ['noon']);
  assert.deepEqual(current, rehearsal().current);
});

test('an extra reading can leave every obstruction in place', () => {
  const {current} = rehearsal();
  current.columns.push({id: 'same', label: '在同一场地'});
  for (const row of current.rows) row.values.same = true;
  const {each, late, early} = orderViews(current, 'same');
  assert.equal(each.kind, 'rule');
  assert.equal(early.kind, 'blocked');
  assert.deepEqual(early.cells, [{...late.cells[0], seen: [true]}]);
});

test('the handoff keeps all other signals in order and isolates both snapshots', () => {
  const {current} = rehearsal();
  current.columns = ['rain', 'red', 'day'].map(id => ({id, label: id}));
  current.visible = ['day', 'rain', 'red'];
  current.rows.push({...current.rows[0], id: 'd', label: '名单丁'});
  current.rows.forEach((row, i) => {
    const rain = i < 2, red = i % 2 === 0;
    row.values = {rain, red, day: false};
    row.ok = {morning: rain === red, noon: rain !== red, evening: false};
  });
  const original = structuredClone(current);
  const pair = orderPair(current, 'rain');
  assert.deepEqual(pair, {
    schema, before: {...original, visible: ['day', 'red']},
    current: {...original, visible: ['day', 'red', 'rain']},
  });
  const {late, early} = orderViews(current, 'rain');
  assert.equal(late.kind, 'blocked');
  assert.equal(early.kind, 'rule');
  const reopened = evaluate(parseBundle(serializeBundle(pair)));
  assert.deepEqual(reopened.before, late);
  assert.deepEqual(reopened.current, early);
  pair.current.rows[0].values.rain = false;
  assert.equal(pair.before.rows[0].values.rain, true);
  assert.deepEqual(current, original);
});

test('unknown reading, open option and impossible row remain distinct', () => {
  const {current} = rehearsal();
  const [a, , c] = current.rows;
  c.values.early = null;
  const missing = orderViews(current, 'early');
  assert.equal(missing.each.kind, 'rule');
  assert.equal(missing.early.kind, 'pending');
  assert.deepEqual(missing.early.unresolved, ['c']);
  assert.equal(orderPair(current, 'early').current.rows[2].values.early, null);
  a.ok = {morning: null, noon: false, evening: false};
  const open = orderViews(current, 'early');
  assert.equal(open.each.kind, 'pending');
  assert.deepEqual(open.each.unresolved, []);
  assert.deepEqual(open.each.cells[0].missing, [{action: 'morning', row: 'a'}]);
  assert.equal(orderPair(current, 'early').before.rows[0].ok.morning, null);
  c.ok = {morning: false, noon: false, evening: false};
  const blocked = orderViews(current, 'early');
  for (const report of Object.values(blocked)) {
    assert.equal(report.kind, 'blocked');
    assert.deepEqual(report.noAction, ['c']);
  }
  assert.deepEqual(blocked.each.cells[0].missing, open.each.cells[0].missing);
  assert.deepEqual(blocked.early.unresolved, ['c']);
});

test('signal IDs cannot be replaced by a label or action', () => {
  const {current} = rehearsal();
  for (const fn of [orderViews, orderPair]) {
    for (const id of [undefined, 'morning', current.columns[0].label, 'missing']) {
      assert.throws(() => fn(current, id), TypeError);
    }
  }
});

test('a valid large snapshot can still be compared when doubling it exceeds 1 MiB', () => {
  const bundle = rehearsal(), t = bundle.current;
  // Control characters expand to six bytes each on the JSON wire.
  const label = '\u0001'.repeat(500);
  const items = prefix => Array.from({length: 12}, (_, i) => ({id: prefix + String(i).padStart(31, '0'), label}));
  t.columns = items('s');
  t.actions = items('a');
  t.rows = Array.from({length: 128}, (_, i) => ({
    id: 'r' + i, label, values: Object.fromEntries(t.columns.map(c => [c.id, false])),
    ok: Object.fromEntries(t.actions.map(a => [a.id, true])),
  }));
  const {current} = parseBundle(serializeBundle(bundle));
  const signal = current.columns[0].id;
  assert.throws(() => orderPair(current, signal), /file size/);
  assert.equal(orderViews(current, signal).each.cells.length, 128);
});

test('the adapter requires both ports, regardless of which one was known first', () => {
  const bundle = parseBundle(readFileSync(new URL('../web/response-adapter.json', import.meta.url), 'utf8'));
  assert.deepEqual(orderPair(bundle.current, 'hdmi'), bundle);
  for (const port of ['hdmi', 'usb_c']) {
    const {each, common, late, early} = orderViews(bundle.current, port);
    assert.deepEqual([each.kind, common.kind, late.kind, early.kind], ['rule', 'blocked', 'blocked', 'rule']);
    assert.deepEqual(early.cells.map(c => c.lower), [['c_hdmi'], ['c_vga'], ['dp_hdmi'], ['dp_vga']]);
    assert.ok(late.cells.every(c => c.upper.length === 0));
  }
});
