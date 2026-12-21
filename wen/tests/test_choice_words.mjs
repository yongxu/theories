import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {timingNote} from '../web/choice_time.mjs';
import {choiceKind, orderViews} from '../web/choice_order.mjs';
import {describeOrder} from '../web/choice_words.mjs';

const fixture = () => JSON.parse(readFileSync(new URL('../web/response-rehearsal.json', import.meta.url), 'utf8'));
const describe = table => describeOrder(table, 'early', orderViews(table, 'early'));

test('a single advance answer lets two lineups share a previously excluded slot', () => {
  const {current, before} = fixture();
  const views = orderViews(current, 'early');
  const original = structuredClone({current, views});
  const words = describeOrder(current, 'early', views);
  assert.deepEqual({current, views}, original);
  assert.match(words.each, /3 行各有可行选项/);
  assert.match(words.common, /没有共同选项.*早上.*名单乙/);
  assert.match(words.late, /选定后.*早上能排练.*没有共同选项/);
  assert.match(words.early, /名单甲.*名单丙.*可选「早上」.*名单乙.*可选「中午」/);
  assert.match(words.change, /名单乙.*排除了「早上」.*“是”.*名单甲.*名单丙.*可选「早上」/);
  assert.deepEqual(words.rows, ['a', 'b', 'c']);
  // A new option can also be gained when a common slot already existed.
  const old = describe(before);
  assert.match(old.common, /所有行都可选「中午」/);
  assert.deepEqual(old.rows, ['a', 'b']);
});

test('a missing signal is not a third group or proof that the split helps', () => {
  const {current} = fixture();
  current.rows[2].values.early = null;
  const words = describe(current);
  assert.match(words.early, /名单丙.*早上能排练.*未知.*待定/);
  assert.match(words.late, /没有共同选项/);
  assert.deepEqual(words.rows, []);
  assert.match(words.change, /还看不出/);
  current.rows[2].ok = {morning: false, noon: false, evening: false};
  const blocked = describe(current);
  for (const mode of ['each', 'common', 'late', 'early']) {
    assert.match(blocked[mode], /名单丙.*排除了全部选项/);
  }
});

test('a split cannot prove a gain from missing acceptability or from identical options', () => {
  const {before} = fixture();
  before.rows[1].ok = {morning: null, noon: null, evening: false};
  const words = describe(before);
  assert.match(words.common, /请核对.*名单乙.*早上/);
  assert.match(words.early, /还不能定/);
  assert.deepEqual(words.rows, []);
  before.rows[1].ok = {...before.rows[0].ok};
  assert.deepEqual(describe(before).rows, []);
});

test('find the first real gain, without implying that a different group has a common choice', () => {
  const {current} = fixture();
  current.columns.push({id: 'hall', label: '大场地'});
  current.visible = ['hall', 'early'];
  // The first group stays together and has no common choice.
  const copy = current.rows.map(row => ({...row, id: row.id + '2', values: {...row.values, hall: false}}));
  current.rows.forEach(row => { row.values = {early: true, hall: true}; });
  current.rows.push(...copy);
  const words = describe(current);
  assert.match(words.late, /其余可见消息照旧/);
  assert.match(words.early, /01「名单甲」.*没有共同选项/);
  assert.match(words.change, /05「名单乙」.*04「名单甲」.*06「名单丙」/);
  assert.deepEqual(words.rows, ['a2', 'b2', 'c2']);
  current.rows[0].values.hall = null;
  assert.match(describe(current).late, /没有共同选项.*名单甲.*大场地.*未知/);
});

test('long names and many rows do not force an unbounded recital', () => {
  const {current} = fixture();
  current.actions[0].label = current.actions[1].label = '选项'.repeat(200);
  current.rows = Array.from({length: 128}, (_, i) => ({
    ...current.rows[i % 3], id: 'r' + i, label: '情形'.repeat(200),
  }));
  const words = describe(current);
  assert.equal(words.rows.length, 128);
  assert.match(words.change, /02.*\[morning\]/);
  assert.match(words.early, /\[noon\]/);
  for (const key of ['each', 'common', 'late', 'early', 'change']) assert.ok(words[key].length < 220);
});

test('a missing answer to a new question cannot take away an existing booking', () => {
  const {before} = fixture();
  before.rows[0].values.early = null;
  const views = orderViews(before, 'early');
  const words = describeOrder(before, 'early', views);
  assert.equal(views.early.kind, 'pending');
  assert.equal(views.late.kind, 'rule');
  assert.match(words.early, /未知.*仍可选「中午」/);
  assert.deepEqual(views.early.fallback.cells[0].rows, ['a', 'b']);
  assert.equal(choiceKind(views.early), 'rule');
  assert.match(timingNote(views, {left:'5', wait:'3', act:'2'}), /刚好，表内有保证。不等消息，表内有保证/);
  assert.match(timingNote(views, {left:'5', wait:'4', act:'2'}), /超时 1 分钟。不等消息，表内有保证/);
});

test('use the original informative column even when a new reading is missing', () => {
  const {current} = fixture();
  current.columns.push({id:'extra', label:'在一号厅'});
  current.visible = ['early'];
  current.rows.forEach((r, i) => { r.values.extra = i === 0 ? null : false; });
  const views = orderViews(current, 'extra');
  assert.equal(views.common.kind, 'blocked');
  assert.equal(views.late.kind, 'rule');
  assert.equal(views.early.kind, 'pending');
  assert.deepEqual(views.early.fallback.visible, ['early']);
  assert.deepEqual(views.early.fallback.cells, views.late.cells);
  assert.equal(choiceKind(views.early), 'rule');
  assert.equal(choiceKind(orderViews(current, 'early').late), 'blocked');
});
