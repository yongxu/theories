import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {fromQuestion, recordOf, sampleClaim} from '../web/claim_draft.mjs';
import {assessClaim} from '../web/claim_logic.mjs';
import {parseClaimRecord, resolveClaim, serializeClaim} from '../web/claim_record.mjs';
import {maxBytes, maxColumns, maxRows} from '../web/reading.mjs';
import {editRecord} from '../web/writing_changes.mjs';

const reopen = record => parseClaimRecord(serializeClaim(record));
function start() {
  const {bundle, draft} = fromQuestion('今天我能借到这本书吗？', '只要「书在馆」，就「今天能借到」。');
  return reopen(recordOf(bundle, draft));
}
const entry = () => ({type: 'case', label: '周三', values: {c1: true}, answer: null});

test('同名情形逐件补事实，未填不算否，按编号修改后重开仍能定位反例', () => {
  const original = start();
  const first = editRecord(original, {...entry(), id: 'r1', answer: true});
  const change = entry();
  const pending = editRecord(first, change);
  change.values.c1 = false;
  const [a, b] = pending.bundle.current.rows;
  assert.deepEqual(a, first.bundle.current.rows[0]);
  assert.notEqual(a.id, b.id);
  assert.equal(a.label, b.label);
  assert.equal(b.values.c1, true);
  assert.equal(b.answer, null);
  assert.deepEqual(assessClaim(pending.bundle.current, resolveClaim(pending)).unresolved, [b.id]);
  const fixed = editRecord(pending, {...entry(), id: b.id, answer: false});
  const loaded = reopen(fixed);
  assert.deepEqual(loaded, fixed);
  assert.deepEqual(loaded.bundle.before, original.bundle.before);
  assert.deepEqual(loaded.bundle.current.rows, [a, {...b, answer: false}]);
  assert.deepEqual(assessClaim(loaded.bundle.current, resolveClaim(loaded)).counterexamples, [b.id]);
  assert.equal(b.answer, null);
  assert.deepEqual(original, start());
});

test('加条件不代填、不默认看得见，改写只重绑用到的列，留作原表须显式选择', () => {
  const initial = editRecord(start(), {...entry(), answer: false});
  const added = editRecord(initial, {type: 'column', label: '证件有效'});
  const table = added.bundle.current;
  const id = table.columns.at(-1).id;
  assert.deepEqual(table.visible, []);
  assert.deepEqual(table.rows, initial.bundle.current.rows.map(row => ({
    ...row, values: {...row.values, [id]: null},
  })));
  assert.deepEqual(resolveClaim(added).columns, ['c1']);
  const ids = [id, 'c1'];
  const shown = editRecord(added, {type: 'visible', ids});
  ids.pop();
  assert.deepEqual(shown.bundle.current.visible, [id, 'c1']);
  assert.deepEqual(editRecord(shown, {type: 'visible', ids: []}), added);
  const sentence = ' 只有「证件有效」，才「今天能借到」。 ';
  const changed = reopen(editRecord(shown, {type: 'sentence', sentence}));
  assert.deepEqual(changed, {...shown, sentence});
  assert.deepEqual(resolveClaim(changed), {mode: 'onlyIf', columns: [id], action: null});
  assert.deepEqual(changed.bundle.before, initial.bundle.before);
  const pinned = editRecord(changed, {type: 'pin'});
  assert.deepEqual(reopen(pinned).bundle.before, changed.bundle.current);
  pinned.bundle.current.rows[0].values[id] = true;
  assert.deepEqual(pinned.bundle.before, changed.bundle.current);
  assert.equal(changed.bundle.current.rows[0].values[id], null);
});

test('仅原表里有的编号既不能拿来更新，也不重新分给新情形或条件', () => {
  const record = start();
  const {before} = record.bundle;
  before.columns.push({id: 'c2', label: '有预约'});
  before.rows[0].values.c2 = null;
  before.rows.push({...before.rows[0], id: 'r2'});
  assert.throws(() => editRecord(record, {...entry(), id: 'r2'}), /情形编号/);
  const appended = editRecord(record, entry());
  const next = editRecord(appended, {type: 'column', label: '未过期'});
  assert.notEqual(next.bundle.current.rows.at(-1).id, 'r2');
  assert.notEqual(next.bundle.current.columns.at(-1).id, 'c2');
  assert.deepEqual(next.bundle.before, before);
});

test('拒绝漏填、多字段、重名条件、无效引用和更换结果，失败不改动原件', () => {
  const record = start();
  for (const change of [
    null, {type: 'delete'}, {type: 'pin', before: {}}, {...entry(), id: undefined},
    {...entry(), id: 'missing'}, {...entry(), extra: true}, {...entry(), label: ' '},
    {type: 'case', label: '周三', values: {c1: true}}, {...entry(), answer: 0},
    ...[{}, {c1: null, extra: false}, {c1: undefined}, {c1: '是'}].map(values => ({...entry(), values})),
    ...['书在馆', '「能借」', '分\n行', '', '字'.repeat(501)].map(label => ({type: 'column', label})),
    {type: 'column', label: '在架', visible: true},
    ...[['c1', 'c1'], ['r1'], [null], Array(1), 'c1'].map(ids => ({type: 'visible', ids})),
    {type: 'visible', ids: [], question: '换问'},
    {type: 'sentence', sentence: record.sentence, meaning: record.meaning},
    {type: 'sentence', sentence: '只要「缺列」，就「今天能借到」。'},
    {type: 'sentence', sentence: '只要「书在馆」，就「明天能借到」。'},
    {type: 'sentence', sentence: '只要「书在馆」，就能选「今天能借到」。'},
  ]) assert.throws(() => editRecord(record, change), /\p{Script=Han}/u);
  assert.throws(() => editRecord(JSON.parse(serializeClaim(record)), {type: 'pin'}), /四个字段/);
  assert.deepEqual(record, start());
});

test('行动表即使能正确重开也不能在此修改', () => {
  const bundle = JSON.parse(readFileSync(new URL('../web/response-rehearsal.json', import.meta.url), 'utf8'));
  const action = reopen(recordOf(bundle, sampleClaim('rehearsal')));
  assert.throws(() => editRecord(action, {type: 'pin'}), /行动表/);
});

test('满行可修订，满列不可追加，连同绑定的交接文件不能超限', () => {
  const record = start();
  const table = record.bundle.current;
  table.rows = Array.from({length: maxRows}, (_, i) => ({...table.rows[0], id: 'row' + i}));
  assert.throws(() => editRecord(record, entry()), /最多/);
  assert.equal(editRecord(record, {...entry(), id: 'row0'}).bundle.current.rows.length, maxRows);
  let wide = start();
  for (let i = 1; i < maxColumns; i++) wide = editRecord(wide, {type: 'column', label: '条件' + i});
  assert.throws(() => editRecord(wide, {type: 'column', label: '再一条'}), /最多/);
  const sentence = wide.sentence + ' '.repeat(maxBytes - Buffer.byteLength(serializeClaim(wide)) + 1);
  assert.throws(() => editRecord(wide, {type: 'sentence', sentence}), /1 MiB/);
});
