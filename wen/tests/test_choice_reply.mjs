import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {diagnoseReply, replyPair} from '../web/choice_reply.mjs';
import {serializeBundle} from '../web/reading.mjs';

const sample = readFileSync(new URL('../web/response-adapter.json', import.meta.url), 'utf8');
const adapter = () => JSON.parse(sample).current;

test('没有读数也能转达常量，但不能偷看行名、行动或收信人的列', () => {
  const table = adapter();
  const report = diagnoseReply(table, 'hdmi', []);
  assert.equal(report.kind, 'blocked');
  assert.deepEqual(report.witness, ['a', 'b']);
  table.rows = table.rows.filter(row => row.values.hdmi);
  assert.deepEqual(diagnoseReply(table, 'hdmi', []), {
    kind: 'rule', visible: [], cells: [{seen: [], answer: true, rows: ['a', 'c']}],
    witness: null, unresolved: [],
  });
  table.rows[0].values.hdmi = null;
  assert.deepEqual(diagnoseReply(table, 'hdmi', []), {
    kind: 'pending', visible: [], cells: [], witness: null, unresolved: ['a'],
  });
});

function withRegister() {
  const table = adapter();
  table.columns.push({id: 'vga', label: '教室登记为 VGA'});
  for (const row of table.rows) row.values.vga = !row.values.hdmi;
  table.rows[0].values.usb_c = null;
  return table;
}

test('少看一列就能答时，列出实际用到的读数，保留待核行', () => {
  const table = withRegister();
  const original = structuredClone(table);
  assert.deepEqual(diagnoseReply(table, 'hdmi', ['usb_c', 'vga']), {
    kind: 'rule', visible: ['vga'], witness: null, unresolved: ['a'],
    cells: [
      {seen: [false], answer: true, rows: ['a', 'c']},
      {seen: [true], answer: false, rows: ['b', 'd']},
    ],
  });
  assert.deepEqual(table, original);
});

test('交接后 Mirror 可从原读数复算阻碍，也能从齐备的列复算粗读法', () => {
  const table = adapter();
  table.columns[0].label = table.columns[1].label;
  const blocked = replyPair(table, 'hdmi', ['usb_c']);
  const coarse = replyPair(withRegister(), 'hdmi', ['usb_c', 'vga']);
  assert.deepEqual(blocked.before.visible, []);
  assert.deepEqual(blocked.current.visible, ['usb_c']);
  assert.deepEqual(coarse.current.visible, ['vga']);
  assert.equal(coarse.current.rows[0].values.usb_c, null);
  for (const side of [blocked.before, blocked.current]) {
    assert.equal(side.question, table.columns[1].label);
    assert.match(side.observer, /hdmi.*回信人/);
    assert.equal(side.scope, table.scope);
    assert.deepEqual(side.columns, table.columns);
    assert.deepEqual(side.rows, table.rows.map(({id, label, values}) => ({id, label, values, answer: values.hdmi})));
  }
  const [failure, success] = JSON.parse(execFileSync('python3', ['-B', '-c',
    'import json, sys\nfrom mirror.reading import evaluate\nprint(json.dumps([evaluate(b) for b in json.load(sys.stdin)]))'],
    {cwd: new URL('../../', import.meta.url), encoding: 'utf8',
      input: '[' + [blocked, coarse].map(serializeBundle).join(',') + ']'}));
  assert.equal(failure.current.kind, 'split');
  assert.deepEqual(failure.current.witness, ['a', 'b']);
  assert.equal(success.before.kind, 'split');
  assert.equal(success.current.kind, 'rule');
  assert.deepEqual(success.current.rule, [{seen: [false], answer: true}, {seen: [true], answer: false}]);
  blocked.before.rows[0].values.hdmi = false;
  blocked.current.columns[0].label = '修改后';
  assert.deepEqual(blocked.current.rows[0].values, table.rows[0].values);
  assert.equal(blocked.current.rows[0].values.hdmi, true);
  assert.deepEqual(blocked.before.columns, table.columns);
  assert.notEqual(blocked.before.columns[0].label, '修改后');
});

test('待核没承诺有解。丙无论怎样补，都与甲或乙冲突', () => {
  const table = adapter();
  table.columns = [{id: 'x', label: '本地读数'}, {id: 'bit', label: '要转达的值'}];
  table.visible = [];
  table.rows = [false, true, null].map((x, i) => ({
    ...table.rows[i], label: '甲乙丙'[i], values: {x, bit: i !== 2},
  }));
  const diagnose = () => diagnoseReply(table, 'bit', ['x']);
  assert.deepEqual(diagnose(), {
    kind: 'pending', visible: ['x'], cells: [], witness: null, unresolved: ['c'],
  });
  const pair = replyPair(table, 'bit', ['x']);
  assert.deepEqual(pair.current.visible, ['x']);
  assert.equal(pair.current.rows[2].values.x, null);
  for (const x of [false, true]) {
    table.rows[2].values.x = x;
    assert.deepEqual(diagnose().witness, [x ? 'b' : 'a', 'c']);
  }
});

test('缺项不能抹去别行的反例，删去有缺项的列也不能制造反例', () => {
  const table = adapter();
  table.rows[0].values.usb_c = null;
  table.rows[1].values.usb_c = null;
  assert.deepEqual(diagnoseReply(table, 'hdmi', ['usb_c']), {
    kind: 'blocked', visible: ['usb_c'], cells: [], witness: ['c', 'd'], unresolved: ['a', 'b'],
  });
  table.rows.pop();
  assert.deepEqual(diagnoseReply(table, 'hdmi', ['usb_c']), {
    kind: 'pending', visible: ['usb_c'], cells: [], witness: null, unresolved: ['a', 'b'],
  });
});

test('拒绝自答、重复列、未知列及破损的交换表', () => {
  for (const source of [['hdmi'], ['usb_c', 'usb_c'], ['other'], 'usb_c', null, Array(1)]) {
    assert.throws(() => diagnoseReply(adapter(), 'hdmi', source), TypeError);
  }
  assert.throws(() => diagnoseReply(adapter(), 'unknown', []), TypeError);
  for (const change of [
    row => { row.values.hdmi = 0; },
    row => { delete row.values.usb_c; },
    row => { row.ok.c_hdmi = 'true'; },
    row => { row.id = 'b'; },
  ]) {
    const table = adapter();
    change(table.rows[0]);
    assert.throws(() => diagnoseReply(table, 'hdmi', ['usb_c']), TypeError);
  }
});
