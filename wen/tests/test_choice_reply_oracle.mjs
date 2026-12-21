import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {orderViews} from '../web/choice_order.mjs';
import {diagnoseReply} from '../web/choice_reply.mjs';

// A policy has one bit per possible source reading, even absent readings.
// Try every such truth table directly, without grouping or comparing rows.
function canReport(rows, sourceIds) {
  const inputs = 2 ** sourceIds.length;
  for (let policy = 0; policy < 2 ** inputs; policy++) {
    if (rows.every(({values}) => {
      const index = sourceIds.reduce((n, key) => 2 * n + Number(values[key]), 0);
      return Boolean(policy & (1 << index)) === values.reply;
    })) return true;
  }
  return false;
}

test('三行两项本地读数，穷举 512 张完整表和不同可见列下的回信策略', () => {
  const table = {
    question: '选哪边？', observer: '收信人', scope: '只看这三行',
    columns: ['x', 'y', 'reply'].map(id => ({id, label: id})), visible: ['x', 'reply'],
    actions: [{id: 'left', label: '左'}, {id: 'right', label: '右'}],
  };
  for (let mask = 0; mask < 512; mask++) {
    table.rows = ['a', 'b', 'c'].map((id, i) => {
      const bits = mask >> (3 * i);
      const values = {x: !!(bits & 1), y: !!(bits & 2), reply: !!(bits & 4)};
      return {id, label: id, values, ok: {left: values.reply, right: !values.reply}};
    });
    for (const ids of [[], ['x'], ['y'], ['x', 'y'], ['y', 'x']]) {
      const possible = canReport(table.rows, ids);
      const report = diagnoseReply(table, 'reply', ids);
      assert.equal(report.kind, possible ? 'rule' : 'blocked', `mask=${mask}, source=${ids}`);
      assert.deepEqual(report.visible, ids);
      const row = id => table.rows.find(r => r.id === id).values;
      const seen = id => ids.map(key => row(id)[key]);
      if (possible) {
        assert.deepEqual(report.cells.flatMap(c => c.rows).sort(), ['a', 'b', 'c']);
        for (const cell of report.cells) for (const id of cell.rows) {
          assert.deepEqual(cell.seen, seen(id));
          assert.equal(cell.answer, row(id).reply);
        }
      } else {
        const [yes, no] = report.witness;
        assert.deepEqual(seen(yes), seen(no));
        assert.equal(row(yes).reply, true);
        assert.equal(row(no).reply, false);
      }
    }
  }
});

test('消息有用、发信人能如实回信、收信人仍记得电脑接口，各是一个条件', () => {
  const {current} = JSON.parse(readFileSync(new URL('../web/response-adapter.json', import.meta.url), 'utf8'));
  current.columns.push({id: 'vga', label: '教室登记表写着 VGA'});
  for (const row of current.rows) row.values.vga = ['b', 'd'].includes(row.id);
  const {early, late} = orderViews(current, 'hdmi');
  assert.deepEqual([early.kind, late.kind], ['rule', 'blocked']);
  // Both USB-C cases look the same to this sender, but one requires “yes”.
  const uninformed = diagnoseReply(current, 'hdmi', ['usb_c']);
  assert.equal(uninformed.kind, 'blocked');
  assert.ok([['a', 'b'], ['c', 'd']].some(pair => pair.every((id, i) => uninformed.witness[i] === id)));
  const informed = diagnoseReply(current, 'hdmi', ['vga']);
  assert.equal(informed.kind, 'rule');
  for (const {seen, answer} of informed.cells) assert.equal(answer, !seen[0]);
  const forgot = {...current, visible: ['hdmi']};
  assert.equal(diagnoseReply(forgot, 'hdmi', ['vga']).kind, 'rule');
  assert.equal(orderViews(forgot, 'hdmi').early.kind, 'blocked');
});
