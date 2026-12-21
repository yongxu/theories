import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {serializeClaim} from '../../../../wen/web/claim_record.mjs';
import {begin, change, handoff, receive, review} from '../../../../wen/web/revision_session.mjs';

const fixture = new URL('../../../../wen/web/reading-pickup.json', import.meta.url);
const claim = serializeClaim({
  schema: 'wen-claim-v1', bundle: JSON.parse(readFileSync(fixture, 'utf8')),
  sentence: '只要「码有效」且「已到站」且「柜机可用」，就「现在能取件」。', meaning: '现在能取件',
});

// Keep the sender's sequence independent of delivery order. Each await
// yields to already queued callbacks once. A lost message never arrives.
async function replay({withdraw, again, third = false}, wait) {
  let inbox = begin(claim, '接受', '通知取件', 2);
  for (const actor of third ? ['甲', '乙', '丙'] : ['甲', '乙']) {
    inbox = change(inbox, {type: 'endorse', actor});
  }
  const start = inbox.events.length;
  let sender = inbox;
  const refused = [];
  async function send(type, delay) {
    sender = change(sender, {type, actor: '乙'});
    const event = sender.events.at(-1);
    if (delay === null) return;
    for (let i = 0; i < delay; i++) await Promise.resolve();

    const next = {...inbox, events: [...inbox.events, event]};
    if (review(inbox).list) {
      assert.throws(() => review(next), /已生成复核清单/);
      refused.push(event);
    } else {
      review(next);
      inbox = next;
    }
  }

  const pending = [];
  if (withdraw !== undefined) pending.push(send('withdraw', withdraw));
  if (again !== undefined) pending.push(send('endorse', again));
  const before = handoff([inbox]);
  // A reader comes once, at the original deadline, in both arms.
  const pickup = Promise.resolve().then(() => JSON.parse(handoff([inbox])).list);

  if (wait) await Promise.resolve();
  const execute = () => change(inbox, {type: 'execute'});
  if (review(inbox).ready) inbox = execute();
  else assert.throws(execute, /席位还不够/);
  const saved = handoff([inbox]);
  const [round] = receive(saved).history;
  const {list, consent} = review(round);
  await Promise.all(pending);
  return {before, sent: sender.events.slice(start), saved, list, consent,
    refused, picked: await pickup, readyAfterDelivery: review(inbox).ready};
}

test('乙没再发、撤回在途、撤回丢失，立即执行的读数和交接文件逐字相同', async () => {
  const silent = await replay({}, false);
  assert.deepEqual(silent.sent, []);
  assert.deepEqual(silent.list.actors, ['甲', '乙']);
  for (const delay of [1, null]) {
    const r = await replay({withdraw: delay}, false);
    assert.deepEqual(r.sent, [{type: 'withdraw', actor: '乙', version: 1, seq: 2}]);
    assert.equal(r.before, silent.before);
    assert.equal(r.saved, silent.saved);
    assert.deepEqual(r.refused, delay === null ? [] : r.sent);
  }
});

test('及时收到就挡下。多等一次能接住迟一拍的撤回，迟两拍仍无法追改', async () => {
  const immediate = await replay({withdraw: 1}, false);
  const waited = await replay({withdraw: 1}, true);
  assert.equal(waited.before, immediate.before);
  assert.deepEqual(waited.sent, immediate.sent);
  assert.deepEqual(immediate.list.actors, ['甲', '乙']);
  for (const r of [waited, await replay({withdraw: 0}, false), await replay({withdraw: 0}, true)]) {
    assert.equal(r.list, null);
    assert.deepEqual(r.consent.active, ['甲']);
    assert.equal(r.consent.latest.乙, 2);
  }
  for (const wait of [false, true]) {
    const later = await replay({withdraw: 2}, wait);
    assert.equal(later.saved, immediate.saved);
    assert.deepEqual(later.refused, immediate.sent);
  }
});

test('甲丙独立足票时两次都生成，重读清单才能看见乙是否仍列名', async () => {
  const route = {third: true, withdraw: 1};
  const now = await replay(route, false);
  const waited = await replay(route, true);
  assert.deepEqual(now.list.actors, ['甲', '乙', '丙']);
  assert.deepEqual(waited.list, {...now.list, actors: ['甲', '丙']});
});

test('撤回先到、重投稍迟，原时刻未生成仍能续收。乱序也按乙的发出顺序算', async () => {
  const route = {withdraw: 0, again: 1};
  const now = await replay(route, false);
  assert.equal(now.list, null);
  assert.equal(now.readyAfterDelivery, true);
  const waited = await replay(route, true);
  assert.deepEqual(waited.list.actors, ['甲', '乙']);
  assert.equal(waited.consent.latest.乙, 3);
  const reversed = await replay({withdraw: 1, again: 0}, true);
  assert.deepEqual(reversed.sent, waited.sent);
  assert.deepEqual(reversed.list, waited.list);
  assert.equal(reversed.consent.ignored.size, 1);
});

test('沉默和失联仍分不清。即使无人改判，等候也让只来一次的接手人取不到清单', async () => {
  const now = await replay({}, false);
  const waited = await replay({}, true);
  const lost = await replay({withdraw: null}, true);
  assert.equal(lost.saved, waited.saved);
  assert.equal(waited.saved, now.saved);
  assert.deepEqual(now.picked, now.list);
  assert.equal(waited.picked, null);
});
