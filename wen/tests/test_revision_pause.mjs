import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {sampleClaim} from '../web/claim_draft.mjs';
import {serializeClaim} from '../web/claim_record.mjs';
import {maxBytes} from '../web/reading.mjs';
import {reviseClaim} from '../web/revision_claims.mjs';
import {begin, beginInquiry, change, handoff, receive, review} from '../web/revision_session.mjs';

const bundle = JSON.parse(readFileSync(new URL('../web/reading-pickup.json', import.meta.url), 'utf8'));
const initial = serializeClaim({schema: 'wen-claim-v1', bundle, ...sampleClaim('pickup')});
const text = reviseClaim(initial, '只有「码有效」，才「现在能取件」。');
const start = paused => begin(text, '接受', '去取件', 2, paused);
const inquiry = {opened: ['down'], response: null};
const pair = round => ['甲', '乙'].reduce((r, actor) => change(r, {type: 'endorse', actor}), round);
const pause = (round, actor) => change(round, {type: 'pause', actor});
const resume = (round, actor) => change(round, {type: 'resume', actor});
const execute = round => change(round, {type: 'execute'});

test('换稿清票，足票仍等原席逐一解除暂缓，收件时重算清单', () => {
  const waiting = pause(pause(pair(start()), '丙'), '甲');
  assert.deepEqual(waiting.events.at(-1), {type: 'pause', actor: '甲', version: 1, reflectionCount: 0});
  assert.throws(() => change(waiting, {type: 'resume', actor: '甲', seq: 1}));
  const nextText = reviseClaim(text, '只要「码有效」且「已到站」且「柜机可用」，就「现在能取件」。');
  const next = change(waiting, {type: 'reconsider', text: nextText});
  assert.deepEqual(review(next).consent.active, []);
  const oneLeft = resume(pair(next), '甲');
  assert.equal(review(oneLeft).ready, false);
  assert.throws(() => execute(oneLeft), /暂缓/);
  const released = resume(oneLeft, '丙');
  assert.deepEqual(released.events.at(-1), {type: 'resume', actor: '丙', version: 2});
  const done = execute(released);
  const wire = handoff([done]);
  assert.equal(JSON.parse(wire).schema, 'wen-review-v6');
  assert.deepEqual(receive(wire), {text: nextText, history: [done], paused: []});
  assert.deepEqual(JSON.parse(wire).list.actors, ['甲', '乙']);
  for (const edit of [
    d => { d.rounds[0].events.splice(-2, 1); },
    d => { d.rounds[0].events.at(-2).version = 1; },
    d => { d.rounds[0].events.at(-2).seq = 1; },
    d => { d.list.actors.push('丙'); },
    d => { d.list.checkRows = []; },
  ]) {
    const data = JSON.parse(wire);
    edit(data);
    assert.throws(() => receive(JSON.stringify(data)));
  }
});

test('每轮逐席核对未解除的暂缓，自查不接旧票，交接不得增删或调换席位', () => {
  const first = pause(pause(pair(start()), '丙'), '甲');
  const incoming = receive(handoff([first]));
  assert.deepEqual(incoming.paused, ['甲', '丙']);
  const second = beginInquiry(incoming.text, '怀疑', '核对柜机状态', 2, inquiry, incoming.paused);
  incoming.paused.pop();
  assert.deepEqual(review(second).consent.active, []);
  assert.deepEqual(second.events[0].paused, ['甲', '丙']);
  const history = [...incoming.history, resume(second, '甲')];
  const wire = handoff(history);
  assert.equal(JSON.parse(wire).schema, 'wen-review-v6');
  const next = receive(wire);
  assert.deepEqual(next.paused, ['丙']);
  assert.equal(handoff(next.history), wire);
  for (const bad of [[], ['甲'], ['乙'], ['甲', '丙']]) {
    assert.throws(() => handoff([...next.history, start(bad)]), /暂缓/);
  }
  const third = pair(start(next.paused));
  assert.throws(() => execute(third), /暂缓/);
  const archive = handoff([...history, execute(resume(third, '丙'))]);
  assert.deepEqual(receive(archive).paused, []);
  const broken = JSON.parse(archive);
  delete broken.rounds[2].events[0].paused;
  broken.rounds[2].events.splice(-2, 1); // The last round alone would still yield the same list.
  assert.throws(() => receive(JSON.stringify(broken)), /上一轮/);
});

test('旧暂缓可保留在前轮。第一次记下自述位置之后，后轮不能退回缺失位置', () => {
  const counted = resume(pause(start(), '甲'), '甲');
  const legacy = structuredClone(counted);
  delete legacy.events[1].reflectionCount;
  assert.deepEqual(receive(handoff([legacy, counted])).history, [legacy, counted]);
  assert.throws(() => handoff([counted, legacy]), /后续暂缓/);
});

test('单句与旧交接无暂缓，只有继承的暂缓时仍用第四版', () => {
  assert.deepEqual(receive(text), {text, history: [], paused: []});
  const legacy = start([]);
  assert.equal(Object.hasOwn(legacy.events[0], 'paused'), false);
  const inherited = start(['乙']);
  const wire = handoff([inherited]);
  assert.equal(JSON.parse(wire).schema, 'wen-review-v4');
  for (const bad of [null, '甲', {}, ['乙', '甲'], ['甲', '甲'], ['丁']]) {
    assert.throws(() => start(bad), TypeError);
  }
  for (const [schema, prior] of [
    ['wen-review-v1', legacy],
    ['wen-review-v2', change(legacy, {type: 'reflect',
      reflection: {reason: '未定', kept: '未定', next: '等候', reopen: '未定'}})],
    ['wen-review-v3', beginInquiry(text, '接受', '去取件', 2, inquiry)],
  ]) {
    const old = {schema, list: null, rounds: [prior]};
    const saved = JSON.stringify(old);
    assert.deepEqual(receive(saved).paused, []);
    assert.equal(handoff(receive(saved).history), saved);
    assert.throws(() => receive(JSON.stringify({...old, schema: 'wen-review-v4'})), /版本/);
    assert.throws(() => receive(JSON.stringify({...JSON.parse(wire), schema})), /版本/);
    assert.throws(() => handoff([prior, inherited]), /上一轮/);
  }
});

test('容量恰好够撤票和解除时可交错进行，满包另开也保留暂缓', () => {
  const pending = pause(pause(pair(start()), '乙'), '丙');
  const steps = [
    {type: 'withdraw', actor: '甲'}, {type: 'resume', actor: '丙'},
    {type: 'resume', actor: '乙'}, {type: 'withdraw', actor: '乙'},
  ];
  const reserve = round => handoff([round], {reserveWithdrawals: true});
  // Pad with ignored duplicates. Size the remaining space by actual actions.
  function fill(actions) {
    const spare = maxBytes - Buffer.byteLength(handoff([actions.reduce(change, pending)]));
    const round = structuredClone(pending);
    const duplicate = round.events[1];
    const size = Buffer.byteLength(',' + JSON.stringify(duplicate));
    round.events.push(...Array(Math.floor(spare / size)).fill(duplicate));
    round.first.action += 'x'.repeat(spare % size);
    return round;
  }
  const tight = fill(steps);
  assert.equal(reserve(tight), handoff([tight]));
  const withdrawalsFirst = [steps[3], steps[0], steps[1], steps[2]];
  for (const order of [steps, withdrawalsFirst]) {
    let current = tight;
    for (const command of order) {
      // Even after the last vote is withdrawn, releases need their own space.
      const extra = {...current, first: {...current.first, action: current.first.action + 'x'}};
      assert.throws(() => reserve(extra), /file size/);
      current = change(current, command);
      reserve(current);
    }
    assert.equal(Buffer.byteLength(handoff([current])), maxBytes);
  }
  const full = handoff([fill([])]);
  assert.equal(Buffer.byteLength(full), maxBytes);
  const {text: draft, history, paused} = receive(full);
  const fresh = begin(draft, '怀疑', '另查', 2, paused);
  assert.throws(() => handoff([...history, fresh]), /file size/);
  assert.deepEqual(review(fresh).consent.active, []);
  assert.deepEqual(receive(reserve(fresh)).paused, ['乙', '丙']);
  assert.throws(() => execute(pair(fresh)), /暂缓/);
});
