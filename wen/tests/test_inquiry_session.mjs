import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {sampleClaim} from '../web/claim_draft.mjs';
import {parseClaimRecord, serializeClaim} from '../web/claim_record.mjs';
import {maxBytes} from '../web/reading.mjs';
import {reviseClaim} from '../web/revision_claims.mjs';
import {begin, beginInquiry, change, handoff, receive, review} from '../web/revision_session.mjs';

const bundle = JSON.parse(readFileSync(new URL('../web/reading-pickup.json', import.meta.url), 'utf8'));
const initial = serializeClaim({schema: 'wen-claim-v1', bundle, ...sampleClaim('pickup')});
const usable = reviseClaim(initial, '只有「码有效」，才「现在能取件」。');
const response = {decision: '怀疑', reason: '柜机停用时码仍有效。', action: '先问站点。'};
const inquiry = {opened: ['down', 'pickup'], response};
const skip = {opened: [], response: null};
const start = (record, text = initial) => beginInquiry(text, '接受', '出门', 1, record);
const endorse = round => change(round, {type: 'endorse', actor: '甲'});
const execute = round => change(round, {type: 'execute'});
const reflection = {reason: '需要核对柜机。', kept: '取件码', next: '等待', reopen: '可凭证件取件时'};
const reflect = round => change(round, {type: 'reflect', reflection});

test('未请求提示的旧稿和自查中直接看结果的稿子分别保存，不替人补答', () => {
  const first = begin(initial, '接受', '出门', 1);
  assert.deepEqual(first.first, {decision: '接受', action: '出门'});
  assert.equal(first.versions[0].hinted, false);
  for (const [schema, prior] of [['wen-review-v1', first], ['wen-review-v2', reflect(first)]]) {
    const legacy = JSON.stringify({schema, list: null, rounds: [prior]});
    const old = receive(legacy);
    assert.equal(handoff(old.history), legacy);
    const second = start(skip, old.text);
    const wire = handoff([...old.history, second]);
    assert.equal(JSON.parse(wire).schema, 'wen-review-v3');
    const {history, text} = receive(wire);
    assert.deepEqual(history, [prior, second]);
    assert.deepEqual(history[1].first.inquiry, skip);
    const third = reflect(begin(text, '还不确定', '另查', 1));
    const mixed = handoff([...history, third]);
    assert.equal(JSON.parse(mixed).schema, 'wen-review-v3');
    assert.deepEqual(receive(mixed).history[2].first, {decision: '还不确定', action: '另查'});
    assert.equal(handoff(receive(mixed).history), mixed);
  }
});

test('自查按首稿现表核对，后来的提示、自述、换表和表态不能改写它', () => {
  const input = structuredClone(inquiry);
  const first = start(input);
  input.opened.reverse();
  input.response.action = '照旧出门';
  assert.deepEqual(first.first, {decision: '接受', action: '出门', inquiry});
  assert.throws(() => change(first, {type: 'inquiry', inquiry: skip}));
  assert.throws(() => execute(endorse(first)), /不足以支持/);
  const claim = parseClaimRecord(usable);
  claim.bundle.current.rows.find(r => r.id === 'down').id = 'later';
  const text = serializeClaim(claim);
  const prior = change(endorse(reflect(first)), {type: 'hint'});
  const next = change(prior, {type: 'reconsider', text});
  assert.deepEqual(review(next).consent.active, []);
  const done = execute(endorse(next));
  const wire = handoff([done]);
  const incoming = receive(wire);
  assert.deepEqual(incoming.history[0].first.inquiry, inquiry);
  assert.deepEqual(incoming.history[0].versions[0].reflection, reflection);
  assert.equal(incoming.history[0].versions[0].hinted, true);
  const second = start({opened: ['later'], response: null}, incoming.text);
  assert.deepEqual(review(second).consent.active, []);
  assert.throws(() => start(inquiry, incoming.text));
  const archive = handoff([...incoming.history, second]);
  assert.deepEqual(receive(archive).history, [done, second]);
  const wrong = JSON.parse(archive);
  wrong.rounds[0].first.inquiry.opened = ['later'];
  assert.throws(() => receive(JSON.stringify(wrong)), /首稿现表/);
});

test('相同原话、材料与表态下，各种自查回答和直接看结果给出同一清单，接收时仍复算', () => {
  const plain = execute(endorse(begin(usable, '接受', '出门', 1)));
  for (const record of [skip, inquiry, {opened: [], response: {
    decision: '还不确定', reason: '𠀀'.repeat(500), action: '問'.repeat(500),
  }}]) {
    const done = execute(endorse(start(record, usable)));
    assert.deepEqual(review(done), review(plain));
    const wire = handoff([done], {reserveWithdrawals: true});
    assert.deepEqual(receive(wire).history, [done]);
    for (const edit of [
      d => { d.schema = 'wen-review-v1'; },
      d => { d.schema = 'wen-review-v2'; },
      d => { delete d.rounds[0].first.inquiry; },
      d => { d.list.checkRows.push('down'); },
      d => { d.list.inquiry = inquiry; },
      d => { d.rounds[0].versions[0].inquiry = inquiry; },
    ]) {
      const data = JSON.parse(wire);
      edit(data);
      assert.throws(() => receive(JSON.stringify(data)));
    }
  }
});

test('开轮和接收均拒绝重复行、仅见于旧表的行、错字段、非法回答与无效文字', () => {
  const claim = parseClaimRecord(initial);
  claim.bundle.before.rows[0].id = 'earlier';
  const text = serializeClaim(claim);
  const wire = handoff([start(inquiry, text)]);
  for (const record of [
    null, [], {}, {opened: []}, {response}, {...inquiry, approved: true},
    ...['down', ['down', 'down'], ['earlier'], [null], Array(1)].map(opened => ({opened, response})),
    ...[false, [], {}, {...response, approved: true}, {...response, decision: '同意'},
      {decision: '接受', action: '停下'}, {...response, reason: 1}, {...response, action: ''},
      {...response, reason: '　\n '}, {...response, action: '\uD800'},
      {...response, reason: '𠀀'.repeat(501)}, {...response, action: 'a'.repeat(501)},
    ].map(response => ({opened: [], response})),
  ]) {
    assert.throws(() => start(record, text), TypeError);
    const data = JSON.parse(wire);
    data.rounds[0].first.inquiry = record;
    assert.throws(() => receive(JSON.stringify(data)), TypeError);
  }
});

test('容量检查计入自查记录并为仍有效的票预留撤回空间', () => {
  const round = endorse(start(inquiry));
  const reserve = () => handoff([round], {reserveWithdrawals: true});
  assert.equal(reserve(), handoff([round]));
  const spare = maxBytes - Buffer.byteLength(handoff([round]));
  const copy = round.events.at(-1);
  const step = Buffer.byteLength(',' + JSON.stringify(copy));
  round.events.push(...Array(Math.floor(spare / step)).fill(copy));
  round.first.action += 'x'.repeat(spare % step);
  assert.equal(Buffer.byteLength(handoff([round])), maxBytes);
  assert.throws(reserve, /file size/);
});
