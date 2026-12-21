import assert from 'node:assert/strict';
import test from 'node:test';
import {serializeClaim} from '../web/claim_record.mjs';
import {maxBytes} from '../web/reading.mjs';
import {begin, change, handoff, issueReview, issueWindow, receive, review} from '../web/revision_session.mjs';

const row = {id: 'r', label: 'r', values: {x: true}, answer: true};
function claim(rows = [row], question = 'q') {
  const table = {question, scope: 's', observer: 'o', columns: [{id: 'x', label: 'x'}], visible: ['x'], rows};
  return serializeClaim({schema: 'wen-claim-v1', bundle: {schema: 'dao-reading-v1', before: table, current: table},
    sentence: '只要「x」，就「y」。', meaning: 'y'});
}
const tiny = claim();
const start = text => begin(text, '怀疑', '查', 2);
const pair = round => ['甲', '丙'].reduce((r, actor) => change(r, {type: 'endorse', actor}), round);
const pause = (round, actor) => change(round, {type: 'pause', actor});
const withdraw = round => ['甲', '丙'].reduce((r, actor) => change(r, {type: 'withdraw', actor}), round);
const execute = round => change(round, {type: 'execute'});
const reserve = rounds => handoff(rounds, {reserveWithdrawals: true});
const bytes = rounds => Buffer.byteLength(handoff(rounds));

function refused(rounds, status, reason) {
  const window = issueWindow(rounds);
  assert.equal(window.status, status);
  assert.match(window.reason, reason);
  assert.throws(() => issueReview(rounds), {message: window.reason});
}

test('按当前整包重新判定，仅生成表内成立、票数足够且无人暂缓的清单', () => {
  const first = start(tiny);
  refused([first], 'blocked', /席位/);
  refused([pair(start(claim([{...row, answer: false}])))], 'blocked', /不足以支持/);
  const last = pair(first);
  const waiting = pause(last, '乙');
  refused([waiting], 'blocked', /暂缓/);
  assert.throws(() => issueReview([waiting, last]), /上一轮/);
  assert.throws(() => issueReview([]), /为空/);
  const rounds = [first, last];
  const before = structuredClone(rounds);
  assert.equal(issueWindow(rounds).status, 'ready');
  const {round, text} = issueReview(rounds);
  assert.deepEqual(rounds, before);
  assert.deepEqual(round, execute(last));
  assert.equal(text, handoff([first, round]));
  const {history} = receive(text);
  assert.deepEqual(history, [first, round]);
  refused(history, 'issued', /已经生成/);
  rounds[1] = waiting;
  assert.throws(() => issueReview(rounds), /暂缓/);
});

// The original two-round failure used two large earlier drafts and a
// tiny final draft. Change only old labels and notes to set the byte gap.
function withSpace(spare, last = pair(start(tiny))) {
  const large = claim(Array.from({length: 128}, (_, i) => ({...row, id: 'r' + i})));
  const amend = (round, text) => change(round, {type: 'reconsider', text});
  const previous = amend(amend(start(large), large), JSON.stringify(last.versions[0].claim));
  let fill = maxBytes - spare - bytes([previous, last]);
  for (const {claim} of previous.versions.slice(0, 2)) {
    for (const table of [claim.bundle.before, claim.bundle.current]) {
      for (const item of table.rows) {
        const n = Math.min(499, Math.floor(fill / 4));
        item.label += '🌿'.repeat(n);
        fill -= n * 4;
      }
    }
  }
  previous.first.action += 'x'.repeat(fill);
  return [previous, last];
}

test('剩 180 字节时甲丙能撤票，旧包能生成，但乙不能暂缓并保留撤回和解除', () => {
  const rounds = withSpace(180);
  const [previous, last] = rounds;
  assert.equal(Buffer.byteLength(reserve(rounds)), maxBytes - 180);
  assert.equal(bytes([previous, withdraw(last)]), maxBytes - 180 + 108);
  // Construct the original v1 receipt without going through today's issuer.
  const done = execute(last);
  const old = JSON.stringify({schema: 'wen-review-v1', list: review(done).list, rounds: [previous, done]});
  assert.equal(Buffer.byteLength(old), maxBytes - 180 + 151);
  assert.throws(() => reserve([previous, pause(last, '乙')]), /file size/);
  assert.equal(review(last).ready, true);
  refused(rounds, 'no-room-to-pause', /暂缓/);
  assert.throws(() => reserve([previous, execute(last)]), /暂缓/);
  const {history} = receive(old);
  assert.deepEqual(history, [previous, done]);
  assert.throws(() => handoff(history), /暂缓/);
  assert.equal(issueWindow(history).status, 'issued');
});

test('剩 195 字节可选择生成或任一席单独暂缓，少一字节不放行', () => {
  const rounds = withSpace(195);
  const [previous, last] = rounds;
  assert.equal(issueWindow(rounds).status, 'ready');
  assert.equal(issueReview(rounds).text, reserve([previous, execute(last)]));
  for (const actor of ['甲', '乙', '丙']) {
    const waiting = pause(last, actor);
    reserve([previous, waiting]);
    const resumed = change(waiting, {type: 'resume', actor});
    assert.equal(review(resumed).ready, true);
    assert.equal(maxBytes - bytes([previous, resumed]), 108);
    refused([previous, resumed], 'no-room-to-issue', /1 MiB/);
    const released = change(withdraw(waiting), {type: 'resume', actor});
    assert.equal(bytes([previous, released]), maxBytes);
  }
  previous.first.action += 'x';
  refused(rounds, 'no-room-to-pause', /暂缓/);
});

test('同意序号从 1 改成 9 时记录等长，但撤回要为序号 10 多留一字节', () => {
  const [previous, last] = withSpace(195);
  last.events[1].seq = 9;
  assert.equal(bytes([previous, last]), maxBytes - 195);
  assert.throws(() => reserve([previous, pause(last, '甲')]), /file size/);
  assert.equal(issueWindow([previous, last]).status, 'no-room-to-pause');
});

test('清单更大时按含转义和多字节问句的实物判断生成余量', () => {
  const last = pair(start(claim([row], '🌿"'.repeat(50))));
  const extra = bytes([execute(last)]) - bytes([last]);
  const rounds = withSpace(extra, last);
  assert.equal(Buffer.byteLength(issueReview(rounds).text), maxBytes);
  rounds[0].first.action += 'x';
  reserve([rounds[0], pause(last, '乙')]);
  refused(rounds, 'no-room-to-issue', /1 MiB/);
});

test('本稿仍有效的同意用尽序号时，留足字节也无法撤回', () => {
  const last = pair(start(tiny));
  last.events[1].seq = Number.MAX_SAFE_INTEGER;
  assert.throws(() => reserve([last]), /序号/);
  const rounds = receive(handoff([last])).history;
  assert.throws(() => withdraw(rounds[0]), /序号/);
  refused(rounds, 'no-withdrawal', /序号/);
  const fresh = change(last, {type: 'reconsider', text: tiny});
  assert.equal(issueWindow([pair(fresh)]).status, 'ready');
  const withdrawn = pair(start(tiny));
  withdrawn.events.push({type: 'withdraw', version: 1, actor: '乙', seq: Number.MAX_SAFE_INTEGER});
  assert.equal(issueWindow([withdrawn]).status, 'ready');
});

test('乙暂缓再解除，甲丙仍足票。按已存记录，能否立即再暂缓且仍可撤票和解除', () => {
  // Stay in the same round. Each pause and resume adds 87 bytes in this fixture.
  for (const cycles of [1, 2]) {
    const limit = 195 + 87 * cycles;
    const [previous, first] = withSpace(limit);
    for (const extra of ['', 'x']) {
      const old = {...previous, first: {...previous.first, action: previous.first.action + extra}};
      let last = first;
      assert.equal(maxBytes - bytes([old, last]), limit - extra.length);
      for (let i = 0; i < cycles; i++) {
        assert.equal(issueWindow([old, last]).status, 'ready');
        const waiting = pause(last, '乙');
        reserve([old, waiting]);
        last = change(waiting, {type: 'resume', actor: '乙'});
        assert.deepEqual(review(last), review(first));
        assert.equal(maxBytes - bytes([old, last]), limit - extra.length - 87 * (i + 1));
      }
      if (extra) {
        assert.throws(() => reserve([old, pause(last, '乙')]), /file size/);
        refused([old, last], 'no-room-to-pause', /暂缓/);
        // Asking for a hint writes true in place of false, saving one byte once.
        assert.equal(last.versions.at(-1).hinted, false);
        last = change(last, {type: 'hint'});
        assert.equal(last.versions.at(-1).hinted, true);
        assert.deepEqual(review(last), review(first));
        assert.deepEqual(change(last, {type: 'hint'}), last);
      }
      const rounds = [old, last];
      assert.equal(maxBytes - bytes(rounds), 195);
      reserve([old, pause(last, '乙')]);
      const {text} = issueReview(rounds);
      assert.equal(Buffer.byteLength(text) - bytes(rounds), 151);
      assert.deepEqual(receive(text).history.at(-1), execute(last));
    }
  }
});
