import assert from 'node:assert/strict';
import test from 'node:test';
import {replayConsent} from '../web/revision_consent.mjs';

const proposal = {type: 'propose', version: 1, quorum: 2};
const endorse = (actor, seq = 1, version = 1) => ({type: 'endorse', actor, version, seq});
const withdraw = (actor, seq) => ({type: 'withdraw', actor, version: 1, seq});

// Each comparison goes through execution, including the identities on the receipt.
function checkExecution(history, expectedSeats, version = 1) {
  const {ready, active} = replayConsent(history);
  assert.deepEqual(active, expectedSeats);
  const enough = expectedSeats.length >= history[0].quorum;
  assert.equal(ready, enough);
  const execute = () => replayConsent([...history, {type: 'execute', version}]).executed;
  if (enough) assert.deepEqual(execute(), {version, actors: expectedSeats});
  else assert.throws(execute, /席位还不够/);
  return ready;
}

test('先有一票，续收同一张甲票，先前人数相同仍会给出相反结果', () => {
  const a = [proposal, endorse('甲')], b = [proposal, endorse('乙')];
  assert.equal(replayConsent(a).active.length, replayConsent(b).active.length);
  const next = endorse('甲', 2);
  checkExecution([...a, next], ['甲']);
  checkExecution([...b, next], ['甲', '乙']);
});

test('只清掉乙的标记会丢掉区别，同一张第 3 号票可能是重投，也可能是迟到', () => {
  const after = seq => [proposal, endorse('甲'), endorse('乙'), withdraw('乙', seq)];
  const fresh = after(2), late = after(4);
  assert.deepEqual(replayConsent(fresh).active, replayConsent(late).active);
  const withoutSeq = ({seq, ...rest}) => rest;
  assert.deepEqual(fresh.map(withoutSeq), late.map(withoutSeq));
  const next = endorse('乙', 3);
  checkExecution([...fresh, next], ['甲', '乙']);
  checkExecution([...late, next], ['甲']);
});

test('保留序号却删去版本，同一次改判后也分不清旧票与新票', () => {
  const revised = [proposal, {type: 'reconsider', version: 2}, endorse('甲', 1, 2)];
  const old = endorse('乙', 1, 1), current = endorse('乙', 1, 2);
  const withoutVersion = ({version, ...rest}) => rest;
  assert.deepEqual(withoutVersion(old), withoutVersion(current));
  checkExecution([...revised, old], ['甲'], 2);
  checkExecution([...revised, current], ['甲', '乙'], 2);
});

test('只改变一席的选择，别人恰差一票时这席才左右执行，撤回也没有额外否决权', () => {
  // Withdrawal is available by assumption. Hold all other votes fixed.
  const seats = ['甲', '乙', '丙'];
  for (const quorum of [1, 2, 3]) {
    for (let mask = 0; mask < 8; mask++) {
      const initial = seats.filter((_, i) => mask & (1 << i));
      const history = [{...proposal, quorum}, ...initial.map(actor => endorse(actor))];
      const silent = checkExecution(history, initial);
      for (const actor of seats) {
        const others = initial.filter(seat => seat !== actor);
        const together = seats.filter(seat => seat === actor || others.includes(seat));
        const yes = checkExecution([...history, endorse(actor, 2)], together);
        const out = checkExecution([...history, withdraw(actor, 2)], others);
        const oneShort = others.length === quorum - 1;
        assert.equal(yes !== silent, oneShort && !initial.includes(actor));
        assert.equal(out !== silent, oneShort && initial.includes(actor));
      }
    }
  }
});
