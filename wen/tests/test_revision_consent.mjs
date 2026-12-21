import assert from 'node:assert/strict';
import test from 'node:test';
import {replayConsent as replay} from '../web/revision_consent.mjs';

const proposal = {type: 'propose', version: 1, quorum: 2};
const endorse = (actor, seq = 1, version = 1) => ({type: 'endorse', actor, version, seq});
const withdraw = (actor, seq = 2) => ({type: 'withdraw', actor, version: 1, seq});
const revise = {type: 'reconsider', version: 2};
const execute = {type: 'execute', version: 1};

test('沉默保留旧票，撤回使它失效，重投才会重新生效', () => {
  const voted = [proposal, endorse('乙'), endorse('甲')];
  assert.deepEqual(replay(voted), {
    version: 1, quorum: 2, active: ['甲', '乙'], ready: true,
    ignored: new Set(), latest: {甲: 1, 乙: 1, 丙: 0}, executed: null,
  });
  const withdrawn = [...voted, withdraw('乙')];
  assert.equal(replay(withdrawn).ready, false);
  assert.throws(() => replay([...withdrawn, execute]), /席位还不够/);
  const repeated = [...withdrawn, endorse('乙'), withdraw('乙'), endorse('甲', 2)];
  assert.deepEqual(replay(repeated).active, ['甲']);
  assert.deepEqual(replay([...repeated, endorse('乙', 3), execute]).executed,
    {version: 1, actors: ['甲', '乙']});
});

test('首封旧票晚到也不能复活，旧撤回晚到也不取消新同意', () => {
  const late = [proposal, withdraw('乙'), endorse('甲'), endorse('乙')];
  assert.equal(replay(late).ready, false);
  assert.deepEqual(replay(late).ignored, new Set([3]));
  const fresh = [proposal, endorse('乙', 3), endorse('甲'), withdraw('乙')];
  assert.equal(replay(fresh).ready, true);
});

test('乙退出后甲丙仍可执行，门槛由提案指定，执行后不可追改', () => {
  const votes = [endorse('丙'), endorse('乙'), endorse('甲'), withdraw('乙')];
  const done = [proposal, ...votes, execute];
  const result = replay(done);
  assert.deepEqual(result.executed, {version: 1, actors: ['甲', '丙']});
  assert.equal(result.ready, false);
  for (const next of [withdraw('甲'), revise, execute]) {
    assert.throws(() => replay([...done, next]), /已生成/);
  }
  assert.equal(replay([{...proposal, quorum: 1}, endorse('丙')]).ready, true);
  assert.equal(replay([{...proposal, quorum: 3}, ...votes]).ready, false);
});

test('改判重置同意，上一版消息不得影响当前版', () => {
  const pending = [proposal, endorse('甲'), endorse('乙'), revise, endorse('丙', 9)];
  assert.deepEqual(replay(pending), {
    version: 2, quorum: 2, active: [], ready: false,
    ignored: new Set([4]), latest: {甲: 0, 乙: 0, 丙: 0}, executed: null,
  });
  const voted = [...pending, endorse('丙', 1, 2), endorse('甲', 1, 2), withdraw('甲')];
  assert.throws(() => replay([...voted, execute]), /当前版/);
  assert.deepEqual(replay([...voted, {...execute, version: 2}]).executed,
    {version: 2, actors: ['甲', '丙']});
});

test('冲突不可由乱序掩盖，非法事件不能变成授权', () => {
  const vote = endorse('甲');
  for (const extra of [[], [endorse('甲', 3)], [revise]]) {
    assert.throws(() => replay([proposal, vote, ...extra, withdraw('甲', 1)]), /冲突/);
  }
  for (const quorum of [0, 4, '1', true, 1.5]) {
    assert.throws(() => replay([{...proposal, quorum}]), /门槛/);
  }
  for (const events of [null, [], [vote], [{...proposal, version: 2}]]) {
    assert.throws(() => replay(events), /第一步/);
  }
  for (const bad of [null, proposal, {...revise, version: 3}, {...revise, version: 1},
    endorse('甲', 1, 2), endorse('丁'), endorse('甲', 0), endorse('甲', Number.MAX_SAFE_INTEGER + 1),
    {...vote, seq: '1'}, {...vote, version: '1'}, {...vote, type: 'approve'},
    {...vote, ready: true}, {...revise, quorum: 1}, {...execute, actors: ['甲', '乙']}]) {
    assert.throws(() => replay([proposal, bad]));
  }
});
