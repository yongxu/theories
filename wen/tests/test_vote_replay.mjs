import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {fileURLToPath} from 'node:url';
import {parseClaimRecord} from '../web/claim_record.mjs';
import {evaluate} from '../web/reading.mjs';

test('showing only B’s present ballot loses a distinction after the old B vote is admitted', () => {
  const text = readFileSync(new URL('../web/revision-vote.json', import.meta.url), 'utf8');
  const {bundle} = parseClaimRecord(text);
  const report = evaluate(bundle);
  assert.equal(report.before.kind, 'rule');
  assert.deepEqual(report.current.witness, ['b_wait', 'a_wait']);
  assert.deepEqual(report.replay.filter(r => r.status === 'wrong').map(r => r.id), ['b_wait']);
  bundle.current.visible.push('old');
  assert.equal(evaluate(bundle).current.kind, 'rule');
});

test('recompute the page from VoteHandoff and isolate the effects of the ballot and the signature', () => {
  const cli = fileURLToPath(new URL('../bridges/replay_vote.mjs', import.meta.url));
  const run = spawnSync(process.execPath, ['--no-maglev', cli], {encoding: 'utf8'});
  assert.equal(run.status, 0, run.stderr);
  const {rows, signed, unsigned} = JSON.parse(run.stdout);
  assert.deepEqual(rows.map(r => r.id), ['a_wait', 'a_send', 'b_wait', 'b_send']);
  const released = [false, true, true, true];
  assert.deepEqual(rows.map(r => r.released), released);
  assert.deepEqual(rows.map(r => r.signed), released);
  assert.deepEqual(rows.map(r => r.unsigned), [false, false, false, false]);
  assert.equal(signed.before.kind, 'holds');
  assert.equal(signed.current.kind, 'refuted');
  assert.deepEqual(signed.current.counterexamples, ['b_wait']);
  assert.equal(signed.converse.kind, 'holds');
  assert.deepEqual(signed.converse.support, ['a_send', 'b_send']);
  // Removing the separate signature keeps three releases but no joint success.
  assert.equal(unsigned.current.kind, 'vacuous');
  assert.equal(unsigned.converse.kind, 'refuted');
  assert.deepEqual(unsigned.converse.counterexamples, ['a_send', 'b_send']);
});
