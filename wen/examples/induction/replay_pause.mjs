// node --no-maglev wen/examples/induction/replay_pause.mjs
// A finite model for a checker. A reader sees packets[row.packet] and, if a
// separate archive is available, the reply to the chosen check. Neither the
// actual row, its order, nor its facts are observations.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {recordOf, sampleClaim} from '../../web/claim_draft.mjs';
import {serializeClaim} from '../../web/claim_record.mjs';
import {inspectClaim, reviseClaim} from '../../web/revision_claims.mjs';
import {begin, change, handoff, issueReview, receive} from '../../web/revision_session.mjs';

// Same table, first judgment, revision, votes and notes as pickupHandoff in
// revision.mjs. Only the interleaving of saves A,B and pause/release P,R varies.
const table = JSON.parse(readFileSync(new URL('../../web/reading-pickup.json', import.meta.url), 'utf8'));
const pickup = serializeClaim(recordOf(table, sampleClaim('pickup')));
const kept = '只有「码有效」，才「现在能取件」。';
const note = (next, reason) => ({type: 'reflect', reflection: {
  reason, kept, next, reopen: '出现无码取件的情形。',
}});
const commands = {
  A: note('只要「码有效」且「柜机可用」，就「现在能取件」。', '柜机停用也可能有码。'),
  B: note('只要「码有效」且「已到站」且「柜机可用」，就「现在能取件」。', '柜机停用或包裹未到都可能有码。'),
  P: {type: 'pause', actor: '丙'},
  R: {type: 'resume', actor: '丙'},
};

function* interleave(left, right) {
  if (!left || !right) yield left + right;
  else {
    for (const tail of interleave(left.slice(1), right)) yield left[0] + tail;
    for (const tail of interleave(left, right.slice(1))) yield right[0] + tail;
  }
}

function replay(order) {
  let round = begin(pickup, '接受', '有码就去取件', 2);
  round = change(round, {type: 'reconsider', text: reviseClaim(pickup, kept)});
  for (const actor of ['甲', '乙']) round = change(round, {type: 'endorse', actor});
  const saved = {}, releases = [];
  for (const step of order) {
    round = change(round, commands[step]);
    saved[step] = handoff([round], {reserveWithdrawals: true});
    if (step === 'R') releases.push(saved.R);
  }
  return {saved, round, releases};
}

function noteCount(packet) {
  const draft = receive(packet).history[0].versions.at(-1);
  return draft.reflection ? 1 + (draft.earlierReflections?.length ?? 0) : 0;
}

function issue(round, expectedPauses) {
  const issued = issueReview([round]).text;
  assert.equal(JSON.parse(issued).schema, 'wen-review-v6');
  const pauses = receive(issued).history[0].events.filter(e => e.type === 'pause');
  assert.deepEqual(pauses.map(e => e.reflectionCount), expectedPauses);
  return issued;
}

function legacy(packet) {
  // Re-encode without the v6 pause count, as in test_revision_replacement.
  const {history} = receive(packet);
  delete history[0].events.find(e => e.type === 'pause').reflectionCount;
  const old = handoff(history);
  assert.equal(JSON.parse(old).schema, 'wen-review-v5');
  return old;
}

const early = replay('APB').saved.B, late = replay('ABP').saved.P;
assert.notEqual(early, late);
assert.equal(legacy(early), legacy(late));
const {history, text} = receive(early);
const {earlierReflections, reflection} = history[0].versions.at(-1);
assert.deepEqual(inspectClaim(reviseClaim(text, earlierReflections[0].next)).report.counterexamples, ['early']);
assert.equal(inspectClaim(reviseClaim(text, reflection.next)).report.kind, 'holds');

// B need not be present to issue the same list. In an issued *packet* that
// actually contains B it had to precede issuance, which closes this round.
const beforeB = issueReview([replay('APR').round]);
assert.throws(() => change(beforeB.round, commands.B), /清单已经生成/);
const packets = [], rows = [], snapshots = [];
for (const order of interleave('AB', 'PR')) {
  const {saved, round} = replay(order);
  const issued = issueReview([round]).text;
  assert.equal(JSON.parse(issued).schema, 'wen-review-v6');
  assert.deepEqual(JSON.parse(issued).list, JSON.parse(beforeB.text).list);
  assert.notEqual(issued, beforeB.text);
  if (!packets.includes(issued)) packets.push(issued);

  // Facts come from the run. The hypothetical extra checks use only ordinary
  // exports taken immediately after the named event, read through receive().
  const before = (x, y) => order.indexOf(x) < order.indexOf(y);
  const [final] = receive(issued).history;
  const facts = {
    pauseA: before('A', 'P'), pauseB: before('B', 'P'),
    resumeA: before('A', 'R'), resumeB: before('B', 'R'),
    issueB: round.versions.at(-1).reflection.next === commands.B.reflection.next,
  };
  const released = packet => receive(packet).history[0].events.some(e => e.type === 'resume');
  const checks = {A: released(saved.A), B: released(saved.B), resumeCount: noteCount(saved.R)};
  assert.equal(final.events.find(e => e.type === 'pause').reflectionCount, +facts.pauseA + facts.pauseB);
  assert.equal(checks.A, !facts.resumeA);
  assert.equal(checks.B, !facts.resumeB);
  assert.equal(checks.resumeCount, +facts.resumeA + facts.resumeB);
  assert.equal(final.versions.at(-1).reflection.next, commands.B.reflection.next);
  assert.ok(facts.issueB);
  rows.push({order, packet: packets.indexOf(issued), facts, checks});
  snapshots.push(saved);
}

assert.equal(new Set(packets.map(legacy)).size, 1);
assert.deepEqual(packets.map((_, i) => rows.filter(r => r.packet === i).map(r => r.order)), [
  ['ABPR'], ['APBR', 'APRB'], ['PABR', 'PARB', 'PRAB'],
]);
// Within each final-packet class even the entire intermediate export makes
// exactly the distinctions made by the indicated check, for these six runs.
for (const [i, x] of rows.entries()) {
  for (const [j, y] of rows.entries()) {
    if (x.packet !== y.packet) continue;
    for (const [step, key] of [['A', 'A'], ['B', 'B'], ['R', 'resumeCount']]) {
      assert.equal(snapshots[i][step] === snapshots[j][step], x.checks[key] === y.checks[key]);
    }
  }
}

// Four repetitions on one draft. In H_i only the i-th release precedes B.
// Q_j asks if A was still current at release j. Read each answer back from
// that intermediate export, without using the final packet or the index i.
const originals = [], endings = new Set();
for (let i = 0; i < 4; i++) {
  const segments = ['APBR', 'APBR', 'APBR', 'APBR'];
  segments[i] = 'APRB';
  const order = segments.join('');
  const {round, releases} = replay(order);
  endings.add(issue(round, [1, 3, 5, 7]));
  const atRelease = releases.map(packet => {
    const latest = receive(packet).history[0].versions.at(-1).reflection;
    return latest.next === commands.A.reflection.next;
  });
  assert.deepEqual(atRelease, segments.map((_, j) => i === j));
  originals.push({order, atRelease});
}
assert.equal(endings.size, 1);

// Two pauses, still on a single draft. Alternating A and B also across
// the segment boundary keeps all six saves distinct from their neighbors.
const segment = (notes, n) => 'P' + notes.slice(0, n) + 'R' + notes.slice(n);
const timeline = [], finalPackets = new Set(), releasePackets = [new Set(), new Set()];
for (let i = 0; i <= 3; i++) {
  for (let j = 0; j <= 3; j++) {
    const order = segment('ABA', i) + segment('BAB', j);
    const {round, releases} = replay(order);
    const issued = issue(round, [0, 3]);
    assert.equal(noteCount(issued), 6);
    finalPackets.add(issued);
    const counts = releases.map(noteCount);
    assert.deepEqual(counts, [i, 3 + j]);
    releases.forEach((packet, k) => releasePackets[k].add(packet));
    timeline.push({order, counts});
  }
}
assert.equal(finalPackets.size, 1);
// Even the full second release packet reveals no extra detail about the first.
assert.deepEqual(releasePackets.map(group => group.size), [4, 4]);
console.log(JSON.stringify({packets, rows, originals, timeline}));
