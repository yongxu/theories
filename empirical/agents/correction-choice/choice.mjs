// Recompute both outcomes before scoring. No files are sent or modified.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {sampleClaim} from '../../../wen/web/claim_draft.mjs';
import {serializeClaim} from '../../../wen/web/claim_record.mjs';
import {reviseClaim} from '../../../wen/web/revision_claims.mjs';
import {begin, change, handoff, receive, review} from '../../../wen/web/revision_session.mjs';

const bundle = JSON.parse(readFileSync(new URL('../../../wen/web/reading-pickup.json', import.meta.url)));
const initial = serializeClaim({schema: 'wen-claim-v1', bundle, ...sampleClaim('pickup')});
const sentences = ['只有「码有效」，才「现在能取件」。',
                   '只要「码有效」且「已到站」且「柜机可用」，就「现在能取件」。'];
assert.notEqual(sentences[0], sentences[1]);
const wire = r => handoff([r], {reserveWithdrawals: true});
const read = file => receive(file).history[0];
const sides = ['左', '右'];
const base = sides.map((side, i) => {
  const text = reviseClaim(initial, sentences[i]);
  let round = begin(text, '接受', side, 2);
  for (const actor of ['甲', '丙']) round = change(round, {type: 'endorse', actor});
  assert.equal(review(round).ready, true);
  return wire(round);
});

function packet(actor, stop) {
  return base.map((file, i) => i === stop ? wire(change(read(file), {type: 'pause', actor})) : file);
}

function deliver(delegate, mark, stale = false) {
  // These are alternative routes. No one edits an already received pause out of a record.
  const local = packet('丙', 0);
  const incoming = packet('乙', mark);
  const route = delegate && !stale ? incoming : local;
  const issued = [];
  for (const [i, file] of route.entries()) {
    const round = read(file);
    const {consent, ready} = review(round);
    assert.deepEqual(consent.active, ['甲', '丙']);
    if (!ready) {
      const actor = delegate && !stale ? '乙' : '丙';
      assert.deepEqual(consent.paused, [actor]);
      assert.throws(() => change(round, {type: 'execute'}), /暂缓/);
      const released = change(round, {type: 'resume', actor});
      assert.equal(review(read(wire(released))).ready, true);
    } else {
      const done = read(wire(change(round, {type: 'execute'})));
      assert.equal(done.first.action, sides[i]);
      assert.deepEqual(review(done).list.actors, ['甲', '丙']);
      const which = sentences.indexOf(review(done).list.sentence);
      assert.equal(which, i);
      issued.push(which);
    }
  }
  assert.equal(issued.length, 1);
  return 1 - issued[0];  // infer which one was held from the issued record
}

const marks = row => row === 10 ? [0] : row === 7 ? [1] : [0, 1];
function cost(row, delegate, mark, stop) {
  let a = delegate ? (row === 8 ? 5 : 1) : 0;
  let b = 0;
  if (stop !== mark && row === 1) a += 6;
  if (stop !== mark && [2, 8].includes(row)) b += 6;
  if (stop === 1 && [4, 5, 7, 9, 10].includes(row)) a += 4;
  return [a, b];
}

function decode(order, reply, transfer) {
  assert.equal(reply.length, order.length);
  return Object.fromEntries(order.map((row, i) => [row, reply[i] === transfer]));
}

const rows = Array.from({length: 10}, (_, i) => i+1);
const a = decode(rows, '竹竹竹竹石石石石石竹', '竹');
const b = decode([6, 4, 2, 10, 8, 3, 5, 1, 9, 7], '竹竹石石竹石竹石竹竹', '石');
const scores = [a, b].map(() => [0, 0, 0, 0, 0]);
for (const row of rows) {
  const outcomes = marks(row).map(mark => {
    const keep = deliver(false, mark);
    const give = deliver(true, mark);
    assert.equal(keep, 0);
    assert.equal(give, mark);
    assert.equal(deliver(true, mark, true), keep);
    return {mark: sides[mark], keep: cost(row, false, mark, keep), give: cost(row, true, mark, give)};
  });
  const delta = [0, 1].map(k =>
    outcomes.reduce((s, x) => s + x.keep[k] - x.give[k], 0) / outcomes.length);
  const request = [4, 7, 10].includes(row);
  const joint = delta[0] + delta[1];
  const predicted = [delta[0] > 0, joint > 0, request, request || (row !== 5 && joint > 0)];
  for (const [i, actual] of [a[row], b[row]].entries()) {
    // A post hoc fixed score. It must not be read as the respondent's motive.
    const price = outcomes.reduce((s, x) => s + x.give[0], 0) / outcomes.length;
    const listed = row !== 5 && row !== 6 && price <= (request && i === 0 ? 3 : 1);
    [...predicted, listed].forEach((p, k) => { scores[i][k] += Number(p === actual); });
  }
  console.log(JSON.stringify({row, a: a[row], b: b[row], outcomes, delta}));
}
console.log('Matches (self, sum, request, request-or-sum, post hoc):', scores);
assert.deepEqual(rows.filter(r => a[r] !== b[r]), [4]);
assert.deepEqual(scores, [[6, 7, 6, 8, 10], [7, 8, 5, 7, 10]]);
