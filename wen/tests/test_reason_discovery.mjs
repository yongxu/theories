import test from 'node:test';
import assert from 'node:assert/strict';
import {discover, shared, suppose} from '../web/reason_discovery.mjs';
import {libraryClaim} from '../web/inquiry_plan.mjs';
import {audioClaim} from '../web/method_example.mjs';
import {valuesAt} from '../web/reason_evidence.mjs';

const source = () => libraryClaim().bundle.current;
const audio = stage => audioClaim(stage).bundle.current;
const vectors = r => r.fits.map(f => f.bits).sort((a,b) => a - b);

test('每加一次材料就重算，不把旧问法当作候选边界', () => {
  const lib = discover(source());
  assert.deepEqual([lib.fits.length, lib.fits[0].cost], [1, 4]);
  const counts = [0,1,2,3,4].map(stage => {
    const r = discover(audio(stage));
    return [r.kind, r.unrestricted, r.fits.length, r.shortest.length];
  });
  assert.deepEqual(counts, [
    ['fit', 16, 16, 2], ['fit', 1, 1, 1], ['conflict', 0, 0, 0],
    ['fit', 128, 6, 2], ['fit', 64, 3, 1],
  ]);
  assert.deepEqual(discover(audio(2)).conflict, ['take1', 'take9']);
  assert.deepEqual(vectors(discover(audio(4))).map(bits => bits & 255), [0,8,16]);
});

test('九次后用全体六种找下一问，两边都试，旧记录保持不变', () => {
  const table = audio(3), r = discover(table), original = structuredClone(r);
  assert.equal(r.probe.index, 5);
  assert.deepEqual(valuesAt(r.ids, r.probe.index), audio(4).rows.at(-1).values);
  for (const answer of [true,false]) {
    const trial = suppose(r, answer), changed = audio(4);
    changed.rows.at(-1).answer = answer;
    assert.equal(trial.fits.length, 3);
    assert.equal(trial.unrestricted, 64);
    assert.deepEqual(trial, {...discover(changed), assumption:{index:5, answer}});
    assert.throws(() => suppose(trial, !answer));
    assert.ok(trial.probe);
  }
  assert.deepEqual(r, original);
  assert.deepEqual(table, audio(3));
  assert.equal(discover(audio(3), 5).probe.index, 4);
  assert.equal(discover(audio(4), 5).probe, null);
  assert.equal(discover(audio(4)).probe.index, 3);
  assert.throws(() => suppose(discover(audio(2)), true));
});

test('缺答、同读异答、写不下是三个不同的停处', () => {
  const table = audio(2);
  table.rows[1].answer = null;
  table.rows[2].values.track = null;
  assert.deepEqual(discover(table).ignored, ['take2', 'take3']);
  assert.equal(discover(table).kind, 'conflict');
  for (const row of table.rows) row.answer = null;
  assert.equal(discover(table).kind, 'empty');
  assert.equal(discover(table).unrestricted, 256);
  const tooSmall = discover(audio(1), 3);
  assert.equal(tooSmall.kind, 'limit');
  assert.equal(tooSmall.unrestricted, 1);
  assert.equal(tooSmall.probe, null);
  for (const bad of [0,7,1.2]) assert.throws(() => discover(table, bad));
});

test('只认完整覆盖的同答段。缺一个否，即使重复其他记录凑足行数也不能借用', () => {
  const target = audio(3), origin = source();
  assert.deepEqual(shared(origin, target), [{mapping: [1,0,2], fixed: [null,null,null,true],
    outside: {index:7, expected:true, observed:false}}]);
  assert.deepEqual(shared(origin, audio(2)), []);
  assert.deepEqual(shared(origin, audio(0)), []);
  assert.deepEqual(shared(audio(2), audio(1)), []);
  for (const table of [origin, target]) {
    const copy = structuredClone(table), i = copy.rows.findIndex(row => !row.answer);
    copy.rows[i] = {...copy.rows[0], id:'repeat'};
    assert.deepEqual(table === target ? shared(origin, copy) : shared(copy, target), []);
  }
  assert.equal(shared(origin, audio(1))[0].outside, null);
});

test('删去词义、交换次序、重复观察，不改变可分辨的真假函数', () => {
  const t = audio(3);
  const hidden = {columns: t.columns.map((_,j) => ({id:'k'+j})), rows: t.rows.map(({values,answer},i) =>
    ({id:'p'+i, answer, values:Object.fromEntries(t.columns.map((c,j) => ['k'+j,values[c.id]]))})).reverse()};
  hidden.rows.push({...hidden.rows[0], id:'dup'});
  assert.deepEqual(vectors(discover(hidden)), vectors(discover(t)));
  assert.deepEqual(shared(source(), hidden), shared(source(), t));
  hidden.columns.reverse();
  assert.deepEqual(shared(source(),hidden)[0].mapping, [2,3,1]);
  assert.deepEqual(valuesAt(discover(hidden).ids, discover(hidden).probe.index),
    {k0:true, k1:false, k2:true, k3:false});
});

test('除了分歧，还可检验全体同答的未见组合，反答会推翻整个范围', () => {
  const r = discover(audio(4)), checks = r.unanimous;
  assert.deepEqual(checks.map(c => c.index), [0,1,2,6]);
  for (const {index, prediction} of checks) {
    assert.equal(prediction, false);
    const opposite = suppose(r, !prediction, index);
    assert.equal(opposite.kind, 'limit');
    assert.equal(opposite.unrestricted, 32);
    assert.deepEqual(vectors(suppose(r, prediction, index)), vectors(r));
  }
  assert.equal(discover(audio(4), 5).unanimous.length, 6);
  assert.equal(discover(audio(1)).unanimous.length, 0);
  assert.throws(() => suppose(r, false, 5));
  assert.throws(() => suppose(r, true, 16));
});

test('缺项行即使对每种补法都构成反例，也不能凭其余行声称两表共同同答', () => {
  const table = {columns:[{id:'x'}], rows:[
    {id:'a',values:{x:true},answer:false}, {id:'b',values:{x:false},answer:false}]};
  const incomplete = {...table, rows:[...table.rows,{id:'c',values:{x:null},answer:true}]};
  assert.deepEqual(discover(incomplete).ignored,['c']);
  assert.deepEqual(shared(table, incomplete),[]);
  assert.deepEqual(shared(incomplete, table),[]);
});
