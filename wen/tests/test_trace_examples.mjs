import test from 'node:test';
import assert from 'node:assert/strict';
import {formExample,studioExample,runReaders,readForm} from '../web/trace_examples.mjs';
import {diagnose,extend,asSentence} from '../web/trace_distinction.mjs';
import {discover} from '../web/reason_discovery.mjs';
import {exchangeNote,traceNote} from '../web/trace_note.mjs';
import {assessClaim} from '../web/claim_logic.mjs';
import {resolveClaim} from '../web/claim_record.mjs';

test('先用同样的两份记录锁定交换，再把相同的输入交给两种实际程序', () => {
  const {claim,words} = formExample(), t = claim.bundle.current;
  const r = diagnose(t,words);
  assert.equal(r.tests.length,4);
  assert.deepEqual(r.candidates.map(x=>x.kind),['first','last']);
  assert.deepEqual(r.probe.word,['西馆','东馆','西馆','东馆']);
  assert.deepEqual(r.probe.votes,[{answer:false,witness:1},{answer:true,witness:0}]);
  const runs = runReaders(r.probe,r.candidates);
  assert.deepEqual(runs.map(x=>x.answer),[false,true]);
  for (const [i,run] of runs.entries()) {
    const next = run.sample, report = diagnose(next.claim.bundle.current,next.words);
    assert.deepEqual(report.candidates,[r.candidates[i]]);
    assert.deepEqual(run.results[i],{right:111,wrong:0,unknown:0,firstError:null});
    const wrong = run.results[1-i];
    assert.deepEqual([wrong.right,wrong.wrong,wrong.unknown],[50,61,0]);
    assert.notEqual(wrong.firstError.expected,readForm(wrong.firstError.word,run.mode));
    const bumped = extend(next.claim,next.words,report.candidates[0]);
    assert.equal(assessClaim(bumped.bundle.current,resolveClaim(bumped)).kind,'refuted');
    const {proposal,reverse,result} = asSentence(bumped,report.candidates[0]);
    assert.equal(reverse,Boolean(i));
    assert.equal(result.kind,'holds');
    assert.notEqual(proposal.sentence,claim.sentence);
    const note = traceNote(next,0,exchangeNote(t,r));
    assert.match(note,/form1.*第 1 和第 2 步/);
    assert.match(note,/与.*form2.*同读.*否/);
  }
  assert.equal(t.rows.length,2);
});

test('摸去语义、换掉两列的名称，试验不动。两种程序读同一个事件表却反向淘汰', () => {
  const sample = formExample(), t = sample.claim.bundle.current;
  const words = sample.words.map(w => w.map(v => v==='东馆'?'陌生词':'a'));
  const bare = {columns:[{id:'c'}],rows:t.rows.map((r,i)=>({id:'p'+i,values:{c:false},answer:r.answer}))};
  const {probe,candidates} = diagnose(bare,words);
  assert.equal(candidates.length,2);
  assert.equal(probe.at,0);
  assert.deepEqual(probe.votes.map(v=>v.answer),[false,true]);
  for (const answer of [false,true]) {
    const table = {...bare,rows:[...bare.rows,{id:'p2',values:{c:false},answer}]};
    assert.deepEqual(diagnose(table,[...words,probe.word]).candidates,[candidates[Number(answer)]]);
  }
});

test('牌子与推杆都能补九次，重现第十次才分开。推杆单独仍不足以判定结果', () => {
  const {claim,words} = studioExample(), t = claim.bundle.current;
  const r = diagnose(t,words);
  assert.equal(JSON.stringify(claim).includes('volume'),false);
  assert.deepEqual(r.pairs,[[0,8]]);
  assert.equal(r.tests.length,16);
  assert.deepEqual(r.candidates.map(c => c.a),['压下推杆','放下牌子']);
  assert.deepEqual(r.probe.votes,[{answer:false,witness:8},{answer:true,witness:0}]);
  for (const atom of r.candidates) {
    assert.equal(discover(extend(claim,words,atom).bundle.current).fits.length,6);
  }
  const later = studioExample(true), table = later.claim.bundle.current;
  const d = diagnose(table,later.words);
  assert.deepEqual(d.pairs,[[0,8],[1,9]]);
  assert.deepEqual(d.candidates,[r.candidates[0]]);
  assert.deepEqual(d.tests.find(v=>v.atom.a==='放下牌子' && v.atom.kind==='last').collision,[1,9]);
  assert.notDeepEqual(table.rows[9].values,t.rows[r.probe.row].values);
  const added = extend(later.claim,later.words,d.candidates[0]);
  assert.equal(discover(added.bundle.current).fits.length,3);
  assert.deepEqual(asSentence(added,d.candidates[0]).result.counterexamples,['take3','take4','take6','take8']);
});
