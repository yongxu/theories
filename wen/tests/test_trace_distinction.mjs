import assert from 'node:assert/strict';
import test from 'node:test';
import {diagnose,extend,asSentence} from '../web/trace_distinction.mjs';
import {eventText,parseEvents,traceNote,verdict} from '../web/trace_note.mjs';
import {formExample} from '../web/trace_examples.mjs';
import {serializeClaim,parseClaimRecord,resolveClaim} from '../web/claim_record.mjs';
import {formatClaim} from '../web/claim_parse.mjs';
import {readAtom} from '../web/trace_atoms.mjs';

const base = () => formExample().claim.bundle.current;

test('逐对分开旧冲突才足够。用按整行分组的独立判据核对所有十六种答法', () => {
  const t = base();
  const words = [['a','b'],['b','a'],['a','b','a'],['b','a','b']];
  for (let flags = 0; flags < 16; flags++) {
    t.rows = words.map((_,i) => ({id:'r'+i,values:{east:true,west:i>1},answer:Boolean(flags & (1<<i))}));
    const {pairs,tests,candidates} = diagnose(t,words);
    assert.equal(pairs.length,Number(t.rows[0].answer!==t.rows[1].answer)+Number(t.rows[2].answer!==t.rows[3].answer));
    for (const {atom} of tests) {
      const groups = new Map();
      const ok = t.rows.every((r,i) => {
        const key = [r.values.east,r.values.west,readAtom(atom,words[i])].join('|');
        if (groups.has(key)) return groups.get(key) === r.answer;
        groups.set(key,r.answer);
        return true;
      });
      assert.equal(candidates.includes(atom),ok);
    }
  }
});

test('事件完全一样才可断言只凭这些材料无解。一次交换不开，换两次却可以', () => {
  const t = base();
  const same = diagnose(t,[['甲'],['甲']]);
  assert.deepEqual(same.identical,[0,1]);
  assert.match(verdict(t,same),/再怎么/);
  const words = [...['xAxBxAxBx','xBxAxBxAx']].map(s => [...s]);
  const r = diagnose(t,words);
  assert.equal(r.candidates.length,2);
  assert.equal(r.identical,null);
  assert.equal(r.probe,null);
  assert.match(verdict(t,r),/相邻/);
  const changed = [...'xBAxxAxBx'];
  assert.deepEqual(r.candidates.map(c=>readAtom(c,changed)),[false,true]);
  const incomplete = diagnose(t,[['a'],['b']]);
  assert.equal(incomplete.tests.find(x=>x.atom.kind==='first').missing,0);
  assert.equal(incomplete.candidates.length,2);
  assert.equal(incomplete.probe,null);
  t.rows[0].answer = null;
  assert.throws(()=>diagnose(t,words),/补齐/);
});

test('行号不能错接，半角和全角截点以后的结果不得进入候选、正文或补列', () => {
  const {claim} = formExample(), t = claim.bundle.current;
  const words = parseEvents(t,'form2  核对 ｜ 拒绝\nform1 核对|通过');
  assert.deepEqual(words,[['核对'],['核对']]);
  assert.equal(diagnose(t,words).candidates.length,0);
  assert.doesNotMatch(traceNote({claim,words},-1,''),/拒绝|通过/);
  assert.deepEqual(parseEvents(t,eventText(t,[[],['甲']])),[[],['甲']]);
  for (const text of ['form1 a','form1 a\nform1 b','form1\nform2 ∅','form3 a\nform2 b','form1 a ∅\nform2 b']) {
    assert.throws(()=>parseEvents(t,text));
  }
  assert.throws(()=>extend(claim,words,{kind:'seen',a:'核对'}));
});

test('新列可被单句语法原样引用，转义与原文不同，旧列和可见范围保持原样', () => {
  const {claim} = formExample(), t = claim.bundle.current;
  t.columns[1].id = 'trace1';
  for (const row of t.rows) { row.values.trace1 = row.values.west; delete row.values.west; }
  t.visible = ['trace1'];
  const original = structuredClone(claim);
  const a = '「东」', b = '\\u300c东\\u300d';
  const words = [[a,b,b,a],[b,a,a,b]];
  const r = diagnose(t,words);
  for (const atom of r.candidates) {
    const added = extend(claim,words,atom), {current,before} = added.bundle;
    const col = current.columns.at(-1);
    assert.equal(col.id,'trace2');
    assert.doesNotMatch(col.label,/[「」]/u);
    assert.ok(col.label.includes('\\u300c东\\u300d') && col.label.includes('\\\\u300c东\\\\u300d'));
    assert.deepEqual(current.visible,t.visible);
    assert.deepEqual(before,t);
    assert.equal(added.sentence,claim.sentence);
    const wire = parseClaimRecord(serializeClaim(added));
    wire.sentence = formatClaim({mode:'if',conditions:[col.label],outcome:claim.meaning});
    assert.deepEqual(resolveClaim(wire).columns,[col.id]);
    const {proposal,result} = asSentence(added,atom);
    assert.equal(result.kind,'holds');
    assert.deepEqual(resolveClaim(parseClaimRecord(serializeClaim(proposal))).columns,[col.id]);
  }
  assert.deepEqual(claim,original);
});
