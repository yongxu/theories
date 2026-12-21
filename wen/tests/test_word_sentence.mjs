import test from 'node:test';
import assert from 'node:assert/strict';
import {buildForm} from '../web/word_form.mjs';
import {clarify,interpret,sentence,stillOpen,usageNote,usageSource} from '../web/word_sentence.mjs';

const lab = buildForm(4,1);
test('同一个字逐处留问，换末句时回到原话，不靠动作的整体分裂强改每一处',()=>{
  const r = interpret(lab,'填西馆，填东馆，读首项。');
  assert.equal(r.variants.length,4);
  assert.deepEqual(r.outcomes,[[1],[2,1]]);
  assert.equal(r.uses[0].pair,null);
  assert.deepEqual(r.uses[1].pair.map(v=>v.moves),[[1,0],[1,2]]);
  assert.ok(interpret(lab,sentence(r.steps,0)).uses.every(u=>!u.pair));
  assert.equal(clarify(r,1,true),'填西馆，只填东馆，读首项。');
  assert.deepEqual(interpret(lab,clarify(r,1,false)).outcomes[1],[2]);
  assert.deepEqual(interpret(lab,clarify(r,1,true)).outcomes[1],[1]);
  assert.match(usageNote({text:'填西 填东 读首',lab},r,lab),/第 2 步.*可能改答/);
  assert.equal((usageSource(r,lab).match(/出 律 藏 核读法/g)||[]).length,4);
});

test('先澄清一处，另一处可能不用再改。满表会改变同一句的敏感位置',()=>{
  const r = interpret(lab,'填西 填东 填东 读首');
  assert.deepEqual(r.uses.map(u=>Boolean(u.pair)),[false,true,true]);
  assert.ok(interpret(lab,clarify(r,2,true)).uses.every(u=>!u.pair));
  assert.ok(interpret(buildForm(2,1),'填西 填东 填东 读首').uses.every(u=>!u.pair));
  assert.throws(()=>clarify(r,4,true));
});

test('八处都保留。语法或用途不合时不自动略过一步',()=>{
  const many = interpret(lab,'填东，'.repeat(8)+'读首');
  assert.equal(many.variants.length,256);
  assert.ok(many.uses.every(u=>!u.pair));
  for (const s of ['填东，'.repeat(9)+'读末','填东，，读末','填北，读末','填东，读末，填西','填东，删末项，读末']) {
    assert.throws(()=>interpret(lab,s));
  }
  assert.throws(()=>interpret(buildForm(4,0),'读首项'));
  assert.equal(interpret(buildForm(4,2),'填东馆，删末项，读末').variants[0].value,0);
});

test('每处标出的分歧只换那一步，其余所有位置和最终问题都相同',()=>{
  for (const n of [2,3,4]) for (const end of ['读首','读末']) {
    const current = buildForm(n,2);
    for (const middle of ['填西','填东','清空','删末项','追加东','只填西']) {
      const r = interpret(current,['填东',middle,'填西','填东','删末项',end].join('，'));
      for (const {at,pair} of r.uses) {
        const changed = r.variants.some(a=>r.variants.some(b=>a.value!==b.value &&
          a.moves.every((move,j)=>j===at || move===b.moves[j])));
        assert.equal(!!pair,changed);
        if (pair) assert.deepEqual(pair[0].moves.map((a,j)=>a!==pair[1].moves[j]),r.steps.map((_,j)=>j===at));
      }
    }
  }
});

test('另写原稿的反例和改后判断。复读稿绑定容量与用途',()=>{
  const text = '填西馆，填东馆，读首项。';
  const r = interpret(lab,text), revised=interpret(lab,clarify(r,1,true));
  const note = usageNote({text,lab},revised,lab);
  assert.match(note,/追加西馆，追加东馆，读首项。  →  西馆/);
  assert.match(note,/按当前选择读作（四格双读）　填西馆，只填东馆，读首项。/);
  assert.match(usageSource(revised,lab),/起点 四格双读空表/);
});

test('本句能省的区别，接着删末项可能需要。只比较同一旧答的分支',()=>{
  const text = '填东馆，填东馆，读首项。';
  assert.equal(stillOpen(lab,interpret(lab,text)),null);
  const next = buildForm(4,2), parsed=interpret(next,text);
  const fork = stillOpen(next,parsed);
  assert.deepEqual(fork.test,{actions:[5],question:0,left:1,right:0});
  assert.equal(parsed.outcomes[1].length,1);
  assert.match(usageNote({text,lab:next},parsed,next),/接着用还有分歧/);
});
