import test from 'node:test';
import assert from 'node:assert/strict';
import {buildForm,compare,edit,enact,oldReadings} from '../web/word_form.mjs';
import {comparePair,contextSource,report,sources,study} from '../web/word_study.mjs';

// Independent closed form. For the middle use, left-pad nonempty forms
// with their initial hall. Appending shifts this window one position.
const signature = (w,n,stage) => !w.length ? '-' : stage===0 ? String(w.at(-1)) :
  stage===1 ? w.join('').padStart(n,String(w[0])) : w.join('');

test('二至四格每张表、每种操作及所有成对替换，分别对照直接计算与补齐首项的表示',()=>{
  for (const n of [2,3,4]) for (const stage of [0,1,2]) {
    const lesson = study(n,stage);
    const {now,probes} = lesson, {states,learned,machine} = now;
    assert.equal(learned.classes.length,[3,2**n+1,2**(n+1)-1][stage]);
    assert.equal(probes.length,stage===0 ? 1 : n-1);
    assert.equal(now.names.classes.length,[4,6,7][stage]);
    for (const [i,w] of states.entries()) {
      const seq = stage === 2 ? [...w].reverse().join('') : signature(w,n,stage);
      const name = w.length ? ['末','首序','倒读'][stage] + seq.replaceAll('1','东').replaceAll('2','西') : '空表';
      assert.equal(now.labels[learned.of[i]],name);
      const expected = [[...w,1].slice(-n),[...w,2].slice(-n),[1],[2],[],w.slice(0,-1)];
      assert.deepEqual(machine.step[i].map(k=>states[k]),expected.slice(0,stage===2 ? 6 : 5));
      assert.deepEqual(machine.read[i],[w.at(-1)??0,w[0]??0].slice(0,stage ? 2 : 1));
      for (const [j,v] of states.entries()) {
        assert.equal(learned.of[i]===learned.of[j],signature(w,n,stage)===signature(v,n,stage));
        const test = compare(now,'state',i,j);
        if (test) {
          const [a,b] = enact(now,'state',i,j,test);
          assert.notEqual(a.value,b.value);
        }
      }
    }
    for (const [p,probe] of probes.entries()) {
      const [i,j] = probe.witness;
      if (lesson.old) assert.equal(lesson.old.learned.of[i],lesson.old.learned.of[j]);
      assert.notEqual(probe.values[i],probe.values[j]);
      for (const [k,q] of probes.entries()) if (p!==k) assert.equal(q.values[i],q.values[j]);
    }
    if (lesson.changes) assert.equal(lesson.changes.states.filter(x=>x.into.length>1).length,stage===1 ? 2 : 2**(n-1));
  }
});

test('原表事件的所有旧问题都同答，接一个动作就分开。删末项不恢复丢弃的前缀',()=>{
  const lesson = study(4,1), lab=lesson.now;
  assert.deepEqual(lab.states[18],[1,1,2,2]);
  assert.deepEqual(lab.states[20],[1,2,1,2]);
  const previous = oldReadings(lab.states[18],lab.states[20]);
  assert.equal(previous.length,4);
  assert.ok(previous.every(r=>r.values[0]===r.values[1]));
  const pair=comparePair(lesson,'state',18,20);
  assert.deepEqual(pair.test,{prefix:[],suffix:[0],question:1,left:1,right:2});
  assert.deepEqual(edit(pair.rows[0].end,5,4),[1,2,2]);
  assert.match(report(lesson,pair),/保留同容量的“只读末项”.*选出 3 道/);
  assert.match(contextSource(lesson,pair),/读首 \(追加东/);
  assert.equal(compare(lab,'state',1,3),null);
  assert.deepEqual(compare(buildForm(4,2),'state',1,3),{prefix:[],suffix:[5],question:0,left:0,right:1});
});

test('填东空起点同答，先追加西就分歧。旧简称仅在动作可互换时生成',()=>{
  const before = study(4,0), after = study(4,1);
  assert.equal(compare(before.now,'verb',0,2),null);
  const pair = comparePair(after,'verb',0,2);
  assert.deepEqual(pair.test,{prefix:[1],suffix:[],question:1,left:2,right:1});
  assert.match(pair.why,/空表/);
  assert.match(contextSource(after,pair),/读首 \(只填东 \(追加西 起点\)/);
  assert.match(sources(before).terms,/出 用 透 填东 /);
  assert.doesNotMatch(sources(after).terms,/出 用 透 填东 /);
  assert.match(sources(after).terms,/追加东后读首 .*:= \(读首 \(追加东 原\)\)/);
  assert.match(sources(after).checks,/核18追加东后读首/);
  assert.equal(after.now.learned.classes[3][0],4);
  assert.equal(study(4,2).now.learned.classes[3][0],3);
  assert.match(sources(after).terms,/四格双读首序东东西西/);
  assert.match(sources(study(4,2)).terms,/四格可删倒读西西东东/);
  assert.doesNotMatch(sources(study(4,2)).terms,/四格双读/);
});

test('上一轮只答是不是东，与这次空项可辨有别',()=>{
  const old=buildForm(4,0);
  assert.deepEqual([old.machine.read[0],old.machine.read[2]],[[0],[2]]);
  assert.throws(()=>buildForm(5,1));
  assert.throws(()=>buildForm(3,3));
});
