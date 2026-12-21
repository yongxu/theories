import test from 'node:test';
import assert from 'node:assert/strict';
import {buildForm} from '../web/word_form.mjs';
import {compile} from '../web/letter_book.mjs';
import {inquiry,startBook,starter,worlds,addChallenge,addMethod,record,slotExample,powers} from '../web/across_world.mjs';
const old=startBook();

test('五问都同答，另有一条能打破整套迁移的旧律。反例可回到原稿继续问',()=>{
  const triple=inquiry(old,'三拍'),quad=inquiry(old,'四拍');
  assert.equal(triple.results.length,5);
  assert.ok(triple.results.every(r=>r.same && !r.borrowed));
  assert.deepEqual(triple.results[2].rows,[[1,1],[2,2],[0,0]]);
  assert.equal(triple.link.ok,false);
  assert.equal(triple.laws.ok,false);
  const added=addChallenge(triple);
  const j=added.results.at(-1);
  assert.equal(j.i,6);
  assert.equal(j.old,true);
  assert.equal(j.same,false);
  assert.deepEqual(j.rows[0],[1,2]);
  assert.throws(()=>addChallenge(added),/已在/);
  assert.equal(old.book.claims.length,5);
  assert.deepEqual(quad.results.map(r=>r.same),[true,true,false,false,true]);
  assert.deepEqual(quad.results[2].rows[0],[0,1]);
});

test('逐步相随的旧律可覆盖全部灯态，也可能遗漏一个可作为起点的检修位',()=>{
  const normal=inquiry(old,'灯台'),locked=inquiry(old,'检修');
  assert.deepEqual(normal.laws,{ok:true,count:32});
  assert.ok(normal.results.every(r=>r.same && r.borrowed));
  assert.ok(locked.link.ok && !locked.link.onto);
  assert.deepEqual(locked.results[2].rows,[[1,1],[1,1],[1,1],[3,1]]);
  assert.equal(locked.results[2].diff,3);
  assert.equal(locked.results[2].follows,true);
  assert.equal(locked.results[2].borrowed,false);
  const map=structuredClone(locked.map);
  map[2]=[0];
  const alternate=inquiry(old,'检修',map);
  assert.equal(alternate.results[2].same,true);
  assert.match(record(alternate),/只填东 → 点金灯/u);
  assert.match(record(alternate),/默认把追加/u);
});

test('卡盒的只填译成两步，且状态边界不同于循环。可明确给空译，不替缺列猜测',()=>{
  const card=inquiry(old,'卡盒');
  assert.deepEqual(card.results[2].right,[2,0]);
  assert.deepEqual(card.results[2].rows,Array(4).fill([3,1]));
  const nothing=inquiry(old,'卡盒',Array.from({length:5},()=>[]));
  assert.ok(nothing.results.every(r=>r.same));
  assert.match(record(nothing),/追加东 → 不动/);
  for (const bad of [[],[,[],[],[],[]],[[0],[0],[1],[0],[-1]],[[0],[0],[1],[0],[0,0,0,0,0]]]) {
    assert.throws(()=>inquiry(old,'卡盒',bad));
  }
});

test('旧串全部保律，仍可有新填法破例。再以造字法为输入',()=>{
  const x=slotExample();
  assert.ok(x.link.onto && x.laws.ok);
  const slot=x.slots[0];
  assert.ok(slot.old.ok && slot.translated.ok);
  assert.deepEqual(slot.local,{ok:false,path:[0],start:0,once:1,repeated:2});
  const b=addMethod(x,'三叠（甲）＝叠（甲），甲。');
  assert.deepEqual(powers(b.current).map(p=>p.n),[4,9,8,27]);
  for(const s of ['收（甲）＝甲，清空。','甲＝清空。','乙（甲）＝不动。','叠（甲）＝甲。','重（甲）＝甲。\n轻（甲）＝甲。']) assert.throws(()=>addMethod(x,s));
});

test('九种源表、五个去处。每格按原笔稿逐笔翻译并从头核对，借证不能超过覆盖范围',()=>{
  for (const n of [2,3,4]) for (const stage of [0,1,2]) for (const [key,world] of worlds) {
    const c=compile(buildForm(n,stage),starter), x=inquiry(c,key);
    for (const [k,r] of x.results.entries()) {
      const {a,b}=c.judgments[k];
      for(const [s,row] of r.rows.entries()) {
        const direct = d=>d.path.reduce((t,i)=>world.defaults[i].reduce((u,j)=>world.step[u][j],t),s);
        assert.deepEqual(row,[direct(a),direct(b)]);
        if (r.borrowed || r.follows && x.link.map.includes(s)) assert.equal(row[0],row[1]);
      }
    }
    if (!x.laws.ok) {
      const {left,right,start}=x.laws;
      const run=(table,path,s)=>path.reduce((t,a)=>table[t][a],s);
      for (const s of x.src.keys()) assert.equal(run(x.src,left.path,s),run(x.src,right.path,s));
      assert.notEqual(run(x.dest,left.path,start),run(x.dest,right.path,start));
    }
  }
});
