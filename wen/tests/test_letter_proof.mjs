import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {mkdtempSync,rmSync,writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import test from 'node:test';
import {proofLines} from '../web/letter_proof.mjs';
import {compareWords} from '../web/word_actions.mjs';
import {sources,study,term} from '../web/word_study.mjs';

const lesson = study(4,1), lab = lesson.now;
const compare = (a,b) => compareWords(lab.machine,lab.learned,a,b);
const add = s => `(追加东 ${s})`, twice = s => `(双东 ${s})`, only = s => `(只填东 ${s})`;
const four = s => twice(twice(s));
const same = compare([0,0,0,0],[2]);
const different = compare([0],[0,0]);

test('同用是一条对任意词态的律，每个构造子都要交代',()=>{
  assert.equal(same,null);
  const proof = proofLines(lab,1,four,only,same);
  assert.match(proof,/^\(出 律 藏 核同用1 \(理\) \(\[原 : 词态\]\) : \(\(@ 同 1\) 词态 \(双东 \(双东 原\)\) \(只填东 原\)\)/u);
  assert.equal(proof.match(/出 律/gu).length,1);
  assert.deepEqual([...proof.matchAll(/\[(\S+) \(\) =>/gu)].map(m=>m[1]),lab.labels.map((_,id)=>term(lab,id)));
});

test('异答保留两式，在同一前后文实走，不能只用学出的编号',()=>{
  assert.deepEqual(different,{prefix:[1],suffix:[0,0],question:1,left:2,right:1});
  const [a,b] = proofLines(lab,2,add,twice,different).split('\n');
  assert.ok(a.includes('核异答甲2 (理) () : ((@ 同 1) 读值 (读首 (追加东 (追加东 (追加东 (追加西 起点))))) 西)'));
  assert.ok(b.includes('核异答乙2 (理) () : ((@ 同 1) 读值 (读首 (追加东 (追加东 (双东 (追加西 起点))))) 东)'));
  const empty = proofLines(lab,3,s=>s,add,compare([],[0]));
  assert.ok(empty.includes('读值 (读末 起点) 空项)'));
  assert.ok(empty.includes('读值 (读末 (追加东 起点)) 东)'));
  for (const edit of [{left:1},{left:3},{question:2},{prefix:[5]},{suffix:[-1]}]) {
    assert.throws(()=>proofLines(lab,2,add,twice,{...different,...edit}),/异答/u);
  }
  assert.throws(()=>proofLines(lab,0,add,add,null),/编号/u);
});

const cli = process.env.WEN_M0;
test('另一篇文能用同用律。只在空表同答的伪律和写反的读值都过不了核',{skip:!cli},t=>{
  const dir = mkdtempSync(join(tmpdir(),'letter-proof-'));
  t.after(()=>rmSync(dir,{recursive:true,force:true}));
  const body = join(dir,'body.wenz'), use = join(dir,'use.wenz');
  const terms = sources(lesson).terms.trimEnd().slice(0,-1);
  const definition = '(出 用 透 双东 (理) ([原 : 词态]) : 词态 := (追加东 (追加东 原)))';
  writeFileSync(use,`(子 接用
(出 律 藏 核接用 (理) ([后 : 词态]) : ((@ 同 1) 词态 ${four(add('后'))} ${only(add('后'))}) :=
  (核同用1 (追加东 后))))`);
  function check(proof,witness) {
    writeFileSync(body,[terms,definition,proof,witness,')'].join('\n'));
    const run = spawnSync(cli,['explain','--wenz',body,'--wenz',use,
      '--item','核接用','--split','0','--render','zh','--json'],{encoding:'utf8'});
    if (run.error) throw run.error;
    return run;
  }
  const proof = proofLines(lab,1,four,only,same);
  const witness = proofLines(lab,2,add,twice,different);
  const ok = check(proof,witness);
  assert.equal(ok.status,0,ok.stderr);
  assert.equal(JSON.parse(ok.stdout).wall_bits,0);
  const wrong = check(proofLines(lab,1,add,only,null),witness);
  assert.equal(wrong.status,1);
  assert.match(wrong.stderr,/核同用1.*TypeMismatch/u);
  const swapped = check(proof,proofLines(lab,2,twice,add,different));
  assert.equal(swapped.status,1);
  assert.match(swapped.stderr,/核异答甲2.*TypeMismatch/u);
});
