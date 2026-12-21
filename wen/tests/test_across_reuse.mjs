import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {mkdtempSync,rmSync,writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import test from 'node:test';
import {foldLines} from '../web/across_fold.mjs';
import {machineLines} from '../web/across_machine.mjs';
import {transferLines,reuseLines} from '../web/across_reuse.mjs';
import {compile} from '../web/letter_book.mjs';
import {nativeBook} from '../web/letter_file.mjs';
import {buildForm} from '../web/word_form.mjs';

const current = compile(buildForm(2,0),'两东＝追加东，追加东。\n追加东≡追加西？\n两东≡只填东？');
const onto = [0,2,1];

test('沿换境只借已证的一问。缺一个原像也不能许给任意新境',()=>{
  const local = transferLines(current.lab,[0,null,1]);
  assert.match(local,/随稿 .*\[甲 : 笔稿\].*\[乙 : 笔稿\]/u);
  assert.match(local,/同映 1 1.*\(据 原\)/u);
  assert.doesNotMatch(local,/\(子 |借稿|析 |同反/u);
  const all = transferLines(current.lab,onto);
  assert.ok(all.startsWith(local+'\n'));
  assert.match(all,/借稿 .*\[初 : 新境\].*\(异行 乙 初\)/u);
  assert.deepEqual([...all.matchAll(/\(随稿 甲 乙 据 ([^)]+)\)/gu)].map(m=>m[1]),
    ['二格末读空表','二格末读末西','二格末读末东']);
  assert.match(reuseLines(current,2,onto),/借稿 稿待比甲2 稿待比乙2 核同用2 初/u);
  for (const i of [0,1,2.5,3]) assert.throws(()=>reuseLines(current,i,onto),/问句编号/u);
  for (const bad of [null,[],[0,-1],[0,,1],[0,3],[null,'1']]) {
    assert.throws(()=>transferLines(current.lab,bad),/原词态/u);
  }
});

// Swap the east and west IDs. The fourth state, when present, stays put
// under 追加东 but goes east under 只填东. No source state maps to it.
const target = [[2,1,2,0],[2,1,2,0],[2,1,2,0]];
const paths = [[0],[1],[2],[1],[3]];

const cli = process.env.WEN_M0;
function checker(t,states) {
  const dir = mkdtempSync(join(tmpdir(),'across-reuse-'));
  t.after(()=>rmSync(dir,{recursive:true,force:true}));
  const book = join(dir,'book.wenz'), next = join(dir,'next.wenz');
  writeFileSync(book,nativeBook(current));
  const machine = machineLines(current.lab,states,paths,[0,2,1]);
  return (proof,item='借律2')=>{
    writeFileSync(next,['(子 换名',foldLines(current.lab),machine,proof,')'].join('\n'));
    const run = spawnSync(cli,['explain','--wenz',book,'--wenz',next,
      '--item',item,'--render','zh','--json'],{encoding:'utf8'});
    if (run.error) throw run.error;
    return run;
  };
}

test('跨稿借律过核。只在起点用旧律或把常值动作的原像填反均拒绝',{skip:!cli},t=>{
  const check = checker(t,target);
  const proof = transferLines(current.lab,onto)+'\n'+reuseLines(current,2,onto);
  const ok = check(proof);
  assert.equal(ok.status,0,ok.stderr);
  assert.equal(JSON.parse(ok.stdout).wall_bits,0);
  const wrong = check(proof.replace('(据 原)','(据 起点)'));
  assert.equal(wrong.status,1);
  assert.match(wrong.stderr,/随稿.*TypeMismatch/u);
  const swapped = check(transferLines(current.lab,[0,1,2])+'\n'+reuseLines(current,2,onto));
  assert.equal(swapped.status,1);
  assert.match(swapped.stderr,/借稿.*TypeMismatch/u);
});

test('像内的随律和像外的异答能在同一篇稿中一起过核',{skip:!cli},t=>{
  const check = checker(t,[...target,[3,1,2,0]]);
  const local = transferLines(current.lab,[...onto,null])+'\n'+reuseLines(current,2,[...onto,null]);
  const result = check(`${local}
(出 律 藏 另甲 (理) () : ((@ 同 1) 新境 (异行 稿待比甲2 境3) 境3) := ((@ 同反 1) 新境 境3))
(出 律 藏 另乙 (理) () : ((@ 同 1) 新境 (异行 稿待比乙2 境3) 境2) := ((@ 同反 1) 新境 境2))`,'随律2');
  assert.equal(result.status,0,result.stderr);
  assert.equal(JSON.parse(result.stdout).wall_bits,0);
});
