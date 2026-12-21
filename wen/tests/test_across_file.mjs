import test from 'node:test';
import assert from 'node:assert/strict';
import {mkdtempSync,rmSync,writeFileSync} from 'node:fs';
import {spawnSync} from 'node:child_process';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {acrossBook,readAcross} from '../web/across_file.mjs';
import {inquiry,startBook,worlds,addChallenge,addMethod,slotExample} from '../web/across_world.mjs';
import {compile} from '../web/letter_book.mjs';
import {buildForm} from '../web/word_form.mjs';

test('从原生正文的实际逐步定义重开，换译的顺序、不动和旧问句都保留',()=>{
  const source=startBook();
  for (const key of worlds.keys()) {
    const x=inquiry(source,key,[[1,0,2,0],[],[1,2],[2],[1,1]]);
    const text=acrossBook(x);
    const back=readAcross(text.replaceAll('\n','\r\n'));
    assert.deepEqual(back.map,x.map);
    assert.equal(acrossBook(back),text);
    assert.deepEqual(back.current.book,x.current.book);
    assert.deepEqual(back.results,x.results);
  }
  const bare=compile(buildForm(2,2),'两笔＝追加东，撤掉末项。');
  assert.deepEqual(readAcross(acrossBook(inquiry(bare,'卡盒'))).current.book,bare.book);
});

test('换动一行不能只靠原来的标题或证明继续',()=>{
  const raw=acrossBook(inquiry(startBook(),'三拍'));
  for (const bad of [raw+'\n',raw.replace('换用三拍','换用四拍'),raw.replace('译追加东','译退'),
    raw.replace('纸 : 笔稿','纸 : 新境'),raw.replace('破例甲','破例丙'),raw.slice(0,-9)]) {
    assert.notEqual(bad,raw);
    assert.throws(()=>readAcross(bad));
  }
});

const cli=process.env.WEN_M0;
test('整份交核。反例、另证、借证和像外分歧可调用。改掉书写方法本身也须查出',{skip:!cli},t=>{
  const dir=mkdtempSync(join(tmpdir(),'across-'));
  t.after(()=>rmSync(dir,{recursive:true,force:true}));
  function check(raw,item) {
    const f=join(dir,'test.wenz');
    writeFileSync(f,raw);
    const r=spawnSync(cli,['explain','--wenz',f,'--item',item,'--split','0','--render','zh','--json'],{encoding:'utf8'});
    if (r.error) throw r.error;
    return r;
  }
  const old=startBook();
  for (const [x,item] of [[addChallenge(inquiry(old,'三拍')),'核同用9'],[inquiry(old,'四拍'),'另证5'],
    [inquiry(old,'灯台'),'借律3'],[inquiry(old,'检修'),'随律3'],
    [addMethod(slotExample(),'三叠（甲）＝叠（甲），甲。'),'核造法2']]) {
    const raw=acrossBook(x);
    const ok=check(raw,item);
    assert.equal(ok.status,0,ok.stderr);
    assert.equal(JSON.parse(ok.stdout).wall_bits,0);
  }
  const lone=compile(old.lab,'叠（甲）＝甲，甲。');
  const raw=acrossBook(inquiry(lone,'三拍'));
  const bad=raw.replace('(笔参甲 (笔参甲 纸))','(笔参甲 纸)');
  assert.notEqual(bad,raw);
  const wrong=check(bad,'核通叠');
  assert.equal(wrong.status,1);
  assert.match(wrong.stderr,/核逐笔叠.*TypeMismatch/u);
});
