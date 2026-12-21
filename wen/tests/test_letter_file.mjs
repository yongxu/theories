import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {mkdtempSync,rmSync,writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import test from 'node:test';
import {sources,study} from '../web/word_study.mjs';
import {nativeBook,readNative,secondBook} from '../web/letter_file.mjs';
import {compile,extend,ref,sample} from '../web/letter_book.mjs';
import {extract,fillWord,shortcut} from '../web/letter_moves.mjs';

function again(c) {
  const other=readNative(nativeBook(c));
  assert.deepEqual(other.book,c.book);
  assert.equal(secondBook(other),secondBook(c));
  return other;
}

test('九份旧词表都能继续写。两次只交原生稿，接手者可取出原定义和问题继续用',()=>{
  for (const n of [2,3,4]) for (const stage of [0,1,2]) {
    const before=sources(study(n,stage)).terms;
    const init=readNative(before);
    assert.equal(nativeBook(init),before);
    const first=again(extract(compile(init.lab,sample),'两东','两西','叠',false).next);
    const second=again(fillWord(first,'四东','叠',['两东']).next);
    const third=again(fillWord(second,'往复','叠',['四东']).next);
    assert.deepEqual(third.dictionary.get('往复').path,Array(8).fill(0));
    const last=again(extend(third,[],[{left:ref('叠',ref('四东')),right:ref('往复')}]));
    assert.equal(last.judgments.at(-1).test,null);
  }
});

test('读回依靠实际声明。基础表、未核的字、问题、笔稿与证明任一处变动均拒收',()=>{
  const current=extract(compile(study(4,1).now,sample),'两东','两西','叠',false).next;
  const text=nativeBook(current);
  assert.equal(nativeBook(readNative(text.replaceAll('\n','\r\n'))),text);
  for (const altered of [
    text.replace('四格双读','二格双读'), text.replace('笔追加东','笔追加西'),
    text.replace('待比甲1','待比乙1'), text.replace('核同用2','核同用1'),
    text.replace('(新字甲 (新字甲 原))','(新字甲 原)'),text+'\n; 未显示的字',
    text.slice(0,-5), secondBook(current), 'x'.repeat(500001),
  ]) {
    assert.notEqual(altered,text);
    assert.throws(()=>readNative(altered));
  }
});

const cli=process.env.WEN_M0;
test('正文与接手稿都交给原生核。在输出相同处换掉问句的一笔也应被查出', {skip:!cli},t=>{
  const dir=mkdtempSync(join(tmpdir(),'letter-file-'));
  t.after(()=>rmSync(dir,{recursive:true,force:true}));
  const file=join(dir,'book.wenz'), next=join(dir,'check.wenz');
  function check(c,other,item) {
    writeFileSync(file,nativeBook(c));writeFileSync(next,secondBook(other));
    const run=spawnSync(cli,['explain','--wenz',file,'--wenz',next,'--item',item,'--split','0','--render','zh','--json'],{encoding:'utf8'});
    if (run.error) throw run.error;
    return run;
  }
  const lab=study(4,0).now;
  const initial=compile(lab,'叠（甲）＝甲，甲。\n叠（追加东） ≡ 追加东？');
  const changed=compile(lab,'叠（甲）＝甲，甲。\n追加东 ≡ 追加东？');
  const ok=check(initial,initial,'接用1');
  assert.equal(ok.status,0,ok.stderr);
  const wrong=check(changed,initial,'接用1');
  assert.equal(wrong.status,1);
  assert.match(wrong.stderr,/核逐笔待比甲1.*TypeMismatch/u);
  const split=compile(study(4,1).now,sample);
  const nextWord=fillWord(extract(split,'两东','两西','叠',false).next,'满东','叠',['两东']).next;
  const law=again(shortcut(nextWord,'满东').next);
  const hand=check(law,law,'接异答甲1');
  assert.equal(hand.status,0,hand.stderr);
  const undo=compile(study(4,2).now,law.text);
  assert.equal(undo.judgments.at(-1).test.left,1);
  const revised=check(undo,undo,'接异答乙4');
  assert.equal(revised.status,0,revised.stderr);
  assert.notEqual(check(undo,law,'接异答甲1').status,0);
});
