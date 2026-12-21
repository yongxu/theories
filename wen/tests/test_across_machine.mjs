import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {mkdtempSync,rmSync,writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import test from 'node:test';
import {foldLines} from '../web/across_fold.mjs';
import {machineLines} from '../web/across_machine.mjs';
import {compile} from '../web/letter_book.mjs';
import {nativeBook} from '../web/letter_file.mjs';
import {buildForm} from '../web/word_form.mjs';

const five = buildForm(2,1), six = buildForm(2,2);
// Clear and cycle through empty, east and west. A source form need only
// remember its last entry to predict this particular translation.
const cycle = [[0,1],[0,2],[0,0]];
const paths = [[0,1],[0,1,1],[0,1],[0,1,1],[0]];
const last = [0,1,2,2,1];

test('逐项保留新动作和译法。没有换境时仍可依次执行，也可一笔不做',()=>{
  const lines = machineLines(five,cycle,[[0,1,1,1],[],[],[],[]],null);
  assert.doesNotMatch(lines,/\(子 |换境|保追加东|相随|撤掉末项/u);
  assert.match(lines,/步1 .*\n[\s\S]*\[境2 \(\) => 境0\]/u);
  assert.match(lines,/译追加东 .* := \(步1 \(步1 \(步1 \(步0 初\)\)\)\)/u);
  assert.match(lines,/译追加西 .* := 初\)/u);
  assert.match(lines,/随行 新境 译追加东 译追加西 译只填东 译只填西 译清空 稿 初/u);
});

test('拒绝空缺、越界、非整数、缺行动作或不完整的换境',()=>{
  for (const bad of [[],Array(10).fill([0,0]),[Array(9).fill(0)],Array(1),
    [Array(2)],[[0,0],[1]],[[0,0],[0,2]],[[0,-1]],[[0,0.5]]]) {
    assert.throws(()=>machineLines(five,bad,paths,null),RangeError);
  }
  for (const bad of [paths.slice(1),Array(5),...[[0,0,0,0,0],[2],['1'],Array(1)].map(p=>[...paths.slice(0,4),p])]) {
    assert.throws(()=>machineLines(five,cycle,bad,null),/译法/u);
  }
  for (const bad of [last.slice(1),Array(5),[0,1,2,2,3],[0,1,2,2,'1']]) {
    assert.throws(()=>machineLines(five,cycle,paths,bad),/词态/u);
  }
});

const cli = process.env.WEN_M0;
function checker(t,lab,word) {
  const dir = mkdtempSync(join(tmpdir(),'across-machine-'));
  t.after(()=>rmSync(dir,{recursive:true,force:true}));
  const book = join(dir,'book.wenz'), file = join(dir,'machine.wenz');
  writeFileSync(book,nativeBook(compile(lab,word)));
  return (lines,item='相随')=>{
    writeFileSync(file,['(子 重读',foldLines(lab),lines,')'].join('\n'));
    const run = spawnSync(cli,['explain','--wenz',book,'--wenz',file,'--item',item,
      '--render','zh','--json'],{encoding:'utf8'});
    if (run.error) throw run.error;
    return run;
  };
}

test('双读译成末读。起点错、只在非空前文走错，原生核分别拒收',{skip:!cli},t=>{
  const check = checker(t,five,'东西＝追加东，追加西。');
  const text = machineLines(five,cycle,paths,last);
  const ok = check(text);
  assert.equal(ok.status,0,ok.stderr);
  const result = JSON.parse(ok.stdout);
  assert.equal(result.wall_bits,0);
  assert.equal(result.telescope_len,2);
  const wrong = check(text.replace('[境2 () => 境0]','[境2 () => 境1]'));
  assert.equal(wrong.status,1);
  assert.match(wrong.stderr,/保追加东.*TypeMismatch/u);
  // A constant map commutes with every empty translation, even at 境1.
  const moved = check(machineLines(five,[[],[]],five.actions.map(()=>[]),last.map(()=>1)));
  assert.equal(moved.status,1);
  assert.match(moved.stderr,/核换起点.*TypeMismatch/u);
});

test('可删时按长度换境。把撤末项译成清空后仍能重放分歧',{skip:!cli},t=>{
  const check = checker(t,six,'留一＝追加东，追加西，撤掉末项。');
  const counter = [[1,0,0],[2,0,0],[2,0,1]];
  const steps = [[0],[0],[1,0],[1,0],[1],[2]], lengths = [0,1,1,2,2,2,2];
  const ok = check(machineLines(six,counter,steps,lengths));
  assert.equal(ok.status,0,ok.stderr);
  const changed = [...steps.slice(0,5),[1]];
  const bad = check(machineLines(six,counter,changed,lengths));
  assert.equal(bad.status,1);
  assert.match(bad.stderr,/保撤掉末项.*TypeMismatch/u);
  const replay = check(machineLines(six,counter,changed,null) + `
(出 律 藏 核原行 (理) () : ((@ 同 1) 词态 (照行 稿留一 起点) (追加东 起点)) :=
  ((@ 同反 1) 词态 (追加东 起点)))
(出 律 藏 核译甲 (理) () : ((@ 同 1) 新境 (异行 稿留一 境0) 境0) := ((@ 同反 1) 新境 境0))
(出 律 藏 核译乙 (理) () : ((@ 同 1) 新境 (异行 (笔追加东 白纸) 境0) 境1) := ((@ 同反 1) 新境 境1))`,'核译乙');
  assert.equal(replay.status,0,replay.stderr);
});
