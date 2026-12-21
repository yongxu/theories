import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {mkdtempSync,rmSync,writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import test from 'node:test';
import {foldLines} from '../web/across_fold.mjs';
import {compile} from '../web/letter_book.mjs';
import {nativeBook} from '../web/letter_file.mjs';
import {buildForm} from '../web/word_form.mjs';
import {term} from '../web/word_study.mjs';
import {actions} from '../web/word_wenz.mjs';

test('只按底稿的动作表归纳，不枚举词态或指定新境',()=>{
  const five = foldLines(buildForm(4,1));
  assert.equal(five,foldLines(buildForm(2,0)));
  assert.doesNotMatch(five,/撤掉末项|\(析 |\(子 /u);
  assert.match(five,/\(@ 笔稿归 1\).*\n[\s\S]*\(@ 笔稿归 零\)/u);
  assert.match(foldLines(buildForm(4,2)),/\(保撤掉末项 \(照行 前稿 原\)\)/u);
  for (const count of [4,7]) assert.throws(()=>foldLines({actions:Array(count)}),RangeError);
});

const cli = process.env.WEN_M0;
function checker(t,lab,word) {
  const dir = mkdtempSync(join(tmpdir(),'across-fold-'));
  t.after(()=>rmSync(dir,{recursive:true,force:true}));
  const book = join(dir,'book.wenz'), next = join(dir,'next.wenz');
  writeFileSync(book,nativeBook(compile(lab,word)));
  return (source,item)=>{
    writeFileSync(next,`(子 接稿\n${source}\n)\n`);
    const run = spawnSync(cli,['explain','--wenz',book,'--wenz',next,'--item',item,
      '--render','zh','--json'],{encoding:'utf8'});
    if (run.error) throw run.error;
    return run;
  };
}

// Count strokes since 清空, including a deletion. This reading can differ
// even when 照行 returns to the same state, so it needs no transport proof.
for (const stage of [1,2]) {
  const lab = buildForm(4,stage);
  test(`随行在数上重读${lab.actions.length}种笔画。保步律错用起点则拒绝`,{skip:!cli},t=>{
    const check = checker(t,lab,stage === 1 ? '改道＝追加西，清空，追加东。' : '改道＝追加西，清空，追加东，撤掉末项。');
    const expected = stage === 1 ? '(数继 数零)' : '(数继 (数继 数零))';
    const count = '数继 数继 数继 数继 归零' + (stage === 2 ? ' 数继' : '');
    const source = [
      foldLines(lab),
      '(出 用 透 归零 (理) ([_ : 数]) : 数 := 数零)',
      '(出 律 藏 核改道 (理) ([初 : 数]) :',
      `  ((@ 同 1) 数 (随行 数 ${count} 稿改道 初) ${expected}) := ((@ 同反 1) 数 ${expected}))`,
    ].join('\n');
    const ok = check(source,'核改道');
    assert.equal(ok.status,0,ok.stderr);
    assert.equal(JSON.parse(ok.stdout).wall_bits,0);
    const last = actions[lab.actions.length-1];
    const wrong = check(source.replace(`(保${last} (照行 前稿 原))`,`(保${last} 原)`),'核改道');
    assert.equal(wrong.status,1);
    assert.match(wrong.stderr,/逐笔相随.*TypeMismatch/u);
  });
}

test('五种动作只看末项就能接续。逐笔相随把五条单步证明推到任意笔稿',{skip:!cli},t=>{
  const lab = buildForm(4,1);
  const check = checker(t,lab,'两东＝追加东，追加东。');
  const next = [foldLines(lab)];
  for (const [i,value] of ['东','西','东','西','空项'].entries()) {
    const a = actions[i];
    const goal = s=>`((@ 同 1) 读值 (读末 (${a} ${s})) ${value})`;
    next.push(`(出 用 透 记${a} (理) ([_ : 读值]) : 读值 := ${value})`,
      `(出 律 藏 核${a} (理) ([原 : 词态]) : ${goal('原')} :=`,
      `  (析 原 : (函 ([态 : 词态]) ${goal('态')})`,
      ...lab.labels.map((_,j)=>`    [${term(lab,j)} () => ((@ 同反 1) 读值 ${value})]`),
      '  ))');
  }
  const reads = '读值 记追加东 记追加西 记只填东 记只填西 记清空';
  next.push('(出 律 藏 末项相随 (理) ([稿 : 笔稿] [原 : 词态]) :',
    `  ((@ 同 1) 读值 (读末 (照行 稿 原)) (随行 ${reads} 稿 (读末 原))) :=`,
    `  (逐笔相随 ${reads} 读末 核追加东 核追加西 核只填东 核只填西 核清空 稿 原))`);
  const ok = check(next.join('\n'),'末项相随');
  assert.equal(ok.status,0,ok.stderr);
  assert.equal(JSON.parse(ok.stdout).wall_bits,0);
});
