import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {mkdtempSync,rmSync,writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import test from 'node:test';
import {shapeLines} from '../web/across_shape.mjs';
import {compile,sample} from '../web/letter_book.mjs';
import {nativeBook} from '../web/letter_file.mjs';
import {extract} from '../web/letter_moves.mjs';
import {buildForm} from '../web/word_form.mjs';

const lab = buildForm(2,0);
const current = extract(compile(lab,`三叠（甲）＝甲，甲，甲。
连（甲，乙）＝乙，甲。
${sample}`),'两东','两西','叠',false).next;
const lines = name=>shapeLines(current.dictionary.get(name));

test('从两例抽出的叠只需给一个动作。连收两个，先做第二个',()=>{
  const twice = lines('叠'), reverse = lines('连');
  assert.doesNotMatch(twice + reverse,/\(子 |追加东|追加西|再造连/u);
  assert.match(twice,/通叠 .*\[境 : \(型 零\)\] \[位甲 : \(箭 境 境\)\] \[原 : 境\].* := \(位甲 \(位甲 原\)\)/u);
  assert.match(twice,/\(通叠 \(箭 境 境\) 法 步\)/u);
  assert.match(reverse,/\(位甲 \(位乙 原\)\)/u);
  assert.match(reverse,/\(通连 词态 位甲 位乙 原\) \(新字连 位甲 位乙 原\)/u);
});

test('按展开后实际用到的空位判断。引用带来的固定动作与消失的空位也要指出',()=>{
  const defs = compile(lab,`东行＝追加东。
带东（甲）＝甲，东行。
搁（甲）＝不动。
漏（甲，乙）＝甲，搁（乙）。`).dictionary;
  assert.throws(()=>shapeLines(defs.get('东行')),/空位/u);
  assert.throws(()=>shapeLines(defs.get('带东')),/固定动作/u);
  assert.throws(()=>shapeLines(defs.get('搁')),/没用到.*甲/u);
  assert.throws(()=>shapeLines(defs.get('漏')),/没用到.*乙/u);
  const d = current.dictionary.get('叠');
  for (const change of [{name:'叠)'},{args:['原','原']},{args:['甲]']},{args:['甲','乙','丙','丁']},
    {path:[-2,-1]},{path:[-1.5,-1]},{path:Array(65).fill(-1)}]) {
    assert.throws(()=>shapeLines({...d,...change}));
  }
});

const cli = process.env.WEN_M0;
function checker(t,source) {
  const dir = mkdtempSync(join(tmpdir(),'across-shape-'));
  t.after(()=>rmSync(dir,{recursive:true,force:true}));
  const book = join(dir,'book.wenz'), next = join(dir,'next.wenz');
  writeFileSync(book,nativeBook(source));
  return (body,item)=>{
    writeFileSync(next,`(子 接稿\n${body}\n)\n`);
    const run = spawnSync(cli,['explain','--wenz',book,'--wenz',next,'--item',item,
      '--render','zh','--json'],{encoding:'utf8'});
    if (run.error) throw run.error;
    return run;
  };
}

test('另稿接用原字。把叠与三叠分别交给再造叠，同从数零起，得四和九',{skip:!cli},t=>{
  const check = checker(t,current);
  const count = (name,term,n)=>{
    const expected = '(数继 '.repeat(n) + '数零' + ')'.repeat(n);
    return `(出 律 藏 ${name} (理) () : ((@ 同 1) 数 ${term} ${expected}) := ((@ 同反 1) 数 ${expected}))`;
  };
  const text = [lines('叠'),lines('三叠'),lines('连'),
    '(出 律 藏 接叠 (理) ([原 : 词态]) : ((@ 同 1) 词态 (通叠 词态 追加东 原) (新字叠 追加东 原)) := (核通叠 追加东 原))',
    `(出 律 藏 两次用法 (理)
  ([境 : (型 零)] [法 : (箭 (箭 境 境) (箭 境 境))] [步 : (箭 境 境)] [原 : 境])
  : ((@ 同 1) 境 (再造叠 境 法 步 原) (法 (法 步) 原)) :=
  ((@ 同反 1) 境 (法 (法 步) 原)))`,
    '(出 用 透 归零 (理) ([_ : 数]) : 数 := 数零)',
    count('核顺序','(通连 数 数继 归零 (数继 数零))',1),
    count('核四','(再造叠 数 (通叠 数) 数继 数零)',4),
    count('核九','(再造叠 数 (通三叠 数) 数继 数零)',9),
  ].join('\n');
  const ok = check(text,'核九');
  assert.equal(ok.status,0,ok.stderr);
  assert.equal(JSON.parse(ok.stdout).wall_bits,0);
  const wrong = check(text.replace('(通三叠 数)','(通叠 数)'),'核九');
  assert.equal(wrong.status,1);
  assert.match(wrong.stderr,/核九.*TypeMismatch/u);
});

test('长有三空位六十四步，能和段长同稿。改第十七步就无法对回原字',{skip:!cli},t=>{
  const source = compile(lab,`叠（甲）＝甲，甲。
十六（甲）＝叠（叠（叠（叠（甲））））。
长（境，法，原）＝十六（原），十六（境），十六（法），十六（原）。
段长（步）＝十六（步），步。`);
  const check = checker(t,source);
  const d = source.dictionary.get('长');
  assert.equal(d.path.length,64);
  const proof = path=>[shapeLines({...d,path}),shapeLines(source.dictionary.get('段长'))].join('\n');
  const ok = check(proof(d.path),'核通长');
  assert.equal(ok.status,0,ok.stderr);
  const result = JSON.parse(ok.stdout);
  assert.equal(result.wall_bits,0);
  assert.equal(result.telescope_len,4);
  const wrong = check(proof(d.path.with(16,-2)),'核通长');
  assert.equal(wrong.status,1);
  assert.match(wrong.stderr,/核通长.*TypeMismatch/u);
});
