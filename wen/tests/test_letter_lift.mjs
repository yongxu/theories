import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {mkdtempSync,rmSync,writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import test from 'node:test';
import {compile} from '../web/letter_book.mjs';
import {nativeBook,readNative,secondBook} from '../web/letter_file.mjs';
import {liftLaw} from '../web/letter_lift.mjs';
import {buildForm} from '../web/word_form.mjs';

const lab = buildForm(4,1);
const defs = `叠（甲）＝甲，甲。
四东＝叠（叠（追加东））。
夹（甲）＝追加西，甲，追加东。
八（甲）＝叠（叠（叠（甲）））。`;
const current = compile(lab,`${defs}
四东 和 只填东 同用吗？
叠（四东） 和 叠（只填东） 同用吗？
夹（叠（四东）） 和 夹（叠（只填东）） 同用吗？
八（四东） 和 八（只填东） 同用吗？`);

test('每次填槽都用上前律。前后有动作时，在正确的输入上接用',()=>{
  assert.equal(liftLaw(current,1),null);
  const twice = liftLaw(current,2);
  assert.equal(twice.from,1);
  assert.equal(twice.operator,'叠');
  assert.match(twice.source,/同传.*\n.*同映.*\n.*\(核同用1 原\).*\n.*\(核同用1 \(待比乙1 原\)\)/u);
  const wrapped = liftLaw(current,3);
  assert.equal(wrapped.from,2);
  assert.equal(wrapped.operator,'夹');
  assert.match(wrapped.source,/同映 .*词态 追加东 .*\n.*\(核同用2 \(追加西 原\)\)/u);
  const eight = liftLaw(current,4);
  assert.equal(eight.source.match(/核同用1 /gu).length,8);
  const file = nativeBook(current);
  for (const {source} of [twice,wrapped,eight]) {
    assert.ok(file.includes(source));
    assert.doesNotMatch(source,/析 |四格双读/u);
  }
  assert.equal(nativeBook(readNative(file)),file);
});

test('只取前面已证的原配对。顺序、字名、槽数或长度不合便退回逐态',()=>{
  const other = compile(lab,`${defs}
重（甲）＝叠（甲）。
略（甲）＝不动。
合（甲，乙）＝甲，乙。
九（甲）＝八（甲），甲。
叠（四东）≡叠（只填东）？
四东≡只填东？
叠（只填东）≡叠（四东）？
叠（四东）≡重（只填东）？
叠（叠（叠（追加东）））≡叠（只填东）？
略（四东）≡略（只填东）？
合（四东，清空）≡合（只填东，清空）？
九（四东）≡九（只填东）？`);
  other.judgments.forEach(({test},k)=>{
    assert.equal(test,null);
    assert.equal(liftLaw(other,k+1),null);
  });
  const masked = compile(lab,'抹（甲）＝甲，清空。\n追加东≡只填东？\n抹（追加东）≡抹（只填东）？');
  assert.ok(masked.judgments[0].test);
  assert.equal(masked.judgments[1].test,null);
  assert.equal(liftLaw(masked,2),null);
  assert.match(nativeBook(masked),/核同用2 .*\n  \(析 原/u);
});

const cli = process.env.WEN_M0;
test('核接受跨篇接用。第二次填槽仍交给原输入，核拒绝这条推导',{skip:!cli},t=>{
  const dir = mkdtempSync(join(tmpdir(),'letter-lift-'));
  t.after(()=>rmSync(dir,{recursive:true,force:true}));
  const body = join(dir,'body.wenz'), check = join(dir,'check.wenz');
  writeFileSync(check,secondBook(current));
  function verify(text) {
    writeFileSync(body,text);
    const run = spawnSync(cli,['explain','--wenz',body,'--wenz',check,
      '--item','接用4','--render','zh','--json'],{encoding:'utf8'});
    if (run.error) throw run.error;
    return run;
  }
  const file = nativeBook(current);
  const ok = verify(file);
  assert.equal(ok.status,0,ok.stderr);
  assert.equal(JSON.parse(ok.stdout).wall_bits,0);
  const wrong = verify(file.replace('(核同用1 (待比乙1 原))','(核同用1 原)'));
  assert.equal(wrong.status,1);
  assert.match(wrong.stderr,/核同用2.*TypeMismatch/u);
});
