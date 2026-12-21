import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {mkdtempSync,rmSync,writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import test from 'node:test';
import {compile} from '../web/letter_book.mjs';
import {strokeChecks} from '../web/letter_check.mjs';
import {nativeBook,secondBook} from '../web/letter_file.mjs';
import {compareWords} from '../web/word_actions.mjs';
import {buildForm} from '../web/word_form.mjs';

const lab = buildForm(2,0);
const twice = '叠（甲）＝甲，甲。';
const book = `${twice}
十六（甲）＝叠（叠（叠（叠（甲））））。
长（纸，原，墨）＝十六（墨），十六（纸），十六（追加西），十六（原）。
满＝长（只填东，追加东，清空）。
续（甲）＝十六（甲），清空。
搁（甲）＝不动。
停＝不动。`;

test('逐笔核对保留空位和原纸。长稿分段，末段不满也要接上', () => {
  const current = compile(lab,book);
  const text = strokeChecks(current);
  assert.equal(text.match(/\(出 律 藏 核逐笔/gu).length,current.dictionary.size);
  assert.match(text,/核逐笔叠 .*\(书叠 笔位甲 纸\) \(笔位甲 \(笔位甲 纸\)\)/u);
  assert.match(text,/核逐笔搁 .*\(书搁 笔位甲 纸\) 纸\)/u);
  assert.match(text,/核逐笔停 .*笔稿 稿停 白纸\)/u);
  assert.match(text,/核逐笔续 .*\(逐笔段续2 笔位甲 \(逐笔段续1 笔位甲 纸\)\)/u);
  assert.match(text,/核逐笔满 .*稿满 \(逐笔段满4 \(逐笔段满3 \(逐笔段满2 \(逐笔段满1 白纸\)\)\)\)/u);
  assert.doesNotMatch(text,/\(子 |逐笔段十六/u);
  const path = current.dictionary.get('长').path;
  for (const bad of [-4,5,1.5,undefined]) {
    path[16] = bad;
    assert.throws(()=>strokeChecks(current),/编号/u);
  }
});

const cli = process.env.WEN_M0;
function native(t) {
  const dir = mkdtempSync(join(tmpdir(),'letter-check-'));
  t.after(()=>rmSync(dir,{recursive:true,force:true}));
  const source = join(dir,'body.wenz'), checks = join(dir,'check.wenz');
  return (body,proof,item)=>{
    writeFileSync(source,nativeBook(body));
    writeFileSync(checks,secondBook(proof));
    const run = spawnSync(cli,['explain','--wenz',source,'--wenz',checks,
      '--item',item,'--render','zh','--json'],{encoding:'utf8'});
    if (run.error) throw run.error;
    return run;
  };
}

test('带三个空位和填好后的六十四笔都能入核，错换第十七笔的空位就不行', {skip:!cli}, t => {
  const check = native(t);
  const current = compile(lab,book);
  for (const name of ['长','满']) assert.equal(current.dictionary.get(name).path.length,64);
  const ok = check(current,current,'核逐笔长');
  assert.equal(ok.status,0,ok.stderr);
  const result = JSON.parse(ok.stdout);
  assert.equal(result.wall_bits,0);
  assert.equal(result.telescope_len,4);
  const wrong = compile(lab,book);
  wrong.dictionary.get('长').path[16] = -2;
  const bad = check(current,wrong,'核逐笔长');
  assert.equal(bad.status,1);
  assert.match(bad.stderr,/核逐笔长.*TypeMismatch/u);
});

test('只定义叠，不举填法。把正文减成一笔重写，旧稿仍能发现', {skip:!cli}, t => {
  const check = native(t);
  const old = compile(lab,twice), now = compile(lab,'叠（甲）＝甲。');
  assert.equal(compareWords(lab.machine,lab.learned,[0,0],[0]),null);
  const ok = check(now,now,'核逐笔叠');
  assert.equal(ok.status,0,ok.stderr);
  const bad = check(now,old,'核逐笔叠');
  assert.equal(bad.status,1);
  assert.match(bad.stderr,/核逐笔叠.*TypeMismatch/u);
});
