import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {mkdtempSync,rmSync,writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import test from 'node:test';
import {printDefinition} from '../web/letter_native.mjs';
import {manuscript} from '../web/letter_script.mjs';
import {parseBook} from '../web/letter_text.mjs';
import {buildForm} from '../web/word_form.mjs';
import {sources,study} from '../web/word_study.mjs';

const {defs} = parseBook(`歇＝不动。
叠（纸）＝纸，纸。
续（原，甲）＝原，甲。
两东＝叠（追加东）。
四东＝叠（两东）。
折返＝续（叠（追加西），歇），撤掉末项。`);

test('只按当前动作造笔，保留空位、调用和不动', () => {
  const lab = buildForm(2,0);
  const text = manuscript(lab,defs.slice(0,-1));
  assert.doesNotMatch(text, /撤掉末项|\(子 |\(出 用 透 新字|核书叠/u);
  assert.match(text, /书歇 .* := 纸\)/u);
  assert.match(text, /书叠 .* := \(笔参纸 \(笔参纸 纸\)\)/u);
  assert.match(text, /书四东 .* := \(书叠 书两东 纸\)/u);
  assert.match(text, /核书四东 .* \(照行 稿四东 原\) \(新字四东 原\)/u);
  assert.throws(() => manuscript(lab,defs), /撤掉末项/u);
  assert.throws(() => manuscript(lab,[defs[3]]), /叠/u);
  assert.throws(() => manuscript(lab,parseBook('叠（甲）＝甲，甲。\n错＝叠。').defs), /叠/u);
  assert.throws(() => manuscript(lab,[{name:'破)',args:[],body:[]}]));
});

const cli = process.env.WEN_M0;
test('另稿接写并执行。漏笔时，即使末项答案不变，稿本身仍可核对', {skip:!cli}, t => {
  const dir = mkdtempSync(join(tmpdir(),'letter-script-'));
  t.after(() => rmSync(dir,{recursive:true,force:true}));
  const file = join(dir,'book.wenz'), next = join(dir,'next.wenz');
  const lesson = study(2,2);
  const text = [sources(lesson).terms.trimEnd().slice(0,-1), ...defs.map(printDefinition),
    manuscript(lesson.now,defs), ')'].join('\n');
  // Keep all four strokes, although the form has room for only two.
  const follow = `(子 接稿
(出 律 藏 核同态 (理) () : ((@ 同 1) 词态 (照行 稿四东 起点) (照行 稿两东 起点)) :=
  ((@ 同反 1) 词态 (照行 稿两东 起点)))
(出 律 藏 核四笔 (理) () : ((@ 同 1) 笔稿 稿四东 (笔追加东 (笔追加东 (笔追加东 (笔追加东 白纸))))) :=
  ((@ 同反 1) 笔稿 稿四东))
(出 用 透 接着写 (理) () : 笔稿 := (书折返 稿四东))
(出 律 藏 核接稿 (理) () : ((@ 同 1) 笔稿 接着写 (笔撤掉末项 (笔追加西 (笔追加西 稿四东)))) :=
  ((@ 同反 1) 笔稿 接着写))
(出 律 藏 核接读 (理) () : ((@ 同 1) 读值 (读末 (照行 接着写 起点)) 西) :=
  ((@ 同反 1) 读值 西)))`;
  function check(source,continuation) {
    writeFileSync(file,source);
    writeFileSync(next,continuation);
    const result = spawnSync(cli,['explain','--wenz',file,'--wenz',next,
      '--item','核书四东','--render','zh','--json'],{encoding:'utf8'});
    if (result.error) throw result.error;
    return result;
  }
  const ok = check(text,follow);
  assert.equal(ok.status,0,ok.stderr);
  const result = JSON.parse(ok.stdout);
  assert.equal(result.wall_bits,0);
  assert.equal(result.telescope_len,1);
  const wrong = check(text.replace('(书叠 笔追加东 纸)','(书叠 笔追加西 纸)'),follow);
  assert.equal(wrong.status,1);
  assert.match(wrong.stderr,/核书两东.*TypeMismatch/u);
  const short = check(text,follow.replace('笔稿 稿四东 (笔追加东','笔稿 稿两东 (笔追加东'));
  assert.equal(short.status,1);
  assert.match(short.stderr,/核四笔.*TypeMismatch/u);
});
