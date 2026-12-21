import test from 'node:test';
import assert from 'node:assert/strict';
import {buildForm} from '../web/word_form.mjs';
import {compile} from '../web/letter_book.mjs';
import {nativeBook} from '../web/letter_file.mjs';
import {inquiry} from '../web/across_world.mjs';
import {acrossBook} from '../web/across_file.mjs';
import {fromLetters} from '../web/art_letters.mjs';

const book = (...lines)=>compile(buildForm(2,0),lines.join('\n'));

test('从两种原生稿重读，按入参次序改名，按真正施法次序展开',()=>{
  const current = book('照（步）＝步。','叠（步）＝步，步。','继（后，前）＝后，前。',
    '绕（南，北，西）＝继（西，南），叠（北）。');
  const text = [
    '篇曰承前。','凡甲为法，甲，谓之照。','凡甲为法，先甲而后甲，谓之叠。',
    '凡甲、乙皆为法，先甲而后乙，谓之继。',
    '凡甲、乙、丙皆为法，先丙而后（先甲而后（先乙而后乙）），谓之绕。',
  ].join('\n');
  assert.deepEqual(fromLetters(nativeBook(current)),{text,skipped:[]});
  const across = acrossBook(inquiry(current,'三拍'));
  const result = fromLetters(across.replaceAll('\n','\r\n'));
  assert.equal(result.text,text);
  assert.match(result.skipped[0],/三拍.*译法/);
});

test('固定动作、未用的空位、保留名和每个旧问都交代理由，不凭同答造新问',()=>{
  const current = book('双东＝追加东，追加东。','收（步）＝步，双东。','弃（去，留）＝留。',
    '恒（步）＝步。','丙（步）＝步。','双东 ≡ 追加东？','收（清空） ≡ 清空？');
  const {text,skipped} = fromLetters(nativeBook(current));
  assert.equal(text,'篇曰承前。');
  const reasons = [/双东.*没有空位/,/收.*固定动作.*追加东/,/弃.*空位.*去/,/恒.*另取名/,/丙.*另取名/,
    /原问 1.*双东.*读法/,/原问 2.*收（清空）.*读法/];
  assert.equal(skipped.length,reasons.length);
  reasons.forEach((reason,i)=>assert.match(skipped[i],reason));
  assert.match(fromLetters(nativeBook(book())).skipped[0],/只有基础词表/);
});

test('按展开后的步数和实际带入的定义数截断，每个越界的字都列出',()=>{
  const names = [...'风雨雪霜春夏秋冬日月星辰'];
  const current = book('长（步）＝'+'步，'.repeat(15)+'步。','过（步）＝长（步），步。',
    ...names.map(name=>name+'（步）＝步。'));
  const {text,skipped} = fromLetters(nativeBook(current));
  assert.equal(text.split('\n').length,13);
  assert.equal(text.split('\n')[1].match(/甲/gu).length,17);
  assert.ok(text.endsWith('谓之星。'));
  assert.equal(skipped.length,2);
  assert.match(skipped[0],/过.*17 步/);
  assert.match(skipped[1],/辰.*12 条/);
});

test('原生稿保留题头却改了笔稿或换用证明，整篇拒收',()=>{
  const current = book('叠（步）＝步，步。');
  const native = nativeBook(current);
  const across = acrossBook(inquiry(current,'三拍'));
  for (const [raw,changed] of [
    [native,native.replace('(笔参步 (笔参步 纸))','(笔参步 纸)')],
    [across,across.replace('核通叠','核通照')],
  ]) {
    assert.notEqual(changed,raw);
    assert.throws(()=>fromLetters(changed),/重写/);
  }
});
