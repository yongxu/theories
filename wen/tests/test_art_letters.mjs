import test from 'node:test';
import assert from 'node:assert/strict';
import {buildForm} from '../web/word_form.mjs';
import {compile} from '../web/letter_book.mjs';
import {nativeBook} from '../web/letter_file.mjs';
import {inquiry} from '../web/across_world.mjs';
import {acrossBook} from '../web/across_file.mjs';
import {fromLetters,openActions} from '../web/art_letters.mjs';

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

test('「收」只在明选时另留一位。回填要逐笔、逐态与原稿核对，不转抄旧问',()=>{
  const source = nativeBook(book('两东＝追加东，追加东。','叠（甲）＝甲，甲。','收（甲）＝甲，清空。',
    '收（两东） 和 收（只填东） 同用吗？'));
  const ordinary = fromLetters(source);
  assert.match(ordinary.skipped[1],/收.*固定动作.*清空/);
  const {text,skipped,bindings,bridge} = openActions(source.replaceAll('\n','\r\n'));
  assert.equal(text,ordinary.text+'\n凡甲、乙皆为法，先甲而后乙，谓之收。');
  assert.deepEqual(skipped,[ordinary.skipped[0],ordinary.skipped[2]]);
  assert.deepEqual(bindings,['「叠」第1位沿用原空位「甲」。','「收」第1位沿用原空位「甲」，第2位回填「清空」。']);
  assert.match(bridge,/核回填笔稿叠.*术叠.*书叠/u);
  assert.match(bridge,/核回填词态叠.*术叠.*新字叠/u);
  assert.equal(bridge.split('\n').slice(3).join('\n'),[
    '(出 律 藏 核回填笔稿收 (理) ([位甲 : (箭 笔稿 笔稿)] [原 : 笔稿]) : ((@ 同 1) 笔稿 (术收 笔稿 位甲 笔清空 原) (书收 位甲 原)) := ((@ 同反 1) 笔稿 (书收 位甲 原)))',
    '(出 律 藏 核回填词态收 (理) ([位甲 : (箭 词态 词态)] [原 : 词态]) : ((@ 同 1) 词态 (术收 词态 位甲 清空 原) (新字收 位甲 原)) := ((@ 同反 1) 词态 (新字收 位甲 原)))',
    ')','',
  ].join('\n'));
});

test('间接引用按展开顺序分配动作，同一动作共用一位，原来的两位不随使用次序调换',()=>{
  const source = nativeBook(book('封（步）＝步，清空。','双封（左，右）＝封（右），封（左）。',
    '换（步）＝双封（追加东，步）。'));
  const {text,skipped,bindings,bridge} = openActions(source);
  assert.deepEqual(skipped,[]);
  assert.deepEqual(text.split('\n').slice(2),[
    '凡甲、乙、丙皆为法，先乙而后（先丙而后（先甲而后丙）），谓之双封。',
    '凡甲、乙、丙皆为法，先甲而后（先乙而后（先丙而后乙）），谓之换。',
  ]);
  assert.deepEqual(bindings.slice(1),[
    '「双封」第1位沿用原空位「左」，第2位沿用原空位「右」，第3位回填「清空」。',
    '「换」第1位沿用原空位「步」，第2位回填「清空」，第3位回填「追加东」。',
  ]);
  assert.equal(bridge.match(/出 律 藏/gu).length,6);
  for (const pair of [
    '(术双封 笔稿 位甲 位乙 笔清空 原) (书双封 位甲 位乙 原)',
    '(术双封 词态 位甲 位乙 清空 原) (新字双封 位甲 位乙 原)',
    '(术换 笔稿 位甲 笔清空 笔追加东 原) (书换 位甲 原)',
    '(术换 词态 位甲 清空 追加东 原) (新字换 位甲 原)',
  ]) assert.ok(bridge.includes(pair),pair);
});

test('空位不足、不用原位、越界和保留名均不产生回填式',()=>{
  const source = nativeBook(book('长（步）＝'+'步，'.repeat(15)+'清空。','过（步）＝长（步），清空。',
    '宽（走，停）＝走，追加西，停，清空。','空（步）＝清空。','恒（步）＝步，清空。'));
  const {text,skipped,bindings,bridge} = openActions(source);
  assert.equal(text.split('\n').length,2);
  assert.equal(bindings.length,1);
  assert.equal(bridge.match(/出 律 藏/gu).length,2);
  const reasons = [/过.*17 步/,/宽.*2 个空位.*2 种固定动作.*三个空位/,/空.*没有用到.*步/,/恒.*另取名/];
  assert.equal(skipped.length,reasons.length);
  reasons.forEach((reason,i)=>assert.match(skipped[i],reason));
});

test('只收完整的用字写字稿。没有能抽出的动作时不出空证明',()=>{
  const current = book('收（步）＝步，清空。');
  const source = nativeBook(current);
  const changed = source.replace('(笔清空 (笔参步 纸))','(笔参步 纸)');
  assert.notEqual(source,changed);
  assert.throws(()=>openActions(changed),/重写/);
  assert.throws(()=>openActions(acrossBook(inquiry(current,'三拍'))));
  assert.throws(()=>openActions(current.text),/原生正文/);
  assert.throws(()=>openActions(nativeBook(book('东行＝追加东。','叠（甲）＝甲，甲。'))),/没有.*固定动作/);
  assert.throws(()=>openActions(nativeBook(book('满（甲，乙，丙）＝甲，乙，丙，清空。'))),/满.*三个空位/);
});
