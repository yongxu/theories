import test from 'node:test';
import assert from 'node:assert/strict';
import {buildForm} from '../web/word_form.mjs';
import {compile,extend,note,ref,revision,sample,sameInk} from '../web/letter_book.mjs';
import {extract,fillWord,shortcut} from '../web/letter_moves.mjs';
import {liftLaw} from '../web/letter_lift.mjs';

const middle=buildForm(4,1),later=buildForm(4,2),first=buildForm(4,0);
const read = text=>compile(middle,text);

test('从两句抽一字，以这字再写字，发现同用而不改原稿。换用途须重判',()=>{
  const old=read(sample);
  const a=extract(old,'两东','两西','叠',false).next;
  const b=fillWord(a,'四东','叠',['两东']).next;
  const result=shortcut(b,'四东');
  assert.deepEqual(result.lines,['四东 和 只填东 同用吗？']);
  const c=result.next, j=c.judgments.at(-1);
  assert.deepEqual(j.a.path,[0,0,0,0]);
  assert.deepEqual(j.b.path,[2]);
  assert.equal(j.test,null);
  assert.ok(!sameInk(j));
  assert.equal(shortcut(c,'四东'),null);
  assert.equal(old.text,sample);
  assert.deepEqual(a.judgments.slice(1).map(sameInk),[true,true]);
  const d=compile(later,c.text);
  assert.deepEqual(d.judgments.at(-1).test,{prefix:[],suffix:[5],question:0,left:1,right:0});
  assert.equal(shortcut(d,'四东'),null);
  assert.match(note(d,c),/原来笔稿不同，仍能同用，重算后笔稿不同，有反例/);
});

test('同两例不足以决定空位是否联动。能把不同字代入两个位置，用问句分开先后',()=>{
  const two=extract(read(sample),'两东','两西','连',true).next;
  assert.deepEqual(two.dictionary.get('连').path,[-1,-2]);
  const mixed=fillWord(two,'东西','连',['追加东','追加西']).next;
  const next=extend(mixed,[],[{left:ref('东西'),right:ref('连',ref('追加西'),ref('追加东'))}]);
  assert.deepEqual(next.judgments.at(-1).rows.map(r=>r.result),[2,1]);
  assert.throws(()=>fillWord(two,'混','连',['两东']),/2 个空位/);
});

test('嵌套代入不捕获。同名空位跨定义互不借用。不动、未用空位和间接引用均可查',()=>{
  const x=read('逆（甲，乙）＝乙，甲。\n绕（甲，乙）＝逆（乙，甲），乙。\n歇＝不动。\n隔（甲，乙）＝绕（歇，乙）。\n启＝隔（追加东，追加西）。');
  assert.deepEqual(x.dictionary.get('绕').path,[-1,-2,-2]);
  assert.deepEqual(x.dictionary.get('启').path,[1,1]);
  assert.deepEqual(x.dictionary.get('隔').unused,['甲']);
  assert.match(note(x),/未用的空位　甲/);
  assert.deepEqual(shortcut(read('双清＝清空，清空。'),'双清').path,[4]);
});

test('只做一次仍能答对，已不能逐笔代回。未另写问题的依赖也要有改判见证',()=>{
  const a=extract(compile(first,sample),'两东','两西','叠',false).next;
  const b=compile(first,a.text.replace('甲，甲','甲'));
  assert.ok(b.judgments.every(j=>!j.test));
  assert.match(note(b,a),/原来逐笔相同，能同用，重算后笔稿不同，仍能同用/);
  const small=read('甲＝追加东。\n乙＝甲。');
  const changed=read('甲＝只填东。\n乙＝甲。');
  assert.match(revision(small,changed)[1],/“乙”引用了甲.*先追加西.*答西馆.*答东馆/);
});

test('旧证明失去前提，后面的判断可对可错。留得住的一条须交新根据',()=>{
  const a=read('叠（甲）＝甲，甲。\n收（甲）＝甲，清空。\n四东＝叠（叠（追加东））。\n四东 ≡ 只填东？\n叠（四东） ≡ 叠（只填东）？\n收（四东） ≡ 收（只填东）？');
  assert.deepEqual([2,3].map(i=>liftLaw(a,i).from),[1,1]);
  const b=compile(later,a.text);
  assert.deepEqual(b.judgments.map(j=>!!j.test),[true,true,false]);
  assert.deepEqual([2,3].map(i=>liftLaw(b,i)),[null,null]);
  assert.match(note(a),/借用第 1 问/);
  assert.match(note(b,a),/不再沿用原第 1 问。结论还能成立/);
});

test('没有材料就不编造。禁止不明的填法、遮蔽、错作用域、递归及过量展开',()=>{
  for(const s of ['取＝填东。','添＝读首。','取＝取。','取＝留。\n留＝清空。','添＝甲。',
    '取＝追加东。\n取＝追加西。','取（取）＝取。','清空＝不动。','取（清空）＝不动。',
    '取（甲）＝甲。\n放＝取。','取＝撤掉末项。','甲＝不动。\n乙（甲）＝甲。']) assert.throws(()=>read(s));
  const repeated=n=>'叠（甲）＝甲，甲。\n长＝'+'叠（'.repeat(n)+'追加东'+'）'.repeat(n)+'。';
  assert.equal(read(repeated(6)).dictionary.get('长').path.length,64);
  assert.throws(()=>read(repeated(7)),/64 步/);
  assert.throws(()=>read('歇＝不动。\n停＝'+'歇，'.repeat(15)+'歇。\n休＝'+'停，'.repeat(15)+'停。\n长＝休，休，休。'),/512 次代入/);
});
