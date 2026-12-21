import test from 'node:test';
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {trial} from '../web/art_order.mjs';
import {reader,manuscript,reopen,comparison,continueBook} from '../web/art_host.mjs';
import {fromLetters} from '../web/art_letters.mjs';
import {compile} from '../web/letter_book.mjs';
import {buildForm} from '../web/word_form.mjs';
import {nativeBook} from '../web/letter_file.mjs';

test('换手稿逐行隔开原话，连同证明重生成，改掉后文拒收',()=>{
  const source='篇曰易。\n凡甲为法，甲，谓之如。\n';
  const zh='(子 篇易\n正文\n)\n';
  const check=s=>({source:s,zh});
  const text=manuscript(check(source));
  assert.deepEqual(reopen(text,check),check(source));
  for(const t of [text+' ',text.replace('正文','别文'),zh]) assert.throws(()=>reopen(t,check));
});

test('区分同一份正文、同核不同字节、同陈述不同证与公开内容有别',()=>{
  const p={zh:'a',face:'f',root:'r'};
  for(const [delta,pattern] of [[{},/逐字/],[{zh:'b'},/写法有别/],[{root:'s'},/内部/],[{face:'g'},/公开内容有别/]]){
    assert.match(comparison(p,{...p,...delta}),pattern);
  }
});

const wasm=process.env.WEN_ART_WASM;
if(wasm) test('浏览器用的实际核读两份原稿、原生换手、错接、反例和上一页最长定义',async()=>{
  const read=await reader(readFileSync(wasm));
  const get=name=>readFileSync(new URL('../web/art_'+name+'.txt',import.meta.url),'utf8');
  const classic=read(get('classic')), mixed=read(get('mixed'));
  assert.equal(classic.zh,mixed.zh);
  assert.equal(classic.root,mixed.root);
  assert.equal(classic.face,mixed.face);
  assert.ok(mixed.en.includes('Eq.trans')||mixed.en.includes('eq_trans'));
  assert.deepEqual(reopen(manuscript(mixed),read),mixed);
  assert.throws(()=>reopen(manuscript(mixed).replace('乙 ∘ 甲」','甲 ∘ 乙」'),read),/重写/);
  assert.throws(()=>reopen(manuscript(mixed).replace('(前提 原)','(前提 (法0 原))'),read),/重写/);
  const swapped=read(get('mixed').replace('乙 ∘ 甲」','甲 ∘ 乙」'));
  assert.match(swapped.zh,/例1两止异/);
  assert.match(swapped.zh,/律问2/);
  assert.notEqual(swapped.root,mixed.root);
  assert.throws(()=>read(get('mixed').replace('f then (g then f) = ','')),/中项/);
  assert.match(read(get('new')).zh,/律三叠/);
  const book=compile(buildForm(2,0),'长（步）＝'+'步，'.repeat(15)+'步。');
  assert.match(read(fromLetters(nativeBook(book)).text).zh,/展长/);
});


const prose=name=>readFileSync(new URL('../web/art_'+name+'.txt',import.meta.url),'utf8');
test('另起试稿只取列名与定义，调换起数不改原稿的断言',()=>{
  const source=prose('order');
  const t=trial(source,1);
  assert.ok(t.startsWith(source.slice(0,source.indexOf('今有'))));
  assert.match(t,/今有1，先增而后倍，得几何？\n易其次，得几何？/u);
  assert.doesNotMatch(t,/得八|故二法|凡数/u);
  assert.throws(()=>trial('今有三，得三。',1));
  assert.throws(()=>trial(source,1.5));
  assert.throws(()=>trial(source,9));
  assert.match(trial('有二法焉，一曰inc，一曰double。inc者，益其二也。double者，自加也。',4),/先inc而后double/);
});

if(wasm) test('增倍、合书、分段都用浏览器核。换法后，旧证和旧问不能一起沿用',async()=>{
  const check=await reader(readFileSync(wasm));
  const old=check(prose('order')), change=check(prose('altered'));
  assert.equal(old.root,check(prose('notation')).root);
  assert.notEqual(old.root,change.root);
  assert.match(old.zh,/恒异7/u);
  assert.match(change.zh,/非恒异7/u);
  const outcomes=(key,n)=>check(trial(prose(key),n)).readings.slice(-2).map(r=>r.detail);
  assert.deepEqual(outcomes('order',3),outcomes('altered',3));
  assert.notDeepEqual(outcomes('order',1),outcomes('altered',1));
  assert.deepEqual(reopen(manuscript(old),check),old);
  assert.throws(()=>reopen(manuscript(old).replace('倍者，自加','倍者，不足二则益其二，余则自加'),check),/重写/);
  assert.throws(()=>check(prose('order').replace('易其次','以其所得，增')),/实得 9/);
  assert.equal(check(prose('classic')).root,check(prose('mixed')).root);
});

if(wasm) test('所得可以继续造法。换层、换空位和换掉所交的法都能辨认',async()=>{
  const check=await reader(readFileSync(wasm));
  const p=check(prose('make')), q=check(prose('iterate'));
  assert.equal(p.zh,q.zh);
  assert.equal(p.root,q.root);
  const text=prose('make').trimEnd()+'\n\n'+prose('continue');
  const next=check(text), packet=manuscript(next);
  assert.deepEqual(reopen(packet,check),next);
  assert.match(next.zh,/承法4 \(术复 数\)/u);
  assert.match(next.readings.at(-1).detail,/3 ─进八→ 11/u);
  assert.throws(()=>reopen(packet.replace('承法4 (术复 数)','承法4 (术重 数)'),check),/重写/u);
  assert.throws(()=>check(text.replace('得十一','得十')),/第8句.*实得 11/u);
  const levels=prose('levels');
  assert.match(check(levels).readings.at(-1).detail,/左行 6 步，右行 9 步/u);
  assert.match(check(levels.replace('二次','3次').replace('三次','2次')).readings.at(-1).detail,/右行 8 步/u);
  const slots=prose('slot');
  assert.match(check(slots).zh,/例2两止异/u);
  assert.match(check(slots.replace('乙, □','□, 乙')).zh,/律问2/u);
});

if(wasm) test('作者所定句法和推式可带到续篇，拿掉第一步的根据便停下',async()=>{
  const check=await reader(readFileSync(wasm));
  const page=check(prose('rules')), bilingual=check(prose('infer'));
  assert.equal(page.zh,bilingual.zh);
  assert.equal(page.root,bilingual.root);
  const book=continueBook(reopen(manuscript(page),check),prose('book'),check);
  assert.match(book.zh,/律推2 境 法0 法1 前提/u);
  assert.match(book.readings.at(-1).detail,/第2步用「倍/u);
  const all=continueBook(book,prose('dispute'),check);
  assert.equal(all.face.split('\n').length,3);
  assert.equal(all.root.split('\n').length,3);
  assert.match(all.zh,/例3驳句/u);
  assert.deepEqual(reopen(manuscript(all),check),all);
  assert.throws(()=>continueBook(null,prose('book'),check),/上篇/u);
  assert.throws(()=>continueBook(page,prose('book').replace('若 g 能消 f，则 ',''),check),/本句没有前提/u);
  assert.throws(()=>continueBook(page,prose('book').replace('倍复(甲)','倍甲'),check),/上一步所得/u);
  assert.throws(()=>continueBook({...page,root:bilingual.root+'0'},prose('book'),check),/前篇/u);
  assert.throws(()=>continueBook(bilingual,prose('book'),check),/推式/u);
  assert.throws(()=>reopen(manuscript(page).replace('两消(甲,乙)','两消(乙,甲)'),check),/重写/u);
  assert.throws(()=>reopen(manuscript(book).replace('(律推1 境 法0 法1 前提)','前提'),check),/重写/u);
  assert.match(check(prose('commute')).zh,/律易重/u);
});

if(wasm) test('定读能改变续篇，问读不代人决定，换手仍从原稿重造',async()=>{
  const check=await reader(readFileSync(wasm));
  const a=check(prose('read')), b=check(prose('read_alt'));
  assert.match(a.readings.at(-1).title,/得 5$/u);
  assert.match(b.readings.at(-1).title,/得 6$/u);
  assert.notEqual(a.face.split('\n')[0],b.face.split('\n')[0]);
  assert.deepEqual(reopen(manuscript(a),check),a);
  assert.throws(()=>reopen(manuscript(a).replace('(甲连乙)夹丙','甲连(乙夹丙)'),check),/重写/u);
  assert.match(check(prose('five')).readings[2].detail,/右取第3读/u);
  const same=prose('same');
  assert.match(check(same).zh,/核断1/u);
  assert.throws(()=>check(same.replace(/^定读.*$/mu,'')),/尚未约定/u);

  const src=prose('bracket');
  const extend=s=>continueBook(continueBook(reopen(manuscript(check(s)),check),prose('consequence'),check),prose('book'),check);
  assert.match(extend(src).zh,/律八消/u);
  const left=src.replace('甲夹(乙夹丙)','(甲夹乙)夹丙');
  assert.match(check(left).readings.at(-1).title,/3 ≠ 2/u);
  assert.throws(()=>extend(left),/推导首尾/u);
  assert.match(extend(left.replace('甲夹恒夹恒','甲夹(恒夹恒)')).zh,/律八消/u);
});

if(wasm) test('只交字义，两个续篇能各自约定读法',async()=>{
  const check=await reader(readFileSync(wasm));
  const dictionary=check(prose('lexicon'));
  assert.match(dictionary.zh,/字联2/u);
  assert.doesNotMatch(dictionary.zh,/读法1/u);
  for(const [name,value] of [['read','5'],['read_alt','6']]){
    const text=prose(name);
    const tail=text.slice(text.indexOf('定读「'));
    const next=continueBook(reopen(manuscript(dictionary),check),'续篇曰定次。\n'+tail,check);
    assert.ok(next.readings.at(-1).title.endsWith('得 '+value));
    assert.throws(()=>continueBook(dictionary,tail.slice(tail.indexOf('续篇曰')),check),/尚未约定/u);
  }
});

if(wasm) test('整篇互换两个同义记号的名字，核稿相同仍不足以决定续篇的读法',async()=>{
  const check=await reader(readFileSync(wasm));
  const first='篇曰并用。「甲夹乙」者，依次行甲、乙、甲也。「甲绕乙」者，依次行甲、乙、甲也。'+
    '定读「甲夹乙夹丙」，如「(甲夹乙)夹丙」。定读「甲绕乙绕丙」，如「甲绕(乙绕丙)」。';
  const other=first.replace(/[夹绕]/gu,c=>c==='夹'?'绕':'夹');
  const a=check(first),b=check(other);
  assert.equal(a.zh,b.zh);
  assert.equal(a.root,b.root);
  assert.notEqual(manuscript(a),manuscript(b));
  assert.match(comparison(a,b),/核对用字和读法/u);
  const tail='续篇曰验数。有二法焉，一曰增，一曰倍。增者，益其一也。倍者，自加也。今有一，增夹倍夹恒，得几何？';
  const run=p=>continueBook(reopen(manuscript(p),check),tail,check).readings.at(-1).title;
  assert.deepEqual([run(a),run(b)],['施行　得 13','施行　得 9']);
});
