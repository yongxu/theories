import test from 'node:test';
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {reader,manuscript,reopen,comparison} from '../web/art_host.mjs';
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
