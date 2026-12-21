import {reader,manuscript,reopen,comparison} from './art_host.mjs';
import {fromLetters} from './art_letters.mjs';

import {trial} from './art_order.mjs';

const example=new URLSearchParams(location.search).get('example');
const orderMode=example==='order', makeMode=example==='make';
const samples=makeMode?{make:'原文',iterate:'合书',levels:'两读',slot:'留空'}:
  orderMode?{order:'增倍',altered:'分段',notation:'合书'}:{classic:'文言',mixed:'合书',new:'造字'};
const files=Object.keys(samples);
let continuation;
const $=id=>document.getElementById(id);
const editor=$('source');
const drafts=[];
let active,check,page;
function message(id,text,error=false){
  $(id).textContent=text;
  $(id).classList.toggle('error',error);
}
function clear(text){
  page=null;
  $('compare-orders').hidden=true;
  $('resume').hidden=true;
  $('trials').replaceChildren();
  $('out').replaceChildren();
  $('handoff').hidden=true;
  $('native').textContent=$('ids').textContent='';
  $('flip').hidden=!/「(乙 ∘ 甲|甲 ∘ 乙)」/u.test(editor.value);
  message('status',text);
  message('notice','');
}
function select(n,count=1){
  const sentences=[...editor.value.matchAll(/[^。？]*[。？]|[^。？]+$/gu)];
  const s=sentences[n-1];
  if(!s) return;
  const last=sentences[n+count-2]??s;
  editor.focus();
  const start=s.index+s[0].length-s[0].trimStart().length;
  editor.setSelectionRange(start,last.index+last[0].length);
  const line=parseFloat(getComputedStyle(editor).lineHeight);
  editor.scrollTop=Math.max(0,(editor.value.slice(0,start).split('\n').length-3)*line);
}
function el(tag,text,cls){
  const e=document.createElement(tag);
  if(text) e.textContent=text;
  if(cls) e.className=cls;
  return e;
}

function show(verified){
  clear('已核对全篇 · 中文与英文原生稿同证');
  page=verified;
  const parallel=drafts[orderMode?2:1];
  const other=active===drafts[0]?parallel:drafts[0];
  if(other && (active===drafts[0]||active===parallel)){
    const result=el('p',null,'compare');
    try {result.textContent='与「'+other.label+'」对读　'+comparison(page,check(other.text));}
    catch {result.textContent='「'+other.label+'」尚未核过，暂不对读。';}
    $('out').append(result);
  }
  const vocabulary=el('details');
  vocabulary.append(el('summary','回看每个字和记号怎样展开'));
  for(const {sentence,title,detail} of page.readings){
    const entry=el('div',null,'entry'+(title.startsWith('有反例')?' negative':''));
    const bar=el('div',null,'bar');
    const btn=el('button','第 '+sentence+' 句 ↖','link');
    btn.onclick=()=>select(sentence,title.startsWith('律成')?3:1);
    bar.append(el('b',title),btn);
    entry.append(bar,el('p',detail));
    (['立法','本篇记法'].includes(title)?vocabulary:$('out')).append(entry);
  }
  if(vocabulary.childElementCount>1){
    vocabulary.open=!$('out').querySelector('.entry');
    $('out').append(vocabulary);
  }
  $('compare-orders').hidden=!orderMode||!drafts.slice(0,3).includes(active);
  if(makeMode) suggest();
  $('handoff').hidden=false;
  $('ids').textContent='陈述与公开定义 · FaceId\n'+page.face+'\n整篇含证明 · RootId\n'+page.root;
  $('native').textContent=page.zh;
}
// A continuation and a change of assumptions both open fresh, editable
// drafts. Only the kernel supplies the answer, including after an edit.
function suggest(){
  let source=editor.value;
  const defs='凡法，施之二次，谓之复。\n凡法，施之三次，谓之参。';
  const switched='凡法，施之三次，谓之复。\n凡法，施之二次，谓之参。';
  if(source.startsWith(defs)||source.startsWith(switched)){
    const first=source.startsWith(defs);
    $('suggestion').textContent='只换「复」与「参」的定义，保留后面每个字。原来的反例还管用吗？';
    $('extend').textContent='互换两字的定义';
    source=source.replace(first?defs:switched,first?switched:defs);
  }else if(source.trimEnd().endsWith('所得之法，可复用以造法乎？')){
    $('suggestion').textContent='给所得之法取名「进四」，再用「复」造出「进八」。从三起，能得十一吗？';
    $('extend').textContent='另起续稿，接写四句';
    source=source.trimEnd()+'\n\n'+continuation;
  }else return;
  $('resume').hidden=false;
  $('extend').onclick=()=>choose(add('续稿 '+(drafts.length-files.length+1),source));
}
function verify(){
  clear('正在核对…');
  if(!check) return message('status','本地核尚未载入，未作判断。',true);
  try {show(check(editor.value));}
  catch(e){
    message('status','这篇尚未核过',true);
    message('notice',e.message,true);
    const n=e.message.match(/^第(\d+)句/u);
    if(n) select(+n[1],editor.value.match(/[^。？]*[。？]/gu)?.[+n[1]-1]?.trim().startsWith('律曰')?3:1);
  }
}
function choose(d,accepted){
  active=d;
  editor.value=d.text;
  if(makeMode) editor.rows=Math.max(6,Math.min(14,d.text.trim().split('\n').length+1));
  for(const item of drafts) item.btn.setAttribute('aria-pressed',String(d===item));
  $('omitted').textContent=d.notes;
  if(accepted) show(accepted);
  else if(d.text.trim()!=='篇曰新篇。') verify();
  else {clear('请续写正文，或从写法小引添入例句。');editor.focus();}
}
function add(label,text,notes=''){
  const btn=el('button',label);
  const d={label,text,notes,btn};
  drafts.push(d);
  btn.onclick=()=>choose(d);
  $('tabs').append(btn);
  return d;
}
function edited(){
  active.text=editor.value;
  clear('原文已改，请核对全篇。');
}
function save(name,text){
  const url=URL.createObjectURL(new Blob([text],{type:'text/plain;charset=utf-8'}));
  const a=el('a');
  a.download=name;
  a.href=url;
  a.click();
  setTimeout(()=>URL.revokeObjectURL(url),1000);
}
function wire(){
  editor.oninput=edited;
  editor.onkeydown=e=>{
    if((e.metaKey||e.ctrlKey)&&e.key==='Enter'){e.preventDefault();verify();}
  };
  $('check').onclick=verify;
  $('flip').onclick=()=>{
    editor.value=editor.value.replace(/「(乙 ∘ 甲|甲 ∘ 乙)」/u,(_,sign)=>sign.startsWith('乙')?'「甲 ∘ 乙」':'「乙 ∘ 甲」');
    edited();
    verify();
    if(page) message('notice','只倒转了 ∘ 的约定。再点一次可复原。');
  };
  $('add').onclick=()=>{
    editor.value=editor.value.trimEnd()+'\n'+$('how').querySelector('pre').textContent;
    edited();
    editor.scrollTop=editor.scrollHeight;
    editor.focus();
  };
  $('new').onclick=()=>{
    choose(add('草稿 '+(drafts.length-files.length+1),'篇曰新篇。\n'));
    editor.focus();
    editor.setSelectionRange(editor.value.length,editor.value.length);
  };
  $('save').onclick=()=>save(active.label+'.txt',editor.value);
  $('send').onclick=()=>save(active.label+'·换手.wenz',manuscript(page));
  $('english').onclick=()=>save(active.label+'·en.wenz',page.en);
  for(const key of ['zh','en']) $(key).onclick=()=>{$('native').textContent=page[key];};
  $('open').onclick=()=>$('file').click();
  $('file').onchange=async()=>{
    const file=$('file').files[0];
    $('file').value='';
    if(!file) return;
    try{
      if(file.size>1024*1024) throw new Error('请选不超过 1 MiB 的本地稿。');
      const text=new TextDecoder('utf-8',{fatal:true}).decode(await file.arrayBuffer());
      if(file.name.endsWith('.txt')) return choose(add('来稿 '+(drafts.length-files.length+1),text));
      if(text.startsWith('; 原文　')){
        const checked=reopen(text,check);
        return choose(add('来稿 '+(drafts.length-files.length+1),checked.source),checked);
      }
      const imported=fromLetters(text);
      if(!imported.text.includes('\n')) throw new Error(imported.skipped.join('\n'));
      choose(add('承前 '+(drafts.length-files.length+1),imported.text,imported.skipped.join('\n')));
    }catch(e){message('notice','未接入，仍保留当前稿。'+e.message,true);}
  };
}

async function asset(path){
  const r=await fetch(path);
  if(!r.ok) throw new Error(path+' 尚未准备好。');
  return r;
}
function compareTrials(){
  const out=$('trials');
  out.replaceChildren();
  const n=Number($('n').value);
  try {
    const pages=drafts.slice(0,2).map(d=>check(trial(d.text,n)));
    for(const [i,p] of pages.entries()){
      const entry=el('div');
      const btn=el('button',drafts[i].label+' ↗','link');
      btn.onclick=()=>choose(add('试稿 '+(drafts.length-files.length+1),p.source),p);
      entry.append(btn);
      for(const line of p.readings.slice(-2)) entry.append(el('p',line.detail.split('\n')[0]));
      out.append(entry);
    }
  } catch(e) {out.textContent=e.message;}
}

async function start(){
  if(makeMode){
    document.title='复之又复 · 文';
    $('next').href='./art.html';
    $('next').textContent='读相承';
    document.querySelector('h1').textContent='复之又复';
    document.querySelector('.heading p').textContent='一法行两遍，谓之复。倘若连「造法」这件事也做两遍，所得之法又能拿来做什么？';
    editor.rows=6;
    continuation=await (await asset('./art_continue.txt')).text();
  }else if(orderMode){
    document.title='易其次 · 文';
    $('other').href='./art.html';
    $('other').textContent='读相承';
    document.querySelector('h1').textContent='易其次';
    document.querySelector('.heading p').textContent='同从三起，先增而后倍，得八。易其次，得七。两种次序，果真从哪个数起都不同吗？';
    editor.rows=8;
    for(let i=0;i<=8;i++) $('n').append(new Option(i,i));
    $('n').value='1';
    $('n').onchange=()=>$('trials').replaceChildren();
    $('try').onclick=compareTrials;
  }
  const examples=await Promise.all(files.map(async name=>
    (await asset('./art_'+name+'.txt')).text()));
  files.forEach((name,i)=>add(samples[name],examples[i]));
  wire();
  choose(drafts[0]);
  try {check=await reader(await (await asset('./wen_art.wasm')).arrayBuffer());}
  catch(e){
    message('status','未载入本地核，仍可起草和存原文。'+e.message,true);
    $('out').append(el('pre','在 wen 目录下构建本页所用的核\ncargo build -p daoli-wen-skin --release --target wasm32-unknown-unknown --example wen_art'));
    return;
  }
  verify();
}
start().catch(e=>message('status',e.message,true));
