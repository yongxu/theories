import {reader,manuscript,reopen,comparison} from './art_host.mjs';
import {fromLetters} from './art_letters.mjs';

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
  const other=active===drafts[0]?drafts[1]:drafts[0];
  if(other && (active===drafts[0]||active===drafts[1])){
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
  $('handoff').hidden=false;
  $('ids').textContent='陈述与公开定义 · FaceId\n'+page.face+'\n整篇含证明 · RootId\n'+page.root;
  $('native').textContent=page.zh;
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
    if(page) message('notice','只倒转了 ∘ 的约定。对照最后两问，再点一次可复原。');
  };
  $('add').onclick=()=>{
    editor.value=editor.value.trimEnd()+'\n'+$('how').querySelector('pre').textContent;
    edited();
    editor.scrollTop=editor.scrollHeight;
    editor.focus();
  };
  $('new').onclick=()=>{
    choose(add('草稿 '+(drafts.length-2),'篇曰新篇。\n'));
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
      if(file.name.endsWith('.txt')) return choose(add('来稿 '+(drafts.length-2),text));
      if(text.startsWith('; 原文　')){
        const checked=reopen(text,check);
        return choose(add('来稿 '+(drafts.length-2),checked.source),checked);
      }
      const imported=fromLetters(text);
      if(!imported.text.includes('\n')) throw new Error(imported.skipped.join('\n'));
      choose(add('承前 '+(drafts.length-2),imported.text,imported.skipped.join('\n')));
    }catch(e){message('notice','未接入，仍保留当前稿。'+e.message,true);}
  };
}

async function asset(path){
  const r=await fetch(path);
  if(!r.ok) throw new Error(path+' 尚未准备好。');
  return r;
}
async function start(){
  const examples=await Promise.all(['classic','mixed','new'].map(async name=>
    (await asset('./art_'+name+'.txt')).text()));
  ['文言','合书','造字'].forEach((label,i)=>add(label,examples[i]));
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
