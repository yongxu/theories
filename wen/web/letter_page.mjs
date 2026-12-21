import {liftLaw} from './letter_lift.mjs';
import {el,grid,save} from './page_elements.mjs';
import {compile,sample,steps,marks,explain,revision,note,sameInk,ref,extend} from './letter_book.mjs';
import {extract,fillWord,shortcut} from './letter_moves.mjs';
import {readNative,nativeBook,secondBook} from './letter_file.mjs';
import {isName,printClaim,printDef} from './letter_text.mjs';
import {buildForm} from './word_form.mjs';
import {actions} from './word_wenz.mjs';
import {scope} from './word_study.mjs';

const $ = id=>document.getElementById(id);
const set = (id,value)=>{ $(id).textContent=value; };
const draft = $('draft'), history = [];
const stageButtons = [...$('stages').children];
const labAt = (n,s)=>buildForm(Number(n),s);
const demo = '两东＝追加东，追加东。\n两西＝追加西，追加西。\n叠（甲）＝甲，甲。\n四东＝叠（两东）。\n收（甲）＝甲，清空。\n两东 和 叠（追加东） 同用吗？\n两西 和 叠（追加西） 同用吗？\n四东 和 只填东 同用吗？\n叠（四东） 和 叠（只填东） 同用吗？\n收（四东） 和 收（只填东） 同用吗？';
let lab=labAt(4,1),current,prior,base,source,editing=false,pinned=false,dirty=false,last,version=0;
let customName=false;
const group = (node,items,preferred)=>{
  const keep = preferred ?? node.value;
  node.replaceChildren(...items.map(name=>new Option(name,name)));
  if (items.includes(keep)) node.value=keep;
};
const block = (where,lines)=>{
  $(where).replaceChildren(...lines.map(line=>{
    const row=el('div',line);
    row.className='line';
    return row;
  }));
};
function remember() {
  history.push({text:last,lab,prior,base,pinned});
  if (history.length>48) history.shift();
}
function change(next,{start=false,message=''}={}) {
  remember();
  editing=false;
  if (start) { base=prior=next; pinned=false; customName=false; }
  lab=next.lab;
  draft.value=next.text;
  dirty=true;
  show(message);
}
function propose() {
  const button=$('abstract');
  button.disabled=true;
  if (!current) return;
  const prev=current.dictionary.get($('new').value);
  if (prev) {
    block('pen-plan',[printDef(prev),'这个字已在正文中。要另造一个，请换个名字。']);
    return;
  }
  try {
    const {next,lines}=extract(current,$('left').value,$('right').value,$('new').value,$('split').checked);
    block('pen-plan',lines);
    button.disabled=false;
    button.onclick=()=>{
      change(next,{message:'新字和两次代回都已写入。可继续填入另一个字。'});
      $('operator').value=$('new').value;
      showHoles();
      $('apply').scrollIntoView({block:'center'});
    };
  } catch (e) { set('pen-plan',e.message); }
}

function fill() {
  const button=$('write');
  button.disabled=true;
  if (!current) return;
  const args=[...$('holes').querySelectorAll('select')].map(s=>s.value);
  if (!customName) {
    const op=current.dictionary.get($('operator').value);
    const expanded=op.path.flatMap(x=>{
      if (x>=0) return [x];
      const name=args[-x-1];
      return current.dictionary.get(name)?.path ?? [actions.indexOf(name)];
    });
    $('called').value=expanded.join()==='0,0,0,0' && !current.dictionary.has('四东') ? '四东' : '';
  }
  if (!$('called').value) {
    set('applied','给这次写法取个新名字，就能接着用。');
    return;
  }
  if (!isName($('called').value)) { set('applied','请用一至八个汉字取名，避开“不动”。'); return; }
  const prev=current.dictionary.get($('called').value);
  if (prev) {
    block('applied',[printDef(prev),'这个字已写好。换个名字，还可以继续用它。']);
    return;
  }
  try {
    const {next,lines,expanded}=fillWord(current,$('called').value,$('operator').value,args);
    block('applied',lines.concat('逐笔展开　'+expanded));
    button.disabled=false;
    button.onclick=()=>{
      customName=false;
      change(next,{message:'新字已加入正文。'});
      $('laws').scrollIntoView();
    };
  } catch (e) { set('applied',e.message); }
}
function showHoles() {
  const name=$('operator').value, op=current.dictionary.get(name);
  if (!op) return;
  const choices=[...current.dictionary.values()].filter(d=>!d.args.length).map(d=>d.name);
  choices.push(...actions.slice(0,lab.actions.length));
  $('holes').replaceChildren(...op.args.map((arg,i)=>{
    const pick=el('select');
    group(pick,choices,choices[i]);
    pick.onchange=fill;
    return el('label',arg+' 用 ',pick);
  }));
  fill();
}

function laws() {
  const answers=$('answers');
  answers.replaceChildren();
  const list=[...current.dictionary.values()];
  const box=$('suggest');
  box.replaceChildren();
  for (const {name} of list) {
    try {
      const plan=shortcut(current,name);
      if (!plan) continue;
      const accept=el('button','把这条猜想和核对结果写进正文');
      const item=el('div',el('h3',name+' 还能怎样写？'),
        el('p','只按当前用途，在基本动作中找到了更短的写法“'+steps(plan)+'”。原稿保留。'),
        ...plan.lines.map(line=>el('div',line)),accept);
      accept.onclick=()=>{
        change(plan.next,{message:'已保留原字，另写一问。切换用途可重查。'});
        $('answers').lastElementChild.scrollIntoView({block:'center'});
      };
      item.className='case';
      box.append(item);
    } catch (e) { box.append(el('p',name+' 暂未另写。'+e.message)); }
  }
  if (!current.judgments.length) answers.append(el('p','在正文末尾另写一问，可以核对两个字。'));
  for (const [k,j] of current.judgments.entries()) {
    const card=el('article',el('h3',printClaim(j.claim)),el('strong',j.test?'不能同用。':'能同用。'),
      marks(j),el('p',explain(j)));
    card.className=j.test?'case no':'case';
    const reason = liftLaw(current,k+1);
    if (reason) card.append(el('p','这条证明沿用第 ' + reason.from + ' 问。把两边分别放入“' +
      reason.operator + '”，按它的每一笔把相同的结果传下去。'));
    if (!j.test && !sameInk(j)) {
      for (const op of list) {
        if (op.args.length!==1 || !op.path.includes(-1) || op.path.length>8) continue;
        const claim={left:ref(op.name,j.claim.left),right:ref(op.name,j.claim.right)};
        if (current.book.claims.some(c=>printClaim(c)===printClaim(claim))) continue;
        const button=el('button','把两边都交给“'+op.name+'”，用此证明再推一条');
        button.onclick=()=>{
          try {
            const next=extend(current,[],[claim]);
            if (!liftLaw(next,next.judgments.length)) throw new Error('没有找到能承接这条证明的写法。');
            change(next,{message:'已沿用前一条证明。'});
            $('answers').lastElementChild.scrollIntoView({block:'center'});
          } catch(e) { button.replaceWith(el('p',e.message+' 原文已保留。')); }
        };
        card.append(button);
      }
    }
    answers.append(card);
  }
  $('expanded').replaceChildren(grid(['写法','引用的新字','逐笔展开','没用到的空位'],
    list.map(d=>[printDef(d),d.deps.join('、')||'无',steps(d),d.unused.join('、')||'无'])));
  const ignored=list.filter(d=>d.unused.length);
  if (ignored.length) answers.prepend(el('p',ignored.map(d=>d.name+' 没有用到 '+d.unused.join('、')+'。').join('')));
  set('count',current.judgments.length+' 问 · '+current.judgments.filter(j=>j.test).length+' 条反例');
}
function compare() {
  set('pin',pinned ? '解除固定对照' : '固定当前稿作对照');
  const changes=revision(prior,current);
  $('changes').replaceChildren(...(changes.length ? changes : ['当前与对照稿的写法和用法相同。']).map(s=>el('p',s)));
  set('old',scope(prior.lab)+'\n'+prior.text);
}

function show(message='') {
  version++;
  current=null;
  last=draft.value;
  $('limit').value=String(lab.limit);
  stageButtons.forEach((b,i)=>b.setAttribute('aria-pressed',String(i===lab.stage)));
  $('undo').disabled=!history.length;
  set('message',message);
  set('error','');
  set('basics','可直接使用 '+actions.slice(0,lab.actions.length).join('、')+'。');
  $('locate').hidden=true;
  $('pen').hidden=$('active').hidden=true;
  set('count','');
  try {
    const next=compile(lab,last);
    source=nativeBook(next);
    current=next;
  } catch (e) {
    set('error',e.message+' 原文已留，改好后再核对。');
    if (e.start!==undefined) {
      $('locate').hidden=false;
      $('locate').onclick=()=>{ draft.focus(); draft.setSelectionRange(e.start,e.end); };
    }
    return;
  }
  const rows=[...current.dictionary.values()];
  const closed=rows.filter(d=>!d.args.length).map(d=>d.name);
  const open=rows.filter(d=>d.args.length).map(d=>d.name);
  $('pen').hidden=false;
  $('active').hidden=false;
  group($('left'),closed);
  group($('right'),closed,$('right').value || closed[1]);
  if ($('left').value===$('right').value && closed.length>1) $('right').value=closed.find(x=>x!==$('left').value);
  if (closed.length<2) {
    set('pen-plan','先写两个不留空位的字。例如“两东＝追加东，追加东。”和“两西＝追加西，追加西。”');
    $('abstract').disabled=true;
  } else propose();
  $('apply').hidden=!open.length;
  group($('operator'),open);
  showHoles();
  laws();
  compare();
  set('native',source);
  set('native-hint',closed.length?'看“书'+closed[0]+'”怎样在白纸上写出“稿'+closed[0]+'”。“核书'+closed[0]+'”要核对从任意词态照稿执行和直接用这个字是否同答。':'先定义一个不留空位的字。');
}
function rescope(n,s) {
  if (lab.limit===Number(n) && lab.stage===s) return;
  remember();
  if (current && !pinned) prior=current;
  lab=labAt(n,s);
  dirty=true;
  show('换了用途或容量。原句保留，问题已按新范围重算。');
}
draft.oninput=()=>{
  if (!editing) { remember(); if (current && !pinned) prior=current; }
  dirty=editing=true;
  show();
};
draft.onblur=()=>{editing=false;};
$('limit').onchange=()=>rescope($('limit').value,lab.stage);
stageButtons.forEach((b,i)=>b.onclick=()=>rescope(lab.limit,i));
$('reset').onclick=()=>change(compile(lab,sample),{start:true});
$('worked').onclick=()=>change(compile(lab,demo),{start:true,message:'试试换成“还可删末项”。末三问中，哪一问还能成立？'});
$('undo').onclick=()=>{
  if (!history.length) return;
  const old=history.pop();
  ({lab,prior,base,pinned}=old);
  draft.value=old.text;
  dirty=true;
  show();
};
$('pin').onclick=()=>{
  remember();
  pinned=!pinned;
  if (pinned) prior=current;
  show(pinned?'已固定当前稿。':'下次改写或换用途时，将与改动前的稿件对照。');
};
for (const id of ['left','right']) $(id).onchange=propose;
$('split').onchange=()=>{
  if (['连','叠'].includes($('new').value)) $('new').value=$('split').checked?'连':'叠';
  propose();
};
$('new').oninput=propose;
$('operator').onchange=showHoles;
$('called').oninput=()=>{customName=true;fill();};
$('load').onclick=()=>$('file').click();
$('file').onchange=async()=>{
  const file=$('file').files[0],v=version;
  $('file').value='';
  if (!file) return;
  try {
    if (file.size>1500000) throw new Error('稿件过大，请选择本页导出的正文。');
    const next=readNative(await file.text());
    if (v!==version) throw new Error('读文件时原文有改动，请确认手头的稿件再打开。');
    change(next,{start:true,message:'已拿到'+scope(next.lab)+'的词表和 '+next.book.defs.length+' 个新字。可以接着写。'});
  } catch(e) {set('message',e.message+' 当前稿未变。');}
};
$('send').onclick=()=>{save(source,scope(lab)+'-用字写字.wenz');dirty=false;};
$('verify').onclick=()=>save(secondBook(current),scope(lab)+'-接手核对.wenz');
$('note').onclick=()=>{
  const earlier=base!==prior ? '最初接手　'+scope(base.lab)+'\n'+base.text+'\n\n' : '';
  save(earlier+note(current,prior),scope(lab)+'-用字来路.txt');
};
window.addEventListener('beforeunload',e=>{if (dirty) { e.preventDefault(); e.returnValue=true; }});
base=prior=compile(lab,sample);
draft.value=sample;
show();
