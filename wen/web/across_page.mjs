import {el,grid,save} from './page_elements.mjs';
import {actions} from './word_wenz.mjs';
import {scope} from './word_study.mjs';
import {printClaim,printTerm,printDef} from './letter_text.mjs';
import {nativeBook,readNative} from './letter_file.mjs';
import {acrossBook,readAcross} from './across_file.mjs';
import {worlds,inquiry,startBook,walk,describe,verdict,reasoning,record,addChallenge,
  powers,pure,slotExample,slotText,addMethod} from './across_world.mjs';

const $=id=>document.getElementById(id);
const set=(id,text)=>{ $(id).textContent=text; };
const button=(label,fn)=>{const b=el('button',label);b.onclick=fn;return b;};
const option=(label,i)=>new Option(label,String(i));
const box=(className,...parts)=>{const n=el('div',...parts);n.className=className;return n;};
const scroll=table=>{const n=box('scroll',table);n.tabIndex=0;return n;};
const keep=[];
let x,index=2,start=0,source,dirty=false,serial=0,audio;

function stop() {
  if (audio) {audio.close().catch(()=>{});audio=null;}
  set('sound','');
}
async function listen(positions) {
  stop();
  try {
    const ctx=new AudioContext();
    audio=ctx;
    await ctx.resume();
    if (audio!==ctx) return;
    const at=ctx.currentTime+.04;
    positions.forEach((p,i)=>{
      const osc=ctx.createOscillator(),env=ctx.createGain(),t=at+i*.31;
      osc.frequency.value=p===0 ? 880 : 396+p*52;
      env.gain.setValueAtTime(.0001,t);
      env.gain.exponentialRampToValueAtTime(.085,t+.005);
      env.gain.exponentialRampToValueAtTime(.0001,t+.14);
      osc.connect(env);env.connect(ctx.destination);
      osc.start(t);osc.stop(t+.15);
      if (i===positions.length-1) osc.onended=()=>{if (audio===ctx) stop();};
    });
    set('sound','每步落下时响一声。拍头较高，起点不响。');
  } catch {stop();set('sound','当前浏览器无法试听。可按图读出拍位。');}
}

function track(side,t,path,end,no) {
  const rhythm=x.world.unit==='拍位';
  let pos=start;
  const route=[start];
  for (const a of path) {pos=walk(x.world,[a],pos);route.push(pos);}
  const lead=el('div',el('strong',printTerm(t)),el('small',side+'　'+path.length+' 步'));
  const ticks=box('ticks');
  if (route.length<=16) {
    for (const p of route) ticks.append(box('step',rhythm ? String(p+1):x.world.states[p]));
  } else ticks.append(el('small','从'+x.world.states[start]+'走 '+path.length+' 步。展开查看全部经过。'));
  const dest=box('end',el('small','停在'),el('strong',x.world.states[end]));
  if (rhythm && path.length && path.length<=16) lead.append(button('听'+side,()=>listen(route.slice(1))));
  const more=el('details',el('summary',side+'的动作'),el('p',describe(x.world,path)),el('p',route.map(p=>x.world.states[p]).join(' → ')));
  if (path.length<=4) lead.append(el('small',describe(x.world,path)));
  else lead.append(more);
  return box(no?'track no':'track',lead,ticks,dest);
}
const resultName=r=>r.borrowed?'借用原证':r.same?'换处另证':'新处有分歧';
function draw() {
  stop();
  const r=x.results[index];
  $('which').value=String(index);
  $('start').value=String(start);
  $('counter').hidden=true;
  $('rows').replaceChildren();
  $('rows').parentElement.hidden=!r;
  if (!r) {
    set('title','本稿没有同用问题。');
    set('pair','请在「用字写字」补一个问题，再交给这里。下方仍可查其他动作串。');
    set('judgment','');
    return;
  }
  set('title',printClaim(r.claim));
  const [a,b]=r.rows[start];
  $('pair').replaceChildren(track('左边',r.claim.left,r.left,a,a!==b),track('右边',r.claim.right,r.right,b,a!==b));
  $('judgment').replaceChildren(el('strong',a===b?'这里同答。':'这里不同。'),verdict(x,r));
  $('counter').hidden=r.same || a!==b;
  $('counter').onclick=()=>{start=r.diff;draw();};
  $('rows').append(grid(['从哪里开始','左边到','右边到','是否同答'],r.rows.map(([l,r],k)=>
    [x.world.states[k],x.world.states[l],x.world.states[r],l===r?'同':'异'])));
}

function mapping() {
  const {world,map}=x;
  const rows=map.map((path,i)=>{
    const row=box('tools mapline',el('strong',actions[i]));
    function replace(p) {
      const next=map.slice();next[i]=p;
      update(inquiry(x.current,x.key,next),index,start);
    }
    if (!path.length) row.append(el('span','不动'));
    path.forEach((a,k)=>{
      const pick=el('select',...world.verbs.map(option));
      pick.value=String(a);
      pick.setAttribute('aria-label',actions[i]+' 第'+(k+1)+'步');
      pick.onchange=()=>replace(path.map((v,j)=>j===k?Number(pick.value):v));
      const remove=button('删',()=>replace(path.filter((_,j)=>j!==k)));
      remove.className='link';
      remove.setAttribute('aria-label','删去'+actions[i]+'第'+(k+1)+'步');
      row.append(pick,remove);
    });
    if (path.length<4) row.append(button('添一步',()=>replace([...path,0])));
    return row;
  });
  $('map').replaceChildren(...rows);
  $('matrix').replaceChildren(grid(['初态',...world.verbs],world.step.map((row,i)=>[world.states[i],...row.map(p=>world.states[p])])));
}
function whole() {
  const {results,laws}=x;
  const count=results.filter(r=>r.same).length;
  set('count',results.length ? '这 '+results.length+' 问中有 '+count+' 问在新处同答。别的写法呢？':'没有列出问题，也能先问所有写法。');
  $('all').hidden=!results.length;
  $('all').replaceChildren(scroll(grid(['原来问的句子','原处','新处','重走'],results.map((r,i)=>[printClaim(r.claim),
    r.old?'同用':'有分歧',resultName(r),button('第 '+(i+1)+' 问',()=>{
      index=i;start=r.same?0:r.diff;draw();$('which').scrollIntoView({block:'center'});
    })]))));
  const [one,two]=reasoning(x);
  $('reason').replaceChildren(box('panel'+(x.link.ok?'':' warn'),el('strong','同一个旧词态，能确定新状态吗？'),el('p',one)),
    box('panel'+(laws.ok?'':' warn'),el('strong','任意两个同用的旧动作串，译后还能互换吗？'),el('p',two)));
  $('write').hidden=true;
  set('why','');
  if (!laws.ok) try {
    const next=addChallenge(x);
    $('write').hidden=false;
    $('write').onclick=()=>{
      update(next,next.results.length-1,next.results.at(-1).diff,'已把这对动作串作为新问加入这份稿。原文件不变。');
      $('title').scrollIntoView({block:'center'});
    };
  } catch (e) {set('why',e.message);}
}
function methods() {
  const defs=[...x.current.dictionary.values()];
  const abstract=defs.filter(pure), fixed=defs.filter(d=>d.args.length && !pure(d));
  const nodes=abstract.map(d=>el('p',printDef(d)+'　可换成任意状态类型上的动作。'));
  if (!nodes.length) nodes.push(el('p','本稿还没有只用空位造出的字。'));
  powers(x.current).forEach(({outer,inner,k,r,n})=>{
    nodes.push(box('panel',el('strong','把“'+inner+'”交给“'+outer+'”　'+r+' 的 '+k+' 次方是 '+n),
      el('p','让重复 '+r+' 次的办法作用 '+k+' 次。把所得动作从零开始做，数到 '+n+'。'),
      el('code','(再造'+outer+' 数 (通'+inner+' 数) 数继 数零)')));
  });
  $('methods').replaceChildren(...nodes);
  $('fixed').replaceChildren(...fixed.map(d=>el('p',printDef(d)+(d.unused.length ? '有空位未用。':'还要解释固定的动作。'))));
  $('fixed').parentElement.hidden=!fixed.length;
  $('slots').replaceChildren(...x.slots.map(s=>{
    const [label,...rows]=slotText(x,s);
    return box('panel'+(s.local.ok?'':' warn'),el('strong',label),...rows.map(line=>el('p',line)));
  }));
}

function update(next,i=index,s=0,msg='',remember=true) {
  const raw=acrossBook(next);
  if (remember && x) {
    keep.push({x,index,start});
    if (keep.length>32) keep.shift();
  }
  serial++;
  x=next;source=raw;
  index=Math.max(0,Math.min(i,x.results.length-1));start=s;
  const {current,world}=x;
  set('scope',scope(current.lab)+'　'+current.book.defs.length+' 字 · '+current.book.claims.length+' 问');
  set('text',current.text);
  set('source',source);
  set('rule',world.rule);
  set('msg',msg);
  set('result','');
  $('undo').disabled=!keep.length;
  for (const b of $('worlds').children) b.setAttribute('aria-pressed',String(b.dataset.key===x.key));
  $('start').replaceChildren(...world.states.map(option));
  $('which').replaceChildren(...x.results.map((r,k)=>option('第 '+r.i+' 问 · '+resultName(r),k)));
  $('which').disabled=!x.results.length;
  draw();mapping();whole();methods();
  dirty=serial>1;
}
for (const [key,w] of worlds) {
  const b=button(w.label,()=>{
    if (x.key===key) return;
    update(inquiry(x.current,key),index,0,'已换用“'+w.label+'”的默认译法。可退回上一次。');
  });
  b.dataset.key=key;
  $('worlds').append(b);
}
$('read').onclick=()=>{ $('original').hidden=!$('original').hidden;set('read',$('original').hidden?'看原稿':'收起原稿'); };
$('which').onchange=()=>{index=Number($('which').value);draw();};
$('start').onchange=()=>{start=Number($('start').value);draw();};
$('restore').onclick=()=>update(inquiry(x.current,x.key),index,start);
$('add').onclick=()=>{
  try {
    const next=addMethod(x,$('formula').value);
    update(next,index,start);
    set('result','已经写入“'+next.current.book.defs.at(-1).name+'”。下载原稿可把它带回去继续用。');
  } catch (e) {set('result',e.message+' 原稿未改。');}
};
$('beyond').onclick=()=>{
  update(slotExample(),0,0,'试例用二格末读的旧字，配一套特别的译法。点退回可恢复原稿。');
  $('slots').scrollIntoView({block:'center'});
};
$('reset').onclick=()=>update(inquiry(startBook(),'三拍'),2);
$('undo').onclick=()=>{
  const old=keep.pop();
  if (old) update(old.x,old.index,old.start,'退回上次的译法和原稿。',false);
};
$('open').onclick=()=>$('file').click();
$('file').onchange=async()=>{
  const f=$('file').files[0],v=serial;
  $('file').value='';
  if (!f) return;
  try {
    if (f.size>2400000) throw new Error('文件太大。');
    const raw=await f.text();
    if (v!==serial) throw new Error('读取时手上的稿件已变，请重新打开。');
    const complete=raw.startsWith('(子 换用');
    const next=complete ? readAcross(raw) : inquiry(readNative(raw),'三拍');
    update(next,0,0,complete?'已按正文中的译法重算。':'已接原稿，先试三拍循环的默认译法。');
  } catch (e) {set('msg',e.message+' 当前稿未替换。');}
};
$('save').onclick=()=>{save(source,x.key+'-换用.wenz');dirty=false;};
$('note').onclick=()=>save(record(x),x.key+'-换用.txt');
$('base').onclick=()=>save(nativeBook(x.current),scope(x.current.lab)+'-用字写字.wenz');
window.addEventListener('beforeunload',e=>{if (dirty) {e.preventDefault();e.returnValue=true;}});
update(inquiry(startBook(),'三拍'),2);
