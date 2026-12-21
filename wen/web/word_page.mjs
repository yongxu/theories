import {el,grid,save} from './page_elements.mjs';
import {verbs,reads,halls,showForm,stages} from './word_form.mjs';
import {study,scope,term,naming,action,caption,comparePair,explainProbe,sources,contextSource,report} from './word_study.mjs';
import {clarify,interpret,parseUse,sentence,stillOpen,usageSource,usageNote} from './word_sentence.mjs';
import {probeName} from './word_wenz.mjs';

const $ = id => document.getElementById(id);
const set = (id,text) => { $(id).textContent = text; };
const buttons = id => [...$(id).children];
const tag = (type,cls,...xs) => { const n = el(type,...xs); n.className = cls; return n; };
const act = (label,fn) => { const b = el('button',label); b.onclick = fn; return b; };
const draft = $('draft'), initial = draft.value;
let lesson, pair, parsed, origin, preset = 0, pending = false, custom = false;
const history = [];
let lastText = initial, editing = false;
const names = values => values.map(v=>halls[v]).join('或');
const kind = () => preset === 1 ? 'verb' : 'state';

function update(text,newExample = false) {
  if (draft.value !== text || newExample) history.push({text:draft.value,origin});
  if (newExample) origin = {text,lab:lesson.now};
  editing = false;
  draft.value = text;
  pending = true;
  read();
}
function read() {
  const {now} = lesson;
  lastText = draft.value;
  $('baseline').hidden = origin.text === draft.value && scope(origin.lab) === scope(now);
  set('original','保留的原稿（' + scope(origin.lab) + '）　' + origin.text);
  $('adopt').disabled = true;
  set('error','');
  $('branches').replaceChildren();
  $('assessment').hidden = true;
  $('undo').disabled = !history.length;
  $('use').disabled = $('note').disabled = true;
  $('switch').disabled = true;
  $('paths').open = false;
  let preview;
  try {
    preview = parseUse(draft.value);
  } catch { /* Show the checked error in the actual scope below. */ }
  if (preview) {
    const next = preview.q ? 0 : 1;
    $('switch').disabled = !now.questions[next];
    set('switch','换成' + reads[next]);
    $('switch').onclick = () => update(sentence(preview.steps,next));
  } else set('switch','换末句');
  try { parsed = interpret(now,draft.value); }
  catch (error) {
    parsed = null;
    set('error',error.message + ' 原稿已保留。');
    return;
  }
  const {q,uses,variants,outcomes} = parsed;
  $('adopt').disabled = false;
  $('assessment').hidden = false;
  $('use').disabled = $('note').disabled = false;
  const active = uses.filter(u=>u.pair);
  const status = $('status');
  status.replaceChildren();
  if (active.length) {
    status.append('第 ',el('strong',active.map(u=>u.at+1).join('、')),' 步的“填”可能改答。');
    if (active.length>1) status.append('先定一处，其他地方可能就不用改了。');
    const other = uses.filter(u=>!u.pair);
    if (other.length) status.append('第 ' + other.map(u=>u.at+1).join('、') + ' 步可以保留原话。');
    for (const {at,append,pair:fork} of active) {
      const cards = fork.map((v,k) => {
        const word = verbs[append+2*k];
        const possible = [...new Set(variants.filter(x=>x.moves[at]===append+2*k).map(x=>x.value))];
        const choose = act('第 ' + (at+1) + ' 步用“' + word + '”',()=>update(clarify(parsed,at,Boolean(k))));
        return tag('div',k ? 'target' : 'source',
          tag('div','caption',word + (k ? ' · 换掉前面的' : ' · 接在后面')),
          el('h3',possible.length===1 ? reads[q] + '，得到' + halls[v.value] : '只定这一步，仍可能读到' + names(possible)),
          el('p','这一例留下　' + showForm(now.states[v.state]) + '　读出' + halls[v.value]),choose);
      });
      if (uses.length > 1 && !(uses.length === 2 && uses[0].at === 0)) {
        $('branches').append(el('small','只改第 ' + (at+1) + ' 步，其余各步照这一种走法。' +
          sentence(fork[0].moves.map(a=>verbs[a]),q)));
      }
      $('branches').append(tag('div','pair',...cards));
    }
  } else {
    status.append('这句读到',el('strong',names(outcomes[q])),'。');
    if (uses.length) status.append('只为回答这句，未定的“填”可以不改。');
  }
  const other = 1-q;
  set('contrast',now.questions[other] ?
    '同样填法，换成' + reads[other] + '，' + (outcomes[other].length === 1 ? '都得到' : '可能得到') +
    names(outcomes[other]) + '。' : '这一步只问末项。换用途前，请保留原表。');
  const fork = stillOpen(now,parsed);
  $('continuation').replaceChildren();
  if (fork) {
    const go = act('用这两张表接着问',()=>{
      selectPair(0,fork.forms);
      $('names').scrollIntoView();
    });
    go.className = 'link';
    $('continuation').append(el('p',fork.message),go);
  }
  set('paths-caption','核对全部 ' + variants.length + ' 种具体走法');
  $('path-grid').replaceChildren(grid(['逐步展开','留下的表',...now.questions],variants.map(v=>
    [v.moves.map(a=>verbs[a]).join('，') || '不动',showForm(now.states[v.state]),...now.machine.read[v.state].map(x=>halls[x])])));
}

function comparison() {
  const {now} = lesson, i = $('a').selectedIndex, j = $('b').selectedIndex;
  pair = comparePair(lesson,kind(),i,j);
  const {previous,scopeNote,why,rows,test} = pair;
  const area = $('witness');
  area.replaceChildren(el('strong',test ? '要分开。' : '可以同名。'),previous);
  if (scopeNote) area.append(el('p',scopeNote));
  area.append(el('p',why));
  if (kind() === 'state') {
    const label = id=>term(now,now.learned.of[id]);
    area.append(el('p','甲叫“' + label(i) + '”，乙' + (label(i) === label(j) ? '也用这个名字。' : '叫“' + label(j) + '”。')));
  }
  rows.forEach(({start,end,value},k)=>area.append(el('div',(k?'乙':'甲') + '　' + showForm(start) +
    (test.suffix.length ? '　变成　' + showForm(end) : '') + '　读出' + halls[value])));
  $('example').disabled = !test;
  const {terms} = sources(lesson);
  const defs = terms.split('\n').filter(line=>lesson.probes.some(p=>line.startsWith('(出 用 透 ' + probeName(p) + ' ')));
  set('code',defs.join('\n') + '\n\n' + (contextSource(lesson,pair) || '当前没有分歧，不出具异答见证。'));
}

function selectPair(id,keep) {
  set('pair-change','');
  custom = false;
  preset = id;
  const {now} = lesson;
  const n = now.limit;
  const initial = id === 1 ? [0,2] : id === 2 ? [1,3] :
    n === 4 ? [18,20] : n === 3 ? [8,10] : [4,6];
  buttons('presets').forEach((b,i)=>b.setAttribute('aria-pressed',String(i===id)));
  for (const [k,key] of ['a','b'].entries()) {
    const count = kind() === 'verb' ? now.actions.length+1 : now.states.length;
    $(key).replaceChildren(...Array.from({length:count},(_,i)=>new Option(caption(now,kind(),i),String(i))));
    $(key).selectedIndex = initial[k];
    $(key).onchange = () => {
      custom = true;
      set('pair-change','');
      buttons('presets').forEach(b=>b.setAttribute('aria-pressed','false'));
      comparison();
    };
  }
  if (keep) {
    const indices = keep.map((value,k)=>[...$(k?'b':'a').options].findIndex(o=>o.text===value));
    if (indices.includes(-1)) set('pair-change','原对照超出当前范围，已换回示例。');
    else {
      custom = true;
      buttons('presets').forEach(b=>b.setAttribute('aria-pressed','false'));
      $('a').selectedIndex = indices[0];
      $('b').selectedIndex = indices[1];
    }
  }
  comparison();
}

function migration() {
  const {old,now,changes} = lesson;
  set('totals','这 ' + now.states.length + ' 张表，' + (old ? '同容量下，“' + stages[old.stage] + '”用 ' + old.learned.classes.length +
    ' 个名字就够。现在' : '') + '要保证此后任意接着做、接着问都不混淆，至少要 ' +
    now.learned.classes.length + ' 个名字。');
  set('naming',naming(now));
  const unchanged = now.names.classes.map(group=>group.map(i=>action(now,i)).join(' / '));
  set('action-map','现在可以互换的动作放在同一组。' + unchanged.join('　·　') +
    (now.stage ? '。同说“填东”，追加与只填已不能处处互换。“填西”同理。原生词表分别写明。' :
      '。原生词表用追加代表“填”的共同作用。不能据此断定作者当初选了追加。'));
  set('loss',old ? '原表仍在，可以重算。若只剩一个旧名，它右边却有多个新名，便不能知道当初是哪一个。' :
    '同名只保证答得出这里允许的问题，不能根据这个名字猜回原表。');
  const body = old ? changes.states.map(({into,members},i)=>
    [term(old,i),into.map(x=>term(now,x)).join('、'),members.length+' 张',into.length===1?'沿用':'待查']) :
    now.learned.classes.map((g,i)=>[term(now,i),g.map(x=>showForm(now.states[x])).join('、')]);
  $('mapping').replaceChildren(grid(old ? ['旧名','可能的新名','原表','去向'] : ['名字','所指的表'],body));
}

function showFeatures() {
  const {now,old,probes,total} = lesson;
  set('need',(old ? '保留旧名，' : '') + '再问哪 ' + probes.length + ' 句就够？');
  set('method','从全部 ' + total + ' 种不同答法中，找出一组最少的固定补问。每次从原表副本重来。取消一项，看哪两张表又会混在一起。');
  const inputs = probes.map(p=>{
    const check = el('input');
    check.type = 'checkbox';
    check.checked = true;
    check.onchange = measure;
    return check;
  });
  function measure() {
    const keys = new Map();
    let collision;
    now.states.forEach((_,i)=>{
      const key = [old?.learned.of[i] ?? 0,...probes.filter((p,k)=>inputs[k].checked).map(p=>p.values[i])].join(',');
      const found = keys.get(key);
      if (found === undefined) keys.set(key,i);
      else if (now.learned.of[found] !== now.learned.of[i]) collision ??= [found,i];
    });
    const area = $('enough');
    area.replaceChildren(el('strong','现在分得出 ' + keys.size + ' 类，需分清 ' + now.learned.classes.length + ' 类。'));
    if (!collision) area.append(' 这组已经够用。导出始终保留整组补问。');
    else {
      const test = now.learned.distinguish(...collision);
      area.append(el('p',collision.map(i=>'「'+showForm(now.states[i])+'」').join('和') +
        '被合并了。' + explainProbe(test) + '，却会分别读出' + halls[test.left] + '和' + halls[test.right] + '。导出始终保留整组补问。'));
    }
  }
  $('features').replaceChildren(...probes.map((p,k)=>el('label',inputs[k],el('span',
    el('strong',explainProbe(p)),el('small','原生《文》里的名字　' + probeName(p))))));
  measure();
}

function setup(stage) {
  const keep = custom ? ['a','b'].map(id=>$(id).selectedOptions[0].text) : null;
  lesson = study(Number($('limit').value),stage);
  origin ??= {text:draft.value,lab:lesson.now};
  buttons('stages').forEach((b,i)=>b.setAttribute('aria-pressed',String(i===stage)));
  set('vocab',lesson.now.actions.join('、') + '。');

  read();
  migration();
  selectPair(preset,keep);
  showFeatures();
}
buttons('stages').forEach((b,i)=>b.onclick=()=>setup(i));
buttons('presets').forEach((b,i)=>b.onclick=()=>selectPair(i));
$('limit').onchange = ()=>setup(lesson.now.stage);
draft.oninput = () => {
  if (!editing) history.push({text:lastText,origin});
  editing = pending = true;
  read();
};
draft.onblur = () => { editing = false; };
$('adopt').onclick = ()=>update(draft.value,true);
$('reset').onclick = ()=>update(initial,true);
$('curve').onclick = ()=>update('填西馆，填东馆，填东馆，' + (lesson.now.stage ? '读首项' : '读末项') + '。',true);
$('repeat').onclick = ()=>update('填东馆，填东馆，' + (lesson.now.stage ? '读首项' : '读末项') + '。',true);
$('undo').onclick = () => { if (history.length) { const last = history.pop(); draft.value = last.text; origin = last.origin; pending = true; read(); } };
const filename = role => scope(lesson.now) + '-' + role;
$('terms').onclick = ()=>save(sources(lesson).terms,filename('词表.wenz'));
$('checks').onclick = ()=>save(sources(lesson).checks,filename('逐行核对.wenz'));
$('use').onclick = ()=>save(usageSource(parsed,lesson.now),filename('逐句复读.wenz'));
$('example').onclick = ()=>save(contextSource(lesson,pair),filename('对照见证.wenz'));
$('note').onclick = ()=>{
  save(usageNote(origin,parsed,lesson.now) + '\n' + report(lesson,pair),filename('核对.txt'));
  pending = false;
};
window.addEventListener('beforeunload',event=>{ if (pending) { event.preventDefault(); event.returnValue=true; } });
setup(1);
