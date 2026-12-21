import {actions} from './word_wenz.mjs';
import {compile,steps,ref,extend} from './letter_book.mjs';
import {buildForm} from './word_form.mjs';
import {scope,term} from './word_study.mjs';
import {parseBook,printClaim,printDef} from './letter_text.mjs';
import {slotLaw} from './across_slot.mjs';
import {bridge,allLaws} from './across_bridge.mjs';

export const starter = [
  '两东＝追加东，追加东。','两西＝追加西，追加西。','叠（甲）＝甲，甲。',
  '四东＝叠（两东）。','收（甲）＝甲，清空。',
  '两东 和 叠（追加东） 同用吗？','两西 和 叠（追加西） 同用吗？',
  '四东 和 只填东 同用吗？','叠（四东） 和 叠（只填东） 同用吗？',
  '收（四东） 和 收（只填东） 同用吗？',
].join('\n');
export const startBook = ()=>compile(buildForm(4,1),starter);

function clock(size) {
  return {label:size+' 拍循环',states:Array.from({length:size},(_,i)=>'第'+(i+1)+'拍'),
    verbs:['进一拍','退一拍','回第一拍'],
    step:Array.from({length:size},(_,i)=>[(i+1)%size,(i+size-1)%size,0]),
    defaults:[[0],[1],[0],[1],[2],[1]],unit:'拍位',
    rule:'只比最后停在哪一拍。默认把追加东、只填东都译为进一拍。试听可听见过程，拍位相同也可能长短不同。'};
}
function lamp(lock) {
  const states=['熄灭','金灯','青灯'];
  const step=states.map(()=>[1,2,0,1,2]);
  if (lock) { states.push('检修'); step.push([3,3,0,1,2]); }
  return {label:lock?'灯有检修位':'指示灯',states,step,unit:'灯态',
    verbs:['点金灯','点青灯','关灯','强制金灯','强制青灯'],
    defaults:[[0],[1],[3],[4],[2],[]],
    rule:'只看最后灯态。默认把追加译成点灯、只填译成强制点灯。' +
      (lock?'检修位可作起点，普通点灯不改变它。强制点灯或关灯都能解除检修。从熄灭开始到不了检修位。':'三种灯态都能从熄灭到达。')};
}
const cards={label:'复习卡盒',states:['新卡','明日','三日后','一周后'],unit:'所在盒',
  verbs:['进一盒','退一盒','回新卡盒'],defaults:[[0],[1],[2,0],[2,1],[2],[1]],
  step:[[1,0,0],[2,0,0],[3,1,0],[3,2,0]],
  rule:'只看卡片放在哪个盒。进退到边界就停。只填默认先回到新卡盒，再进或退。这里没有测量记忆或学习效果。'};
export const worlds = new Map([
  ['三拍',clock(3)],['四拍',clock(4)],['卡盒',cards],['灯台',lamp(false)],['检修',lamp(true)],
]);

export function walk(world,path,start=0) {
  return path.reduce((s,a)=>world.step[s][a],start);
}
export const describe = (world,path)=>path.map(i=>world.verbs[i]).join('，')||'不动';
export const translate = (map,path)=>path.flatMap(a=>map[a]);
export const pure = d=>d.args.length>0 && !d.unused.length && d.path.every(a=>a<0);
export function inquiry(current,key,mapping) {
  const world=worlds.get(key);
  if (!world) throw new Error('请选已有的新用法。');
  const {lab,judgments,book}=current;
  if (!book.defs.length && !judgments.length) throw new Error('请至少写一个字或一个同用问题。');
  const inputs=mapping??world.defaults.slice(0,lab.actions.length);
  if (!Array.isArray(inputs) || inputs.length!==lab.actions.length ||
      [...inputs].some(p=>!Array.isArray(p)||p.length>4||[...p].some(a=>!Number.isInteger(a)||a<0||a>=world.verbs.length))) {
    throw new Error('每个旧动作都要明确给出译法，每次最多四步。不动也要写明。');
  }
  const map=inputs.map(p=>[...p]);
  const src=lab.learned.classes.map(([s])=>lab.machine.step[s].map(t=>lab.learned.of[t]));
  const dest=world.step.map((_,s)=>map.map(p=>walk(world,p,s)));
  const link=bridge(src,dest);
  const laws=allLaws(src,dest);
  // This is a separate check on every listed starting state. A proof that
  // covers just the image cannot stand in for it, nor can testing state 0.
  const results=judgments.map(({claim,a,b,test},k)=>{
    const left=translate(map,a.path),right=translate(map,b.path);
    const rows=world.states.map((_,i)=>[walk(world,left,i),walk(world,right,i)]);
    const diff=rows.findIndex(([x,y])=>x!==y);
    const old=!test, same=diff<0;
    const follows=old && link.ok;
    if ((old && laws.ok && !same) || (follows && link.map.some(s=>rows[s][0]!==rows[s][1]))) {
      throw new Error('逐步翻译和各起点的实算不合，暂不下结论。');
    }
    return {i:k+1,claim,old,left,right,rows,diff,same,follows,borrowed:follows&&link.onto};
  });
  const slots=[...current.dictionary.values()].filter(d=>pure(d)&&d.args.length===1).map(d=>({
    name:d.name,n:d.path.length,old:slotLaw(src,d.path.length),translated:slotLaw(dest,d.path.length),
    local:slotLaw(world.step,d.path.length),
  }));
  return {current,key,world,map,src,dest,link,laws,slots,results};
}

export function verdict({world},r) {
  const left=r.old?'原来同用，':'原来有分歧，';
  if (r.borrowed) return left+'每一步都能对上，全部新起点都能借原证。';
  if (r.same) return left+(r.follows?'只能借到部分起点。在全部起点另验，也都同答。':'换到这里，逐个起点另证同答。');
  const [a,b]=r.rows[r.diff];
  return left+(r.follows?'原证只覆盖能对应到的起点。':'')+'从“'+world.states[r.diff]+'”开始，左边到“'+
    world.states[a]+'”，右边到“'+world.states[b]+'”。';
}

const route = path=>steps({path});
export function reasoning({link,laws,current,world}) {
  const target=s=>world.states[s];
  const lines=[];
  if (link.ok) {
    lines.push(link.onto?'从两边的起点出发，每一步都能对上。每个新起点都有来源。':
      '从两边的起点出发，每一步都能对上。原来能到的地方却盖不到“'+
      link.preimage.flatMap((s,i)=>s===null?[target(i)]:[]).join('、')+'”。');
  } else {
    lines.push('不能只看一个旧名就给出唯一的新位置。从默认起点走“'+route(link.left.path)+'”和“'+
      route(link.right.path)+'”，原来都到“'+term(current.lab,link.source)+'”。译后分别到“'+
      target(link.left.end)+'”和“'+target(link.right.end)+'”。');
  }
  if (laws.ok) lines.push('全部有限写法在原处共有 '+laws.count+' 种不同作用。每种作用译后仍然唯一，每对原来同用的旧动作串，按这套译法在所有新起点仍同用。');
  else lines.push('有一对在所有旧起点作用相同的写法。“'+route(laws.left.path)+'”和“'+route(laws.right.path)+
    '”从新起点“'+target(laws.start)+'”开始，分别到“'+target(laws.left.end)+'”和“'+target(laws.right.end)+'”。');
  return lines;
}

export function record(x) {
  const {current,world,map,results}=x;
  const lines=['让同一个字换个地方用　'+scope(current.lab)+' → '+world.label,world.rule,
    '这些译法是本次约定，不替作者认定两件事有同样的意义。','\n原稿',current.text,'\n逐步译法'];
  map.forEach((p,i)=>lines.push(actions[i]+' → '+describe(world,p)));
  lines.push('\n哪些字可抽离原处的动作？');
  for (const d of current.dictionary.values()) {
    if (d.args.length) lines.push(printDef(d)+'　'+(pure(d)?'只需传入动作，可在任意状态类型上用。':
      '仍有固定动作或没用到的空位。暂不作为通用写法。'));
  }
  for (const {outer,inner,k,r,n} of powers(current)) {
    lines.push('再造'+outer+' 用 通'+inner+'。将重复 '+r+' 次的方法再作用 '+k+' 次，从零数到 '+n+'。');
  }
  for (const slot of x.slots) lines.push(...slotText(x,slot));
  lines.push('\n先逐题重算');
  for (const r of results) {
    lines.push('第 '+r.i+' 问　'+printClaim(r.claim),verdict(x,r),'左　'+describe(world,r.left),'右　'+describe(world,r.right));
    r.rows.forEach(([a,b],i)=>lines.push(world.states[i]+' → '+world.states[a]+' / '+world.states[b]));
  }
  lines.push('\n再看能否整套带走',...reasoning(x),
    '逐步对应检查的是从两边指定起点出发的状态。全体同用律比较每个动作串对所有起点的作用。前一项不成立，后一项仍可能成立。',
    '原生稿核具体的翻译、可传的证明和逐题证据。穷尽作用的搜索由网页完成。');
  return lines.join('\n')+'\n';
}

// Lift the actual template one level. Applying the inner r-fold iteration
// k times to a step gives r^k steps. Keep the native numeral display small.
export function powers(current) {
  const unary=[...current.dictionary.values()].filter(d=>pure(d)&&d.args.length===1);
  const probes=[];
  for (const d of unary) for (const method of unary) {
    const n=method.path.length**d.path.length;
    if (n<=32 && d.path.length<=8 && probes.length<12) {
      probes.push({outer:d.name,inner:method.name,k:d.path.length,r:method.path.length,n});
    }
  }
  return probes;
}

// Promote a counterexample to an ordinary, editable question. This allows
// the next reader to change a definition or a mapping and ask it again.
export function addChallenge(x) {
  const {laws,current}=x;
  if (laws.ok) throw new Error('本次翻译保留了所有同用律，没有这一类反例。');
  const matches=(p,q)=>p.join()===q.join();
  if (current.judgments.some(({a,b})=>[ [a,b],[b,a] ].some(([s,t])=>
    matches(s.path,laws.left.path)&&matches(t.path,laws.right.path)))) throw new Error('这对写法已在问题里。');
  const defs=[];
  function side({path},base) {
    if (path.length===1) return ref(actions[path[0]]);
    const prior=[...current.dictionary.values()].find(d=>!d.args.length && matches(d.path,path));
    if (prior) return ref(prior.name);
    const name=[...('甲乙丙丁戊己庚辛壬癸')].map(c=>base+c).find(n=>!current.dictionary.has(n));
    if (!name) throw new Error('请先给反例的动作串另取名字。');
    defs.push({name,args:[],body:path.map(a=>ref(actions[a]))});
    return ref(name);
  }
  const claim={left:side(laws.left,'追问左'),right:side(laws.right,'追问右')};
  const result=inquiry(extend(current,defs,[claim]),x.key,x.map);
  const check=result.results.at(-1);
  if (!check.old || check.same) throw new Error('写回后没有复现原分歧。');
  return result;
}

export function slotExample() {
  return inquiry(compile(buildForm(2,0),'叠（甲）＝甲，甲。\n叠（追加东） 和 追加东 同用吗？'),
    '三拍',[[2,0],[2,1],[2,0],[2,1],[2]]);
}

export function slotText(x,s) {
  const {current,world}=x;
  function answer(test,kind) {
    if (test.ok) return test.count+' 种作用都成立。';
    const {path,start,once,repeated}=test;
    const state=i=>kind===0 ? term(current.lab,i) : world.states[i];
    const input=kind===2 ? describe(world,path) : route(path);
    return '填入“'+input+'”，从“'+state(start)+'”出发，做一次到“'+state(once)+'”，用这个字到“'+state(repeated)+'”。';
  }
  return [s.name+'（甲）和甲总能互换吗？','填任意旧动作串　'+answer(s.old,0),
    '只填由旧处译来的动作串　'+answer(s.translated,1),'填新处任意动作串　'+answer(s.local,2)];
}

// Leave the rest of the source intact, including the old questions. In
// particular a new operator must not shadow an old name or a primitive.
export function addMethod(x,line) {
  const {defs,claims}=parseBook(line);
  if (defs.length!==1 || claims.length) throw new Error('请写一条带空位的定义。');
  const current=extend(x.current,defs,[]);
  const d=current.dictionary.get(defs[0].name);
  if (!pure(d)) throw new Error('请只用空位或已抽出的写法。每个空位都要真正用到。');
  return inquiry(current,x.key,x.map);
}
