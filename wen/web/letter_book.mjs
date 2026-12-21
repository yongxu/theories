import {liftLaw} from './letter_lift.mjs';
// A template is a word in the free monoid on basic actions and numbered
// holes. Positive and zero indices refer to primitives, -1 to the first
// hole, etc. Substitution is simultaneous. Never substitute into the result
// of an earlier substitution at the same level.
import {parseBook,printBook,printClaim,printDef} from './letter_text.mjs';
import {actions,questions} from './word_wenz.mjs';
import {compareWords} from './word_actions.mjs';
import {edit,showForm,halls,reads} from './word_form.mjs';
import {scope} from './word_study.mjs';

export const reserved = [...actions,...questions,'不动','填东','填西'];
export const ref = (name,...args) => ({name,args});
export const worked = '两东＝追加东，追加东。\n两西＝追加西，追加西。\n叠（甲）＝甲，甲。\n四东＝叠（两东）。\n收（甲）＝甲，清空。\n两东 和 叠（追加东） 同用吗？\n两西 和 叠（追加西） 同用吗？\n四东 和 只填东 同用吗？\n叠（四东） 和 叠（只填东） 同用吗？\n收（四东） 和 收（只填东） 同用吗？';
export const sample = '两东＝追加东，追加东。\n两西＝追加西，追加西。\n两东 和 追加东 同用吗？';
const fail = message=>{ throw new Error(message); };

function readEntry(lab,dictionary,def) {
  const {name,args,body} = def;
  const bad = msg=>fail('“' + name + '”里，' + msg);
  const local = new Map();
  const deps = new Set();
  for (const [i,arg] of args.entries()) {
    if (arg===name || local.has(arg) || dictionary.has(arg) || reserved.includes(arg)) {
      bad('空位“' + arg + '”和已有名字相同。请给这个空位另取名字。');
    }
    local.set(arg,-i-1);
  }
  function apply(t) {
    const a = actions.indexOf(t.name);
    const slot = local.get(t.name);
    const target = dictionary.get(t.name);
    if (t.name === name) bad('不能用自己解释自己。请先用已写好的字。');
    if (a >= lab.actions.length) bad('当前不许删末项。请换用途或改写这一步。');
    if (['填东','填西'].includes(t.name)) bad('请把“' + t.name + '”写明是追加还是只填。');
    if (questions.includes(t.name)) bad('读数不能当作动作。请在末尾另写同用的问句。');
    if (!target && a < 0 && !slot) bad('还找不到“' + t.name + '”。请先定义它，再引用。');
    const arity = target?.args.length ?? 0;
    if (arity !== t.args.length) bad('“' + t.name + '”有 ' + arity + ' 个空位，这里给了 ' + t.args.length + ' 个。');
    if (!target) return {path:[slot ?? a],work:1};
    deps.add(t.name);
    const actual = t.args.map(apply);
    return combine(target.path.map(x=>x < 0 ? actual[-x-1] : {path:[x],work:0}),target.work+1);
  }
  // Bound the work even for empty words with repeated, nested calls.
  function combine(parts,work=0) {
    const path = [];
    for (const part of parts) {
      work += part.work;
      if (work > 512 || path.length + part.path.length > 64) {
        bad('展开超过 64 步或 512 次代入。请减少重复。本次没有据此判为同用。');
      }
      path.push(...part.path);
    }
    return {path,work};
  }
  const {path,work} = combine(body.map(apply));
  const unused = args.filter((_,i)=>!path.includes(-i-1));
  return {...def,deps:[...deps],path,work,unused};
}

export function compile(lab,text) {
  const book = parseBook(text);
  const dictionary = new Map();
  for (const def of book.defs) {
    if (reserved.includes(def.name) || dictionary.has(def.name)) fail('“' + def.name + '”已占用。请另取一个名字。');
    dictionary.set(def.name,readEntry(lab,dictionary,def));
  }
  const judgments = book.claims.map((claim,i)=>{
    const side = term=>readEntry(lab,dictionary,{name:'第 ' + (i+1) + ' 问',args:[],body:[term]});
    const a = side(claim.left), b = side(claim.right);
    const test = compareWords(lab.machine,lab.learned,a.path,b.path);
    return {claim,a,b,test,rows:test ? replay(lab,a.path,b.path,test) : []};
  });
  return {lab,text,book,dictionary,judgments};
}

// Re-run the witness on the raw, uncompressed records, including the suffix.
function replay(lab,left,right,test) {
  const run = (xs,path)=>path.reduce((w,a)=>edit(w,a,lab.limit),xs);
  const start = run([],test.prefix);
  return [left,right].map((path,i)=>{
    const mid = run(start,path);
    const end = run(mid,test.suffix);
    const result = end[test.question === 0 ? end.length-1 : 0] ?? 0;
    if (result !== (i ? test.right : test.left)) fail('重走后读数不合，暂不出具结论。');
    return {start,mid,end,result};
  });
}

export const steps = ({path,args})=>path.map(x=>x<0 ? args[-x-1] : actions[x]).join('，') || '不动';
export const sameInk = j=>j.a.path.join()===j.b.path.join();
export function marks(j) {
  return sameInk(j) ? '逐笔相同。两边都写“' + steps(j.a) + '”。' :
    '笔稿不同。左边“' + steps(j.a) + '”，右边“' + steps(j.b) + '”。';
}
export function explain(j) {
  if (!j.test) return '从任一可达的表开始，两边留下同一词态。任意接着做，再问允许的问题，答案都一样。';
  const {prefix,suffix,question} = j.test;
  return '从空表开始，' + (prefix.length ? '先' + steps({path:prefix}) + '，' : '') +
    '分别用这两个写法，' + (suffix.length ? '再都做一遍“' + steps({path:suffix}) + '”，' : '') +
    reads[question] + '。' + j.rows.map(({mid,end,result},k)=>
      (k?'右':'左') + '边留下「' + showForm(mid) + '」' +
      (suffix.length ? '，接着得到「' + showForm(end) + '」' : '') + '，答' + halls[result] + '。').join('');
}

export function revision(prior,current) {
  const lines = [];
  const changed = new Set();
  if (scope(prior.lab)!==scope(current.lab)) lines.push('用途或容量从' + scope(prior.lab) + '换成' + scope(current.lab) + '。');
  for (const [name,was] of prior.dictionary) if (!current.dictionary.has(name)) lines.push('删去“' + was.name + '”。');
  for (const [name,now] of current.dictionary) {
    const old = prior.dictionary.get(name);
    if (!old) { lines.push('新增“' + name + '”。'); changed.add(name); continue; }
    const via = now.deps.filter(d=>changed.has(d));
    const self = printDef(old)!==printDef(now);
    if (!self && !via.length) continue;
    changed.add(name);
    const why = self ? '定义改写' : '引用了' + via.join('、');
    let result;
    if (now.args.length !== old.args.length) result = '空位数已变';
    else if (now.path.join() === old.path.join()) result = '展开次序仍一样';
    else if (now.args.length) result = '展开式改变，具体用法请分别核对';
    else if (old.path.some(a=>a>=current.lab.actions.length)) result = '旧动作超出当前用途';
    else {
      const lab = current.lab;
      const test = compareWords(lab.machine,lab.learned,old.path,now.path);
      result = test ? '在当前用途下已不能通用。左为旧，右为新。' +
        explain({test,rows:replay(lab,old.path,now.path,test)}) : '展开不同，当前用途下依然同答';
    }
    lines.push('“' + name + '”' + why + '，' + result + (result.endsWith('。')?'':'。'));
  }
  const key = j=>printClaim(j.claim);
  const find = (list,j)=>list.find(other=>key(other)===key(j));
  const answer = j=>sameInk(j) ? '逐笔相同，能同用' : j.test ? '笔稿不同，有反例' : '笔稿不同，仍能同用';
  for (const [index,old] of prior.judgments.entries()) {
    const now = find(current.judgments,old);
    if (!now) { lines.push('不再问「' + key(old) + '」原来' + answer(old) + '。'); continue; }
    const was = liftLaw(prior,index+1), is = liftLaw(current,current.judgments.indexOf(now)+1);
    if (was && !is) lines.push('「' + key(old) + '」不再沿用原第 ' + was.from + ' 问。' +
      (now.test ? '这一次有反例。' : '结论还能成立，另按当前每个词态核对。'));
    if (answer(old)!==answer(now) || [...now.a.deps,...now.b.deps].some(d=>changed.has(d)) ||
        scope(prior.lab)!==scope(current.lab)) lines.push('「' + key(old) + '」原来' + answer(old) + '，重算后' + answer(now) + '。');
  }
  for (const now of current.judgments) if (!find(prior.judgments,now)) lines.push('新问「' + key(now) + '」' + answer(now) + '。');
  return lines;
}

export function note(current,prior) {
  const {lab,dictionary,judgments} = current;
  const lines = ['用字写字　' + scope(lab),'表满挤掉最早一项。撤掉末项不恢复挤掉的内容。空表另读。',
    '动作　' + actions.slice(0,lab.actions.length).join('、'),'可问　' + lab.questions.join('、'),
    '同用只保证允许的前后文里读数相同。造字保留原次序，不能用同答猜回作者的写法。'];
  if (prior && (prior.text!==current.text || scope(prior.lab)!==scope(lab))) {
    lines.push('\n接手时　' + scope(prior.lab),prior.text,...prior.judgments.map(j=>printClaim(j.claim) + marks(j) + explain(j)),
      '\n有何改变',...revision(prior,current));
  }
  lines.push('\n这次写下的原文',current.text,'\n逐字展开');
  for (const d of dictionary.values()) {
    lines.push(printDef(d) + '　展开为“' + steps(d) + '”。' + (d.unused.length ? '未用的空位　' + d.unused.join('、') : ''));
  }
  judgments.forEach((j,i)=>{
    const reason=liftLaw(current,i+1);
    lines.push('\n' + printClaim(j.claim),marks(j),explain(j),j.test ?
      '原生稿中可查 核异答甲' + (i+1) + '、核异答乙' + (i+1) : '原生稿中可查 核同用' + (i+1) + '。' +
      (reason ? '借用第 ' + reason.from + ' 问的证明，两边都交给“' + reason.operator + '”。' : '按当前词态逐一核对。'));
  });
  lines.push('\n网页按给定两馆的规则重算。导出的原生稿须另交给《文》核检验。保留旧稿，才能沿修改来路回查。');
  return lines.join('\n')+'\n';
}

// Round-trip the proposed edit through the surface reader before adopting it.
export function extend(current,defs,claims) {
  return compile(current.lab,printBook({defs:[...current.book.defs,...defs],claims:[...current.book.claims,...claims]}));
}
