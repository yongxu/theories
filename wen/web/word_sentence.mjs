// A small editor for a form, not a new .wenz grammar. Each occurrence of
// 填 can independently mean append or replace. A reading starts at the blank.
import {scope,scopeGuard} from './word_study.mjs';
import {actions,answers,questions} from './word_wenz.mjs';
import {halls,reads,verbs,showForm,showMoves} from './word_form.mjs';

const short = ['填东馆','填西馆'];
export const sentence = (steps,q) => [...steps, reads[q]].join('，') + '。';
const path = (lab,moves) => moves.reduce((s,a)=>lab.machine.step[s][a],0);

export function parseUse(text) {
  const tokens = text.trim().replace(/[。.]$/u,'').trim().split(/\s*[,，、]\s*|\s+/u);
  const end = tokens.pop();
  let q = reads.indexOf(end);
  if (q < 0) q = questions.indexOf(end);
  if (q < 0) throw new Error('末尾请写“读首项”或“读末项”。');
  if (tokens.length > 8) throw new Error('一次最多八步，末尾另加一个读法。');
  const free = [];
  const steps = tokens.map((token,i)=>{
    const fill = short.findIndex(s=>token === s || token === s.slice(0,-1));
    if (fill >= 0) {
      free.push({at:i,append:fill});
      return short[fill];
    }
    let a = verbs.indexOf(token);
    if (a < 0) a = actions.indexOf(token);
    if (token === '删末项') a = 5;
    if (a < 0) throw new Error('第 ' + (i+1) + ' 步还读不懂。请核对下方可用的写法。');
    return verbs[a];
  });
  return {q,steps,free};
}

export function interpret(lab,text) {
  const {q,steps,free} = parseUse(text);
  if (!lab.questions[q]) throw new Error('这里还不能读首项。请选择“也读首项”，或把末句改为“读末项”。');
  if (steps.some(s=>verbs.indexOf(s) >= lab.actions.length)) throw new Error('这里还不能删末项。请选择“还可删末项”。');
  const variants = Array.from({length:2 ** free.length},(_,mask)=>{
    const moves = steps.map(s=>verbs.indexOf(s));
    free.forEach(({at,append},j)=>{ moves[at] = append + ((mask>>j)&1)*2; });
    const state = path(lab,moves);
    return {moves,state,value:lab.machine.read[state][q]};
  });
  // An edge of the Boolean cube witnesses a sensitive occurrence. If no
  // edge has unequal endpoints, the whole cube agrees by connectivity.
  const uses = free.map(({at,append},j)=>{
    const bit = 1 << j;
    const i = variants.findIndex(({value},k)=>!(k & bit) && value !== variants[k+bit].value);
    return {at,append,pair:i < 0 ? null : [variants[i],variants[i+bit]]};
  });
  const outcomes = lab.questions.map((_,k)=>[...new Set(variants.map(v=>lab.machine.read[v.state][k]))]);
  return {steps,q,variants,uses,outcomes};
}

export function clarify(parsed,at,replace) {
  const item = parsed.uses.find(x=>x.at === at);
  if (!item || typeof replace !== 'boolean') throw new Error('请指定原句中一处仍未确定的“填”。');
  const next = parsed.steps.slice();
  next[at] = verbs[item.append + (replace ? 2 : 0)];
  return sentence(next,parsed.q);
}

export function usageSource(parsed,lab) {
  // Emit concrete readings separately. An unresolved phrase is never
  // silently compiled as its first concrete expansion.
  const lines = ['(子 逐句复读',scopeGuard(lab,'核逐句起点')];
  for (const [i,{moves,value}] of parsed.variants.entries()) {
    const form = moves.reduce((s,a)=>'(' + actions[a] + ' ' + s + ')','起点');
    const expr = '(' + questions[parsed.q] + ' ' + form + ')';
    lines.push('(出 律 藏 核读法' + (i+1) + ' (理) () : ((@ 同 1) 读值 ' + expr + ' ' +
      answers[value] + ') := ((@ 同反 1) 读值 ' + answers[value] + '))');
  }
  return lines.join('\n') + ')\n';
}

// Distinguish 'enough for this sentence' from 'safe to use later'.
export function stillOpen(lab,parsed) {
  const seen = new Map();
  for (const v of parsed.variants) {
    const a = seen.get(v.value);
    if (!a) seen.set(v.value,v);
    else if (lab.learned.of[a.state] !== lab.learned.of[v.state]) {
      const test = lab.learned.distinguish(a.state,v.state);
      const plan = (test.actions.length ? showMoves(test.actions) + '，再' : '直接') + reads[test.question];
      const forms = [a.state,v.state].map(i=>showForm(lab.states[i]));
      return {forms,states:[a.state,v.state],test, message:'「' + forms[0] + '」和「' + forms[1] + '」在这句都答' +
        halls[v.value] + '。' + plan + '，却分别答' + halls[test.left] + '和' + halls[test.right] + '。'};
    }
  }
  return null;
}

function evidence(parsed,lab) {
  const lines = [];
  for (const {at,pair} of parsed.uses) {
    const label = '第 ' + (at+1) + ' 步　' + parsed.steps[at];
    if (!pair) lines.push(label + '　只改这一处，总是同答。');
    else lines.push(label + '　只改这一处就可能改答。',...pair.map(v=>
      '  ' + sentence(v.moves.map(a=>verbs[a]),parsed.q) + '  →  ' + halls[v.value]));
  }
  parsed.outcomes.forEach((values,q)=>lines.push(reads[q] + '可能得到 ' + values.map(x=>halls[x]).join('、')));
  const fork = stillOpen(lab,parsed);
  if (fork) lines.push('接着用还有分歧。' + fork.message);
  return lines;
}

export function usageNote(origin,parsed,now) {
  const lines = ['从空表核对填写顺序', '原稿（' + scope(origin.lab) + '）　' + JSON.stringify(origin.text),
    '每个未定的“填”独立试追加和只填。只比较所写末句。'];
  const current = sentence(parsed.steps,parsed.q);
  if (current !== origin.text || scope(origin.lab) !== scope(now)) {
    try { lines.push(...evidence(interpret(origin.lab,origin.text),origin.lab)); }
    catch (error) { lines.push('原稿在原用途下未能复读。' + error.message); }
  }
  lines.push('按当前选择读作（' + scope(now) + '）　' + current,...evidence(parsed,now));
  lines.push('逐句复读稿把当前 ' + parsed.variants.length + ' 种具体走法分开核对。用词本意由作者决定。');
  return lines.join('\n')+'\n';
}
