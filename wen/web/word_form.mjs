// A stated editing policy around two real readers. URLSearchParams does
// not impose our window or implement our undo rule.
import {readForm} from './trace_examples.mjs';
import {atoms,readAtom} from './trace_atoms.mjs';
import {classify} from './word_classes.mjs';
import {actionNames,compareWords} from './word_actions.mjs';

export const halls = ['空表','东馆','西馆'];
export const verbs = ['追加东馆','追加西馆','只填东馆','只填西馆','清空','撤去末项'];
export const reads = ['读末项','读首项'];
export const stages = ['只读末项','也读首项','还可删末项'];
export const showForm = word => word.map(v=>halls[v]).join(' → ') || '空表';
export const showMoves = moves => moves.map(a=>verbs[a]).join('，再') || '不动';

export function edit(word,action,limit) {
  const params = new URLSearchParams(word.map(v => ['馆',halls[v]]));
  if (action === 4) params.delete('馆');
  else if (action === 5) return word.slice(0,-1);
  else if (action === 2 || action === 3) params.set('馆',halls[action-1]);
  else if (action === 0 || action === 1) params.append('馆',halls[action+1]);
  else throw new RangeError('未知的填法。');
  return params.getAll('馆').slice(-limit).map(name=>halls.indexOf(name));
}

const answer = (word,q) => word.length === 0 ? 0 :
  readForm(word.map(v=>halls[v]),q === 0 ? 'folded' : 'direct') ? 1 : 2;

// Spell a state by observable answers, never by its discovery order.
// The program that discovers the partition does not see this convention.
export function readingName(machine,limit,stage,s) {
  const {read,step} = machine;
  const key = ['','东','西'];
  if (!read[s][0]) return '空表';
  if (!stage) return '末' + key[read[s][0]];
  let name = stage === 1 ? '首序' : '倒读';
  for (let k = 0; k < limit && read[s][0]; k++) {
    name += key[read[s][stage === 1 ? 1 : 0]];
    s = step[s][stage === 1 ? 0 : 5];
  }
  return name;
}

export function buildForm(limit,stage) {
  if (![2,3,4].includes(limit) || ![0,1,2].includes(stage)) throw new RangeError('请选本页列出的容量和用途。');
  const states = [[]];
  for (const w of states) if (w.length < limit) states.push([...w,1],[...w,2]);
  const ids = new Map(states.map((w,i)=>[w.join(','),i]));
  const actions = verbs.slice(0,stage === 2 ? 6 : 5);
  const questions = reads.slice(0,stage ? 2 : 1);
  const machine = {
    step:states.map(w=>actions.map((_,a)=>ids.get(edit(w,a,limit).join(',')))),
    read:states.map(w=>questions.map((_,q)=>answer(w,q))),
  };
  const learned = classify(machine);
  const labels = learned.classes.map(([s])=>readingName(machine,limit,stage,s));
  if (new Set(labels).size !== labels.length ||
      states.some((_,s)=>labels[learned.of[s]] !== readingName(machine,limit,stage,s))) {
    throw new Error('按读数取的名字与实际可分的情形不符。');
  }
  return {limit,stage,states,machine,learned,labels,actions,questions,names:actionNames(machine,learned)};
}

// Reuse the previous event questions, with no access to the new observations.
export function oldReadings(left,right) {
  const words = [left,right].map(w=>w.map(v=>halls[v]));
  return atoms(words).map(atom=>({atom,values:words.map(w=>readAtom(atom,w))}));
}

export function compare(lab,kind,i,j) {
  const {machine,learned,actions} = lab;
  if (kind === 'state') {
    const test = learned.distinguish(i,j);
    if (!test) return null;
    return {prefix:[],suffix:test.actions,question:test.question,left:test.left,right:test.right};
  }
  if (kind !== 'verb') throw new TypeError('请比较两张表或两种填法。');
  const term = a => a === actions.length ? [] : [a];
  return compareWords(machine,learned,term(i),term(j));
}

// Replay witnesses against the operations themselves, outside the quotient.
export function enact(lab,kind,i,j,test) {
  const run = (w,moves) => moves.reduce((s,a)=>edit(s,a,lab.limit),w);
  const prior = run([],test.prefix);
  return [i,j].map((id,k) => {
    const start = kind === 'state' ? lab.states[id] : id === lab.actions.length ? prior : edit(prior,id,lab.limit);
    const end = run(start,test.suffix);
    const value = answer(end,test.question);
    if (value !== (k ? test.right : test.left)) throw new Error('重放与学出的判断不一致。');
    return {start,end,value};
  });
}

// The empty word always remains the empty word. Its numerical index can
// change when a genuinely new primitive is admitted.
export function revisions(before,now) {
  if (before.limit !== now.limit || before.stage > now.stage) throw new Error('请在相同容量下逐步增加用途。');
  function links(oldNames,current,relabel) {
    const groups = oldNames.classes.map(members=>({
      members, into:[...new Set(members.map(i=>current.of[relabel(i)]))],
    }));
    const parents = new Set(groups.flatMap(g=>g.into));
    if (groups.reduce((n,g)=>n+g.into.length,0) !== parents.size) throw new Error('新用途丢失了旧区别。');
    return groups;
  }
  const states = links(before.learned,now.learned,i=>i);
  const actions = links(before.names,now.names,i=>i === before.actions.length ? now.actions.length : i);
  return {states,actions};
}
