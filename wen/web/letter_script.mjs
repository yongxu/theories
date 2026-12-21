import {isName} from './letter_text.mjs';
import {actions} from './word_wenz.mjs';

// Each constructor adds the last stroke. Even a step that leaves every
// observable answer unchanged is still present in the manuscript.
function alphabet(allowed) {
  return [
    '(出 体 透 笔稿 笔稿归 (理) () : (型 零)',
    '  (构 白纸 () : 笔稿)',
    ...allowed.map(a => `  (构 笔${a} ([前稿 : 笔稿]) : 笔稿)`),
  ].join('\n') + ')\n' + [
    '(出 用 透 照行 (理) ([稿 : 笔稿] [原 : 词态]) : 词态 :=',
    '  ((@ 笔稿归 1) (函 ([_ : 笔稿]) 词态) 原',
    ...allowed.map(a => `    (函 ([_ : 笔稿] [至此 : 词态]) (${a} 至此))`),
    '    稿))',
  ].join('\n');
}

// An argument is itself a writer. Leave its paper open until the receiving
// word applies it. In particular, 叠（两东） refers to 书两东, not to 稿两东.
function writer({name,args,body}, known) {
  const scope = new Map(known);
  const binders = [];
  for (const slot of args) {
    if (!isName(slot) || actions.includes(slot) || scope.has(slot)) throw new Error('请给空位取一个未用的名字。');
    scope.set(slot, {head:'笔参' + slot, arity:0});
    binders.push(`[笔参${slot} : (箭 笔稿 笔稿)]`);
  }
  binders.push('[纸 : 笔稿]');
  function write({name,args}, paper) {
    const target = scope.get(name);
    if (!target || !Array.isArray(args) || target.arity !== args.length) {
      throw new Error(`请核对「${name}」能否在此使用，空位是否都已填好。`);
    }
    const parts = [target.head];
    for (const arg of args) parts.push(write(arg));
    if (paper !== undefined) parts.push(paper);
    return parts.length === 1 ? target.head : '(' + parts.join(' ') + ')';
  }
  let paper = '纸';
  for (const term of body) paper = write(term,paper);
  return `(出 用 透 书${name} (理) (${binders.join(' ')}) : 笔稿 := ${paper})`;
}

// Insert after the 新字 definitions in the same unit. For each closed word
// the kernel checks both readings at an arbitrary starting state.
export function manuscript(lab,defs,claims=[]) {
  const allowed = actions.slice(0,lab.actions.length);
  const known = new Map(allowed.map(a => [a,{head:'笔' + a,arity:0}]));
  const lines = [alphabet(allowed)];
  for (const def of defs) {
    const {name,args,body} = def;
    if (!isName(name) || actions.includes(name) || known.has(name) || !Array.isArray(args) || !Array.isArray(body)) {
      throw new Error('请核对新字的名字、空位和步骤。');
    }
    lines.push(writer(def,known));
    known.set(name, {head:'书' + name, arity:args.length});
    if (!args.length) {
      lines.push(`(出 用 透 稿${name} (理) () : 笔稿 := (书${name} 白纸))`,
        `(出 律 藏 核书${name} (理) ([原 : 词态]) : ((@ 同 1) 词态 (照行 稿${name} 原) (新字${name} 原)) :=`,
        `  ((@ 同反 1) 词态 (新字${name} 原)))`);
    }
  }
  // Concrete question expressions also have an observable stroke history.
  // A numbered name cannot coincide with any user-defined word.
  claims.forEach(({left,right},i)=>{
    for (const [side,t] of [['甲',left],['乙',right]]) {
      const name='待比'+side+(i+1);
      lines.push(writer({name,args:[],body:[t]},known),
        `(出 用 透 稿${name} (理) () : 笔稿 := (书${name} 白纸))`,
        `(出 律 藏 核书${name} (理) ([原 : 词态]) : ((@ 同 1) 词态 (照行 稿${name} 原) (${name} 原)) :=`,
        `  ((@ 同反 1) 词态 (${name} 原)))`);
    }
  });
  return lines.join('\n');
}
