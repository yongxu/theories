import {ref,extend,reserved,steps} from './letter_book.mjs';
import {printDef,printClaim} from './letter_text.mjs';
import {abstractPair} from './letter_pen.mjs';
import {actions} from './word_wenz.mjs';
import {shorter} from './letter_short.mjs';

export function extract(current,left,right,name,split) {
  const {dictionary} = current;
  const result = abstractPair(dictionary.get(left),dictionary.get(right),name,split,[...reserved,...dictionary.keys()]);
  const claims = [left,right].map((word,i)=>({left:ref(word),right:i ? result.right : result.left}));
  const next = extend(current,[result.def],claims);
  if (next.judgments.slice(-2).some(j=>j.test || j.a.path.join()!==j.b.path.join())) {
    throw new Error('代回原例时有动作改变。原稿仍在。');
  }
  return {next,lines:[printDef(result.def),...claims.map(printClaim)]};
}

// Give each new name an independent meaning before looking for shortcuts.
// Only propose an extra equation. Never rewrite the original by the result.
export function shortcut(current,name) {
  const d = current.dictionary.get(name);
  if (!d || d.args.length) return null;
  const path = shorter(current.lab,d.path);
  if (path === null) return null;
  let right = path.length===1 ? actions[path[0]] : null;
  for (const other of current.dictionary.values()) {
    if (!right && !other.args.length && other.path.join()===path.join()) right = other.name;
  }
  const defs = [];
  if (!right) {
    right = '简' + name.slice(0,7);
    for (const c of '甲乙丙丁戊己庚辛壬癸') {
      if (!current.dictionary.has(right)) break;
      right = '简' + name.slice(0,6) + c;
    }
    if (current.dictionary.has(right)) throw new Error('请先给“' + steps({path}) + '”取个未用的名字。');
    defs.push({name:right,args:[],body:path.map(i=>ref(actions[i]))});
  }
  const claim = {left:ref(name),right:ref(right)};
  if (current.book.claims.some(c=>printClaim(c)===printClaim(claim))) return null;
  const next = extend(current,defs,[claim]);
  if (next.judgments.at(-1).test) throw new Error('缩写没有通过独立的前后文核对，保留原字。');
  return {next,lines:[...defs.map(printDef),printClaim(claim)],path};
}

export function fillWord(current,name,f,args) {
  const def = {name,args:[],body:[ref(f,...args.map(a=>ref(a)))]};
  const next = extend(current,[def],[]);
  return {next,lines:[printDef(def)],expanded:steps(next.dictionary.get(name))};
}
