import {isName} from './letter_text.mjs';
import {reserved} from './letter_book.mjs';

// Generalize the expanded word, keeping each occurrence of a slot linked
// to the same action. A primitive would need its own interpretation in 境.
export function shapeLines(d) {
  const {name,args,path} = d ?? {};
  if (!Array.isArray(args) || !args.length || args.length > 3) {
    throw new Error('请选一个留有一至三个空位的字。');
  }
  const names = [name,...args];
  if (!names.every(n=>isName(n) && !reserved.includes(n)) || new Set(names).size !== names.length) {
    throw new Error('请核对字名和空位名，避开重名和已有动作。');
  }
  if (!Array.isArray(path) || path.length > 64) throw new Error('请给出至多 64 步的展开。');
  for (const k of path) {
    if (!Number.isInteger(k) || k < -args.length) throw new Error('请核对展开中的空位编号。');
    if (k >= 0) throw new Error('展开后仍有固定动作。换到另一处前，请把它也留作空位。');
  }
  const unused = args.filter((_,i)=>!path.includes(-i-1));
  if (unused.length) throw new Error('展开后没用到空位“' + unused.join('、') + '”。请先核对定义。');

  const slots = args.map(s=>'位' + s);
  const binders = type=>[...slots.map(s=>`[${s} : (箭 ${type} ${type})]`),`[原 : ${type}]`].join(' ');
  const apply = (f,input)=>'(' + [f,...slots,input].join(' ') + ')';
  const define = (f,body)=>`(出 用 透 ${f} (理) ([境 : (型 零)] ${binders('境')}) : 境 := ${body})`;
  const lines = [];
  // As in the stroke checker, keep long words below the skin's depth limit.
  const size = 16;
  let value = '原';
  for (let i = 0; i < path.length; i += size) {
    const body = path.slice(i,i+size).reduce((x,k)=>`(${slots[-k-1]} ${x})`,'原');
    if (path.length <= size) value = body;
    else {
      const part = '通段' + name + (i/size+1);
      lines.push(define(part,body));
      value = apply(part + ' 境',value);
    }
  }
  lines.push(define('通' + name,value));

  // The source declaration still calls earlier words. Check the expansion
  // against those calls at arbitrary arguments, without choosing examples.
  const original = apply('新字' + name,'原');
  const lifted = apply('通' + name + ' 词态','原');
  lines.push(`(出 律 藏 核通${name} (理) (${binders('词态')}) : ((@ 同 1) 词态 ${lifted} ${original}) :=`,
    `  ((@ 同反 1) 词态 ${original}))`);

  // For a unary word the state can itself be an action, and the step
  // can be any method for constructing an action from another action.
  if (slots.length === 1) {
    lines.push(`(出 用 透 再造${name} (理) ([境 : (型 零)] [法 : (箭 (箭 境 境) (箭 境 境))] [步 : (箭 境 境)]) : (箭 境 境) :=`,
      `  (通${name} (箭 境 境) 法 步))`);
  }
  return lines.join('\n');
}
