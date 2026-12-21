import {term} from './word_study.mjs';
import {actions} from './word_wenz.mjs';

// Check every cell, including holes and states unreachable from 境0.
function ids(row,width,bound) {
  return Array.isArray(row) && row.length === width &&
    [...row].every(i=>Number.isInteger(i) && i >= 0 && i < bound);
}

// The primitive steps and their ordered compositions remain executable
// even if two manuscripts with equal source results diverge here.
export function machineLines(lab,target,pathMap,h) {
  const n = target?.length, m = target?.[0]?.length;
  if (!Array.isArray(target) || n < 1 || n > 9 || m > 8 ||
      ![...target].every(row=>ids(row,m,n))) {
    throw new RangeError('新境须有 1 到 9 个状态，每行列出相同的至多 8 个动作，结果须为新境编号。');
  }
  const count = lab.actions.length;
  if (![5,6].includes(count) || !Array.isArray(pathMap) || pathMap.length !== count ||
      ![...pathMap].every(path=>path?.length <= 4 && ids(path,path.length,m))) {
    throw new RangeError('每种原动作须有一条译法，依次写 0 到 4 个新动作编号。');
  }
  const allowed = actions.slice(0,count);
  const translated = allowed.map(a=>'译' + a).join(' ');
  const lines = [
    '(出 体 透 新境 新境归 (理) () : (型 零)',
    ...target.map((_,s)=>`  (构 境${s} () : 新境)`),
  ];
  lines.push(')');
  for (let a = 0; a < m; a++) {
    lines.push(`(出 用 透 步${a} (理) ([初 : 新境]) : 新境 :=`,
      '  (析 初 : (函 ([_ : 新境]) 新境)',
      ...target.map((row,s)=>`    [境${s} () => 境${row[a]}]`), '  ))');
  }
  for (const [i,a] of allowed.entries()) {
    const body = pathMap[i].reduce((s,k)=>`(步${k} ${s})`,'初');
    lines.push(`(出 用 透 译${a} (理) ([初 : 新境]) : 新境 := ${body})`);
  }
  lines.push('(出 用 透 异行 (理) ([稿 : 笔稿] [初 : 新境]) : 新境 :=',
    `  (随行 新境 ${translated} 稿 初))`);
  if (h === null) return lines.join('\n');

  if (!ids(h,lab.labels.length,n)) throw new RangeError('每个词态须对应一个新境编号。');
  const names = lab.labels.map((_,s)=>term(lab,s));
  lines.push('(出 用 透 换境 (理) ([原 : 词态]) : 新境 :=',
    '  (析 原 : (函 ([_ : 词态]) 新境)',
    ...names.map((name,s)=>`    [${name} () => 境${h[s]}]`), '  ))',
    '(出 律 藏 核换起点 (理) () : ((@ 同 1) 新境 (换境 起点) 境0) := ((@ 同反 1) 新境 境0))');
  // Let the kernel reduce both actual programs on every source constructor.
  for (const a of allowed) {
    const left = s=>`(换境 (${a} ${s}))`;
    const goal = s=>`((@ 同 1) 新境 ${left(s)} (译${a} (换境 ${s})))`;
    lines.push(`(出 律 藏 保${a} (理) ([原 : 词态]) : ${goal('原')} :=`,
      `  (析 原 : (函 ([态 : 词态]) ${goal('态')})`,
      ...names.map(name=>`    [${name} () => ((@ 同反 1) 新境 ${left(name)})]`), '  ))');
  }
  const proofs = allowed.map(a=>'保' + a).join(' ');
  lines.push('(出 律 藏 相随 (理) ([稿 : 笔稿] [原 : 词态]) :',
    '  ((@ 同 1) 新境 (换境 (照行 稿 原)) (异行 稿 (换境 原))) :=',
    `  (逐笔相随 新境 ${translated} 换境 ${proofs} 稿 原))`);
  return lines.join('\n');
}
