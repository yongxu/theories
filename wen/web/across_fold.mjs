import {actions} from './word_wenz.mjs';

// Uses 笔稿 and 照行 from the original manuscript. The target actions are
// arbitrary for execution. Only the transport law needs one proof per step.
export function foldLines(lab) {
  const count = lab.actions.length;
  if (count !== 5 && count !== 6) throw new RangeError('笔稿须用五种或六种动作。');
  const allowed = actions.slice(0,count);
  const parameters = ['[境 : (型 零)]',...allowed.map(a=>`[译${a} : (箭 境 境)]`)].join(' ');
  const translations = allowed.map(a=>'译' + a).join(' ');
  const left = paper=>`(换 (照行 ${paper} 原))`;
  const right = paper=>`(随行 境 ${translations} ${paper} (换 原))`;
  const goal = paper=>`((@ 同 1) 境 ${left(paper)} ${right(paper)})`;

  // Each constructor adds the LAST stroke. Commute that stroke at the
  // state reached by the prefix, then apply it to the induction hypothesis.
  function step(a) {
    const x = left('前稿'), y = right('前稿');
    return [
      `    (函 ([前稿 : 笔稿] [前证 : ${goal('前稿')}])`,
      `      ((@ 同传 1) 境 (换 (${a} (照行 前稿 原))) (译${a} ${x}) (译${a} ${y})`,
      `        (保${a} (照行 前稿 原))`,
      `        ((@ 同映 1 1) 境 境 译${a} ${x} ${y} 前证)))`,
    ].join('\n');
  }

  return [
    '(出 用 透 随行 (理)',
    `  (${parameters} [稿 : 笔稿] [初 : 境]) : 境 :=`,
    '  ((@ 笔稿归 1) (函 ([_ : 笔稿]) 境) 初',
    ...allowed.map(a=>`    (函 ([_ : 笔稿] [至此 : 境]) (译${a} 至此))`),
    '    稿))',
    '(出 律 藏 逐笔相随 (理)',
    `  (${parameters} [换 : (箭 词态 境)]`,
    ...allowed.map(a=>`   [保${a} : (全 ([原 : 词态]) ((@ 同 1) 境 (换 (${a} 原)) (译${a} (换 原))))]`),
    `   [稿 : 笔稿] [原 : 词态]) : ${goal('稿')} :=`,
    '  ((@ 笔稿归 零)',
    `    (函 ([前稿 : 笔稿]) ${goal('前稿')})`,
    '    ((@ 同反 1) 境 (换 原))',
    ...allowed.map(step),
    '    稿))',
  ].join('\n');
}
