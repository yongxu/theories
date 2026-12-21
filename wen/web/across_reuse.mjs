import {term} from './word_study.mjs';

const goal=(a,b,s)=>`((@ 同 1) 新境 (异行 ${a} ${s}) (异行 ${b} ${s}))`;

// Prove once, for a pair of arbitrary manuscripts and a reason the two
// agree. First follow 甲 backwards, then use that reason and follow 乙.
export function transferLines(lab,preimage) {
  if (!Array.isArray(preimage) || !preimage.length ||
      [...preimage].some(s=>s!==null && (!Number.isSafeInteger(s) || s<0 || s>=lab.labels.length))) {
    throw new Error('请按新境次序填写原词态编号，缺少原像处填 null。');
  }
  const args='[甲 : 笔稿] [乙 : 笔稿] [据 : (全 ([表 : 词态]) ((@ 同 1) 词态 (照行 甲 表) (照行 乙 表)))]';
  const pair=s=>goal('甲','乙',s);
  const follow=`(出 律 藏 随稿 (理) (${args} [原 : 词态]) : ${pair('(换境 原)')} :=
  ((@ 同传 1) 新境 (异行 甲 (换境 原)) (换境 (照行 甲 原)) (异行 乙 (换境 原))
    ((@ 同对 1) 新境 (换境 (照行 甲 原)) (异行 甲 (换境 原)) (相随 甲 原))
    ((@ 同传 1) 新境 (换境 (照行 甲 原)) (换境 (照行 乙 原)) (异行 乙 (换境 原))
      ((@ 同映 1 1) 词态 新境 换境 (照行 甲 原) (照行 乙 原) (据 原))
      (相随 乙 原))))`;
  if (preimage.includes(null)) return follow;
  const family=`(函 ([态 : 新境]) ${pair('态')})`;
  return [follow,`(出 律 藏 借稿 (理) (${args} [初 : 新境]) : ${pair('初')} :=`,
    `  (析 初 : ${family}`,
    ...preimage.map((s,t)=>{
      const original=term(lab,s);
      return `    [境${t} () => ((@ 同延 1) 新境 ${family}
      (换境 ${original}) 境${t} ((@ 同反 1) 新境 境${t}) (随稿 甲 乙 据 ${original}))]`;
    })].join('\n')+'))';
}

// Instantiate with the actual proof. The native kernel must check that
// running each manuscript still agrees with the corresponding old action.
export function reuseLines({judgments},i,preimage) {
  if (!Number.isSafeInteger(i) || i<1 || judgments[i-1]?.test!==null) {
    throw new Error('请给出从一开始、在原稿中已证同用的问句编号。');
  }
  const a='稿待比甲'+i,b='稿待比乙'+i,args=a+' '+b+' 核同用'+i;
  const lines=[`(出 律 藏 随律${i} (理) ([原 : 词态]) : ${goal(a,b,'(换境 原)')} := (随稿 ${args} 原))`];
  if (!preimage.includes(null)) lines.push(
    `(出 律 藏 借律${i} (理) ([初 : 新境]) : ${goal(a,b,'初')} := (借稿 ${args} 初))`);
  return lines.join('\n');
}
