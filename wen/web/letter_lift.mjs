import {printClaim} from './letter_text.mjs';
import {actions} from './word_wenz.mjs';

const indent = s => '  ' + s.replaceAll('\n','\n  ');

// At each prefix we have either identical terms, or a proof of a = b.
// A repeated slot needs both L(a) = L(b) and the earlier law at b,
// L(b) = R(b). The earlier law is pointwise, so no function equality is used.
function derive(path,from) {
  let a = '原', b = '原', proof = null;
  for (const step of path) {
    const slot = step === -1;
    const f = slot ? '待比甲' + from : actions[step];
    const g = slot ? '待比乙' + from : f;
    const nextA = `(${f} ${a})`, nextB = `(${g} ${b})`;
    if (proof) {
      proof = `((@ 同映 1 1) 词态 词态 ${f} ${a} ${b}\n${indent(proof)})`;
    }
    if (slot) {
      const law = `(核同用${from} ${b})`;
      proof = proof ? `((@ 同传 1) 词态 ${nextA} (${f} ${b}) ${nextB}\n${indent(proof)}\n  ${law})` : law;
    }
    a = nextA;
    b = nextB;
  }
  return proof;
}

export function liftLaw({judgments,dictionary},i) {
  if (!Number.isInteger(i) || i < 2 || judgments[i-1]?.test !== null) return null;
  const {left,right} = judgments[i-1].claim;
  if (left.name !== right.name || left.args.length !== 1 || right.args.length !== 1) return null;
  const def = dictionary.get(left.name);
  if (def?.args.length !== 1 || def.path.length > 8 || !def.path.includes(-1)) return null;
  // Match the actual pair, including nested arguments and their order.
  const pair = printClaim({left:left.args[0],right:right.args[0]});
  const from = judgments.findIndex((j,k)=>k < i-1 && j.test === null && printClaim(j.claim) === pair) + 1;
  if (!from) return null;
  const source = `(出 律 藏 核同用${i} (理) ([原 : 词态]) : ((@ 同 1) 词态 (待比甲${i} 原) (待比乙${i} 原)) :=\n${indent(derive(def.path,from))})`;
  return {source,from,operator:def.name};
}
