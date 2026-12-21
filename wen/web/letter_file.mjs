import {liftLaw} from './letter_lift.mjs';
// The handoff IS the native program. Recover definitions and questions
// from the operative declarations. Require a full regenerated match,
// including the base, writers, and all proofs, before allowing edits.
import {actions,questions,answers} from './word_wenz.mjs';
import {sources,study,scopeGuard,scope} from './word_study.mjs';
import {printBook} from './letter_text.mjs';
import {compile} from './letter_book.mjs';
import {printDefinition,readDefinition,nativeAction} from './letter_native.mjs';
import {strokeChecks} from './letter_check.mjs';
import {manuscript} from './letter_script.mjs';
import {proofLines} from './letter_proof.mjs';

const bases = new Map();
function base(lab) {
  const key = scope(lab);
  if (!bases.has(key)) bases.set(key,sources(study(lab.limit,lab.stage)));
  return bases.get(key);
}
const head = '(出 用 透 ';
const sideName = (side,i)=>'待比' + side + i;
const side = (term,name)=>printDefinition({name:'问',args:[],body:[term]}).replace(head+'新字问 ',head+name+' ');
const call = name=>s=>'('+name+' '+s+')';

export function nativeBook(current) {
  const {lab,book,judgments} = current;
  const {terms} = base(lab);
  if (!book.defs.length && !judgments.length) return terms;
  const lines = [terms.slice(0,-3),...book.defs.map(printDefinition)];
  for (const [k,{claim}] of judgments.entries()) {
    lines.push(side(claim.left,sideName('甲',k+1)),side(claim.right,sideName('乙',k+1)));
  }
  lines.push(manuscript(lab,book.defs,book.claims));
  for (const [k,{test}] of judgments.entries()) {
    lines.push(liftLaw(current,k+1)?.source ?? proofLines(lab,k+1,call(sideName('甲',k+1)),call(sideName('乙',k+1)),test));
  }
  return lines.join('\n')+'\n)\n';
}

// A separate consumer checks the original rows, and compares values of
// type 笔稿 against the independent substitution performed by the reader.
// Equality of the resulting states alone wouldn't detect a missing stroke.
export function secondBook(current) {
  const {lab,judgments} = current;
  const lines = [base(lab).checks.slice(0,-3),scopeGuard(lab,'核接手起点')];
  lines.push(strokeChecks(current));
  judgments.forEach(({claim,test},k)=>{
    const i = k+1;
    const {left,right} = claim;
    if (!test) {
      lines.push('(出 律 藏 接用' + i + ' (理) ([表 : 词态]) : ((@ 同 1) 词态 ' +
        nativeAction(left,'表') + ' ' + nativeAction(right,'表') + ') := (核同用' + i + ' 表))');
      return;
    }
    const act = (path,init)=>path.reduce((s,a)=>call(actions[a])(s),init);
    for (const [which,expr,answer] of [['甲',left,test.left],['乙',right,test.right]]) {
      const mid = nativeAction(expr,act(test.prefix,'起点'));
      const value = call(questions[test.question])(act(test.suffix,mid));
      lines.push('(出 律 藏 接异答' + which + i + ' (理) () : ((@ 同 1) 读值 ' + value + ' ' +
        answers[answer] + ') := 核异答' + which + i + ')');
    }
  });
  return lines.join('\n')+'\n)\n';
}

export function readNative(text) {
  if (typeof text !== 'string' || text.length > 500000) throw new Error('请用本页的原生正文，最多 50 万字符。');
  const raw = text.replace(/\r\n/gu,'\n');
  const hint = /^  \(构 ([二三四])格(末读|双读|可删)空表 /mu.exec(raw);
  if (!hint) throw new Error('缺少具名的起点。请选“名与实”的词表或本页的原生正文。');
  const lab = study('二三四'.indexOf(hint[1])+2,['末读','双读','可删'].indexOf(hint[2])).now;
  const {terms} = base(lab);
  if (terms === raw) return compile(lab,'');
  if (!raw.startsWith(terms.slice(0,-2))) throw new Error('基础词表与这里的容量或动作不符，不能沿用本页的核对。');
  const lines = raw.slice(terms.length-2).split('\n');
  const defs = [],claims = [];
  let offset = 0;
  while (lines[offset]?.startsWith(head+'新字')) {
    if (defs.length >= 24) throw new Error('原生正文超过 24 个新字。');
    defs.push(readDefinition(lines[offset++]));
  }
  function term(which) {
    const prefix = head+sideName(which,claims.length+1)+' ';
    const line = lines[offset++];
    if (!line?.startsWith(prefix)) throw new Error('请核对同一问的左右两式，缺了“' + which + '”。');
    const d = readDefinition(head+'新字问 '+line.slice(prefix.length));
    if (d.args.length || d.body.length !== 1) throw new Error('问句每边须给一个填好空位的字。');
    return d.body[0];
  }
  while (lines[offset]?.startsWith(head+'待比')) {
    if (claims.length >= 8) throw new Error('原生正文超过 8 个问句。');
    claims.push({left:term('甲'),right:term('乙')});
  }
  const current = compile(lab,printBook({defs,claims}));
  if (nativeBook(current) !== raw) throw new Error('字、笔稿、证明或格式与重写的整篇不同。请保留原件，核对来源。本页只接自己的规范稿。');
  return current;
}
