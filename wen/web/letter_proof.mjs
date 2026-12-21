import {term} from './word_study.mjs';
import {actions,answers,questions} from './word_wenz.mjs';

// The two printers refer to the actual definitions in the same unit. Only
// the surrounding context comes from the search for a distinguishing test.
export function proofLines(lab,index,left,right,test) {
  if (!Number.isSafeInteger(index) || index < 1) throw new RangeError('核对编号从一开始。');
  if (test === null) {
    const goal = s => `((@ 同 1) 词态 ${left(s)} ${right(s)})`;
    return [`(出 律 藏 核同用${index} (理) ([原 : 词态]) : ${goal('原')} :=`,
      `  (析 原 : (函 ([态 : 词态]) ${goal('态')})`,
      ...lab.labels.map((_,id) => {
        const name = term(lab,id);
        return `    [${name} () => ((@ 同反 1) 词态 ${left(name)})]`;
      })].join('\n') + '))';
  }

  const {prefix,suffix,question} = test;
  const valid = (i,n) => Number.isInteger(i) && i >= 0 && i < n;
  if (![prefix,suffix].every(path => Array.isArray(path) && [...path].every(a=>valid(a,lab.actions.length))) ||
      !valid(question,lab.questions.length) || ![test.left,test.right].every(i=>valid(i,answers.length)) ||
      test.left === test.right) {
    throw new Error('异答须用当前允许的动作和问题，给出两个不同的读值。');
  }
  const apply = (path,input) => path.reduce((s,a)=>`(${actions[a]} ${s})`,input);
  const start = apply(prefix,'起点');
  function reading(side,word,value) {
    const result = `(${questions[question]} ${apply(suffix,word(start))})`;
    return `(出 律 藏 核异答${side}${index} (理) () : ((@ 同 1) 读值 ${result} ${answers[value]}) := ((@ 同反 1) 读值 ${answers[value]}))`;
  }
  return [reading('甲',left,test.left),reading('乙',right,test.right)].join('\n');
}
