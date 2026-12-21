import {actions} from './word_wenz.mjs';
import {isName} from './letter_text.mjs';

// Use the path computed by simultaneous substitution, independently of the
// native writer. Negative entries apply a slot to the paper written so far.
function append(path,slots,allowed,paper) {
  for (const k of path) {
    if (!Number.isInteger(k) || k < -slots.length || k >= allowed.length) {
      throw new Error('请核对逐笔展开中的动作和空位编号。');
    }
    const stroke = k < 0 ? slots[-k-1] : '笔' + allowed[k];
    paper = `(${stroke} ${paper})`;
  }
  return paper;
}

export function strokeChecks({lab,dictionary,judgments=[]}) {
  const lines = [];
  const allowed = actions.slice(0,lab.actions.length);
  function check({name,args,path},internal=false) {
    if ((!internal && !isName(name)) || !Array.isArray(args) || !Array.from(args).every(isName) || !Array.isArray(path)) {
      throw new Error('请核对逐笔稿的名字、空位和步骤。');
    }
    const slots = args.map(arg=>'笔位' + arg);
    const binders = [...slots.map(s=>`[${s} : (箭 笔稿 笔稿)]`),'[纸 : 笔稿]'].join(' ');
    const apply = (writer,paper)=>'(' + [writer,...slots,paper].join(' ') + ')';
    const open = slots.length > 0;
    const actual = open ? apply('书' + name,'纸') : '稿' + name;
    let expected = open ? '纸' : '白纸';
    // A 64-stroke literal exceeds the skin's nesting limit. Keep each
    // segment open over both the slots and the paper from earlier segments.
    const size = 16;
    if (path.length <= size) {
      expected = append(path,slots,allowed,expected);
    } else {
      for (let i = 0; i < path.length; i += size) {
        const segment = '逐笔段' + name + (i/size+1);
        const body = append(path.slice(i,i+size),slots,allowed,'纸');
        lines.push(`(出 用 透 ${segment} (理) (${binders}) : 笔稿 := ${body})`);
        expected = apply(segment,expected);
      }
    }
    lines.push(`(出 律 藏 核逐笔${name} (理) (${open ? binders : ''}) : ((@ 同 1) 笔稿 ${actual} ${expected}) := ((@ 同反 1) 笔稿 ${expected}))`);
  }
  for (const def of dictionary.values()) check(def);
  judgments.forEach(({a,b},i)=>{
    check({name:'待比甲'+(i+1),args:[],path:a.path},true);
    check({name:'待比乙'+(i+1),args:[],path:b.path},true);
  });
  return lines.join('\n');
}
