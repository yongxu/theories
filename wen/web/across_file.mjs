import {nativeBook,readNative,secondBook} from './letter_file.mjs';
import {actions} from './word_wenz.mjs';
import {proofLines} from './letter_proof.mjs';
import {term} from './word_study.mjs';
import {foldLines} from './across_fold.mjs';
import {machineLines} from './across_machine.mjs';
import {transferLines,reuseLines} from './across_reuse.mjs';
import {shapeLines} from './across_shape.mjs';
import {inquiry,worlds,pure,powers} from './across_world.mjs';

const state=i=>'境'+i;
const eq=(type,a,b)=>'((@ 同 1) '+type+' '+a+' '+b+')';
const refl=(type,a)=>'((@ 同反 1) '+type+' '+a+')';
function verify(name,type,expr,goal) {
  return '(出 律 藏 '+name+' (理) () : '+eq(type,expr,goal)+' := '+refl(type,goal)+')';
}
const run=(paper,s)=>'(异行 '+paper+' '+s+')';
const ink=path=>path.reduce((x,a)=>'(笔'+actions[a]+' '+x+')','白纸');

function resultLines(x,r) {
  const lines=[], {i}=r;
  if (r.follows) lines.push(reuseLines(x.current,i,x.link.preimage));
  const a='稿待比甲'+i,b='稿待比乙'+i;
  if (r.same && !r.borrowed) {
    const goal=s=>eq('新境',run(a,s),run(b,s));
    lines.push('(出 律 藏 另证'+i+' (理) ([初 : 新境]) : '+goal('初')+' :=',
      '  (析 初 : (函 ([位 : 新境]) '+goal('位')+')',
      ...r.rows.map(([end],s)=>'    ['+state(s)+' () => '+refl('新境',state(end))+']'), '  ))');
  }
  // Pin the independently computed outcomes, even on a borrowed proof.
  for (const [s,[left,right]] of r.rows.entries()) {
    lines.push(verify('异地甲'+i+'从'+s,'新境',run(a,state(s)),state(left)),
      verify('异地乙'+i+'从'+s,'新境',run(b,state(s)),state(right)));
  }
  return lines.join('\n');
}

function witnessLines({current,laws,link}) {
  const lines=[];
  if (!link.ok) {
    for (const [name,side] of [['左',link.left],['右',link.right]]) {
      const paper=ink(side.path);
      lines.push(verify('旧名'+name,'词态','(照行 '+paper+' 起点)',term(current.lab,link.source)),
        verify('分路'+name,'新境',run(paper,'境0'),state(side.end)));
    }
  }
  if (!laws.ok) {
    const a=ink(laws.left.path),b=ink(laws.right.path);
    // The source editor accepts at most eight questions. Keep 9 for
    // the independently discovered pair, without editing the source.
    lines.push(proofLines(current.lab,9,s=>'(照行 '+a+' '+s+')',s=>'(照行 '+b+' '+s+')',null),
      verify('破例甲','新境',run(a,state(laws.start)),state(laws.left.end)),
      verify('破例乙','新境',run(b,state(laws.start)),state(laws.right.end)));
  }
  return lines;
}
const oldHeader='(子 词的用法\n';
const mark='(出 用 透 随行 (理)\n';

export function acrossBook(x) {
  const {current,key,world,map,link,results}=x;
  const source=nativeBook(current);
  const lines=['(子 换用'+key,source.slice(oldHeader.length,-3),foldLines(current.lab),
    secondBook(current).split('\n').slice(1,-2).join('\n'),
    machineLines(current.lab,world.step,map,link.ok?link.map:null)];
  if (link.ok) lines.push(transferLines(current.lab,link.preimage));
  for (const d of current.dictionary.values()) if (pure(d)) lines.push(shapeLines(d));
  for (const [i,{outer,inner,n}] of powers(current).entries()) {
    const exp='(再造'+outer+' 数 (通'+inner+' 数) 数继 数零)';
    lines.push(verify('核造法'+(i+1),'数',exp,'(数继 '.repeat(n)+'数零'+')'.repeat(n)));
  }
  for (const {name,local} of x.slots) if (!local.ok) {
    const {path,start,once,repeated}=local;
    const expr=path.reduce((v,a)=>'(步'+a+' '+v+')','初');
    const method='试填'+name;
    lines.push('(出 用 透 '+method+' (理) ([初 : 新境]) : 新境 := '+expr+')',
      verify('核单用'+name,'新境','('+method+' '+state(start)+')',state(once)),
      verify('核换用'+name,'新境','(通'+name+' 新境 '+method+' '+state(start)+')',state(repeated)));
  }
  lines.push(...results.map(r=>resultLines(x,r)),...witnessLines(x),')','');
  return lines.join('\n');
}

// Read back the executable translations, with no second source of truth.
// Reject the entire file if any executable declaration or proof differs.
export function readAcross(text) {
  if (typeof text!=='string' || text.length>800000) throw new Error('只接本页或用字写字的原生正文，最多八十万字符。');
  const raw=text.replace(/\r\n/gu,'\n');
  const title=/^\(子 换用([\u4e00-\u9fff]{2})\n/u.exec(raw);
  if (!title || !worlds.has(title[1])) throw new Error('请选本页生成的换用正文。');
  const offset=raw.indexOf(mark);
  if (offset<0) throw new Error('缺少解释笔稿的“随行”。');
  const current=readNative(oldHeader+raw.slice(title[0].length,offset)+')\n');
  const map=actions.slice(0,current.lab.actions.length).map(a=>{
    const start='(出 用 透 译'+a+' (理) ([初 : 新境]) : 新境 := ';
    const i=raw.indexOf(start);
    if (i===-1) throw new Error('缺了“'+a+'”的译法。');
    const line=raw.slice(i+start.length,raw.indexOf('\n',i));
    return Array.from(line.matchAll(/\(步([0-7]) /gu),m=>Number(m[1])).reverse();
  });
  const x=inquiry(current,title[1],map);
  if (acrossBook(x)!==raw) throw new Error('逐笔重写与原文件不合。请保留原件，查明改动。这里只接本页的规范稿。');
  return x;
}
