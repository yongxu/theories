import {readNative} from './letter_file.mjs';
import {readAcross} from './across_file.mjs';
import {printClaim} from './letter_text.mjs';
import {actions} from './word_wenz.mjs';

const slots = ['甲','乙','丙'];

function omission({name,args,unused,path},count,extra) {
  if (!args.length) return '没有空位。请先把想换用的动作留作空位。';
  if (unused.length) return '展开后没有用到空位「'+unused.join('、')+'」。';
  if (args.length+extra.length>slots.length) {
    return '原有 '+args.length+' 个空位，另有 '+extra.length+' 种固定动作。本篇每个字至多留三个空位。';
  }
  if (!extra.length) {
    const fixed = path.find(i=>i>=0);
    if (fixed!==undefined) return '展开后仍有固定动作「'+actions[fixed]+'」，请先把它也改成空位。';
  }
  if (path.length>16) return '展开后有 '+path.length+' 步，本篇每个字至多 16 步。';
  if (!/^[\u4e00-\u9fff]{1,16}$/u.test(name) || slots.includes(name) || /^(恒$|[若先后]|依次行)|而后|[与之]|[皆乎]$/u.test(name)) {
    return '请用一至十六个汉字另取名，避开甲乙丙恒、与、之、而后等句法用字。';
  }
  if (count>=12) return '本篇已收满 12 条定义，请另起一篇。';
}

// The reader has already substituted earlier definitions. Negative indices
// refer to argument positions, independent of spelling and first use.
function sequence([first,...rest]) {
  const step = slots[-first-1];
  if (!rest.length) return step;
  const tail = sequence(rest);
  return '先'+step+'而后'+(rest.length===1 ? tail : '（'+tail+'）');
}

// Compare against the original writer and action, not a second rendering of
// the flattened path. The kernel must check these after both source units.
function backfill(name,original,added,type) {
  const ink = type==='笔稿';
  const args = original.map(s=>'位'+s);
  const binders = args.map(s=>`[${s} : (箭 ${type} ${type})]`);
  const fixed = added.map(a=>ink ? '笔'+a : a);
  const before = `(${ink ? '书' : '新字'}${name} ${args.join(' ')} 原)`;
  const after = `(术${name} ${type} ${[...args,...fixed].join(' ')} 原)`;
  return `(出 律 藏 核回填${type}${name} (理) (${binders.join(' ')} [原 : ${type}]) : ((@ 同 1) ${type} ${after} ${before}) := ((@ 同反 1) ${type} ${before}))`;
}

function convert({dictionary,book},{across,open=false}) {
  const definitions = [], skipped = [], bindings = [], checks = [];
  let opened = false;
  for (const d of dictionary.values()) {
    // Keep argument order. A repeated primitive, including one reached
    // through an earlier word, takes just one new slot at its first use.
    const extra = open ? [...new Set(d.path.filter(i=>i>=0))] : [];
    const reason = omission(d,definitions.length,extra);
    if (reason) {
      skipped.push('「'+d.name+'」'+reason);
      continue;
    }
    const n = d.args.length;
    const args = slots.slice(0,n+extra.length);
    const binder = args.join('、')+(args.length===1 ? '为法' : '皆为法');
    let path = d.path;
    if (open) {
      if (extra.length) opened = true;
      path = path.map(i=>i<0 ? i : -n-1-extra.indexOf(i));
      const added = extra.map(i=>actions[i]);
      const map = d.args.map((a,i)=>'第'+(i+1)+'位沿用原空位「'+a+'」');
      map.push(...added.map((a,i)=>'第'+(n+i+1)+'位回填「'+a+'」'));
      bindings.push('「'+d.name+'」'+map.join('，')+'。');
      for (const type of ['笔稿','词态']) checks.push(backfill(d.name,args.slice(0,n),added,type));
    }
    definitions.push('凡'+binder+'，'+sequence(path)+'，谓之'+d.name+'。');
  }
  for (const [i,claim] of book.claims.entries()) {
    skipped.push('原问 '+(i+1)+'「'+printClaim(claim)+'」同用与否取决于原词表的动作和读法，请在新篇中另写所问。');
  }
  if (across) skipped.push('「'+across.key+'」的译法和证明留在原稿。换用时须按新处的动作和起点重判。');
  if (!dictionary.size && !book.claims.length) skipped.push('原稿只有基础词表，没有带空位的定义。');
  const text = ['篇曰承前。',...definitions].join('\n');
  if (!open) return {text,skipped};
  if (!opened) {
    throw new Error('没有可另留空位的固定动作。请选既有空位又有固定动作的字。'+skipped.join('\n'));
  }
  return {text,skipped,bindings,bridge:['(子 回填',...checks,')',''].join('\n')};
}

export function fromLetters(source) {
  const across = typeof source==='string' && source.startsWith('(子 换用') ? readAcross(source) : null;
  return convert(across ? across.current : readNative(source),{across});
}

export function openActions(source) {
  return convert(readNative(source),{open:true});
}
