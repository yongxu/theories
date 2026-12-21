import {readNative} from './letter_file.mjs';
import {readAcross} from './across_file.mjs';
import {printClaim} from './letter_text.mjs';
import {actions} from './word_wenz.mjs';

const slots = ['甲','乙','丙'];

function omission({name,args,unused,path},count) {
  if (!args.length) return '没有空位。请先把想换用的动作留作空位。';
  if (args.length>slots.length) return '本篇每个字至多留三个空位。';
  if (unused.length) return '展开后没有用到空位「'+unused.join('、')+'」。';
  const fixed = path.find(i=>i>=0);
  if (fixed!==undefined) return '展开后仍有固定动作「'+actions[fixed]+'」，请先把它也改成空位。';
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

export function fromLetters(source) {
  const across = typeof source==='string' && source.startsWith('(子 换用') ? readAcross(source) : null;
  const {dictionary,book} = across ? across.current : readNative(source);
  const definitions = [], skipped = [];
  for (const d of dictionary.values()) {
    const reason = omission(d,definitions.length);
    if (reason) {
      skipped.push('「'+d.name+'」'+reason);
      continue;
    }
    const args = slots.slice(0,d.args.length).join('、');
    const binder = args+(d.args.length===1 ? '为法' : '皆为法');
    definitions.push('凡'+binder+'，'+sequence(d.path)+'，谓之'+d.name+'。');
  }
  for (const [i,claim] of book.claims.entries()) {
    skipped.push('原问 '+(i+1)+'「'+printClaim(claim)+'」同用与否取决于原词表的动作和读法，请在新篇中另写所问。');
  }
  if (across) skipped.push('「'+across.key+'」的译法和证明留在原稿。换用时须按新处的动作和起点重判。');
  if (!dictionary.size && !book.claims.length) skipped.push('原稿只有基础词表，没有带空位的定义。');
  return {text:['篇曰承前。',...definitions].join('\n'),skipped};
}
