import {atoms,readAtom} from './trace_atoms.mjs';
import {diagnose,title,extend,asSentence} from './trace_distinction.mjs';
import {quote} from './inquiry_note.mjs';
import {truth} from './reason_note.mjs';
import {itemLabel} from './reading_edits.mjs';
import {maxBytes} from './reading.mjs';

export function eventText(table,words) {
  return table.rows.map((row,i) => row.id + '  ' + (!words ? '' :
    words[i].length ? words[i].join(' ') : '∅')).join('\n');
}

// The vertical bar is an explicit cut. Do not learn from, or pass on, a
// suffix written after the outcome. The timing itself needs human review.
export function parseEvents(table,text) {
  if (new TextEncoder().encode(text).length > maxBytes) throw new Error('事件文本不能超过 1 MiB。');
  const byId = new Map();
  for (const line of text.split(/\r?\n/u)) {
    if (!line.trim()) continue;
    const [id,...tokens] = line.split(/[|｜]/u,1)[0].trim().split(/\s+/u);
    if (!table.rows.some(row => row.id === id)) throw new Error('找不到这一行 ' + quote(id) + '。');
    if (byId.has(id)) throw new Error('编号 ' + id + ' 重复。');
    if (!tokens.length) throw new Error('请补 ' + id + ' 的记录。确知没有事件时写 ∅。');
    if (tokens.includes('∅') && tokens.length !== 1) throw new Error('∅ 只用来单独表示没有事件。');
    if (tokens.some(s => s.length > 36 || /[\p{Cc}\p{Cs}]/u.test(s))) throw new Error('事件名请用不超过 36 个字符的短词。');
    byId.set(id,tokens[0] === '∅' ? [] : tokens);
  }
  const words = table.rows.map(({id}) => {
    if (!byId.has(id)) throw new Error('少了编号 ' + id + ' 的记录。');
    return byId.get(id);
  });
  atoms(words);
  return words;
}

export const rowName = (t,i) => quote(itemLabel(t.rows,t.rows[i].id)) + ' [' + t.rows[i].id + ']';
export const pairName = (t,pair) => pair.map(i => rowName(t,i)).join('和');

export function verdict(t,r) {
  if (!r.pairs.length) return '已有的条件能分开所有结果相反的行。若只因短句写不下，不能据此断言缺了条件。';
  if (r.identical) return pairName(t,r.identical) + '连整段事件也相同。只靠这些材料再怎么换算法，也不能同时判对。请查读数、结果或另找消息。';
  if (!r.candidates.length) return '没有一项能在每行读出、又独自分开所有冲突。这里只查出现与否、首次和末次的先后。还可能需要别的问法。';
  if (r.candidates.length === 1) return '在试过的单项里，只有这一项分开全部冲突。还需要另查它是否稳定，能不能在当时取得。';
  if (!r.probe) return '有多种问法留下。只换相邻两步，没找到一种能让各方都查到旧例又给出相反答案的换法。';
  return '暂时保留这 ' + r.candidates.length + ' 项。只换相邻两步，能让它们给出不同答案。';
}

export function testResult(t,{missing,collision}) {
  const reasons = [];
  if (missing >= 0) reasons.push(rowName(t,missing) + '缺少要比较的事件');
  if (collision) reasons.push(pairName(t,collision) + '仍分不开');
  return reasons.join('。') || '每一对都分得开';
}

export function exchangeNote(t,r) {
  const out = [];
  if (r.probe) {
    const {row,at,word,votes} = r.probe;
    out.push('试想把 ' + rowName(t,row) + ' 的第 ' + (at+1) + ' 和第 ' + (at+2) + ' 步对调，保持原读数。',
      word.map(quote).join(' → '));
    votes.forEach((v,i) => out.push(title(r.candidates[i]) + '　与' + rowName(t,v.witness) +
      '同读，因而预期答' + truth(v.answer) + '。'));
    out.push('上述换法只是建议。能否单换这两步，留给实际安排的人核对。');
  }
  return out.join('\n');
}

export function traceNote({claim,words},index,context) {
  const t = claim.bundle.current, r = diagnose(t,words);
  const chosen = r.candidates[index];
  const out = ['缺的那一问',context, '原句　' + quote(claim.sentence),
    '范围　' + quote(t.scope), '观察者　' + quote(t.observer), '结果为是　' + quote(claim.meaning),
    '比较旧表的全部列。两行旧读数相同，结果相反，任何只由旧读数算出的新条件仍会给它们相同的值。',
    '完整旧表里有 ' + r.pairs.length + ' 对冲突。' + (r.pairs.length ? '例如' + pairName(t,r.pairs[0]) + '。' : ''),
    verdict(t,r), '试过 ' + r.tests.length + ' 项，留下 ' + r.candidates.length + ' 项。'];
  for (const test of r.tests) out.push(title(test.atom) + '　' + testResult(t,test));
  if (r.probe) out.push(exchangeNote(t,r));
  if (chosen) {
    out.push('本次选用　' + title(chosen), '各行新读数　' +
    words.map((w,i) => t.rows[i].id + ' ' + truth(readAtom(chosen,w))).join('，'),
    '这一步保留原句和结果。补列单句只保留补列前后两版，新列不自动加入可见列。');
    const {proposal,reverse,result,alone} = asSentence(extend(claim,words,chosen),chosen);
    out.push('另试一句　' + proposal.sentence);
    if (reverse) out.push('这句把新列取反，原句与单独下载的补列单句保持原方向。');
    out.push(result.kind === 'holds' ? '只在给定记录中逐行成立。' : '这句有反例　' + result.counterexamples.join('、') + '。单看新列，' + pairName(t,alone) + '仍分不开。');
  }
  out.push('只核对所给记录。分开旧冲突不保证今后答得对，也不能证明因果。请保留原件和下列记录。',
    '在“缺的那一问”打开对应的原单句，按行核对编号和含义后粘贴下列文字。每行先写编号，再按先后写事前记录。','',
    eventText(t,words));
  return out.join('\n') + '\n';
}
