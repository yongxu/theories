import {applyMethod} from './method_apply.mjs';
import {contrastBindings} from './method_contrast.mjs';
import {unfoldMethod} from './method_words.mjs';
import {quote} from './inquiry_note.mjs';
import {itemLabel} from './reading_edits.mjs';

export const truth = value => value === null ? '未知' : value ? '是' : '否';
export const term = (table, id) => table.columns.some(c => c.id === id)
  ? quote(itemLabel(table.columns, id)) : '已移除的列 [' + id + ']';
export const caseName = (table, id) => quote(itemLabel(table.rows, id));

export function testReadings(method, table, bindings, permitted) {
  if (bindings.length < 1 || bindings.length > 2) throw new Error('请选一种或两种接法。');
  const trials = bindings.map(binding => {
    const rows = applyMethod(method, table, binding, permitted);
    const correct = rows.filter(r => r.status === 'correct').length;
    const wrong = rows.filter(r => r.status === 'wrong').length;
    return {binding, rows, correct, wrong, undetermined: rows.length - correct - wrong};
  });
  const witness = bindings.length === 2
    ? contrastBindings(method, table, bindings[0], bindings[1], permitted) : null;
  return {trials, witness};
}

export function trialSummary({rows, correct, wrong, undetermined}) {
  const details = [correct + ' 件判对'];
  if (wrong) details.push(wrong + ' 件判错');
  if (undetermined) details.push(undetermined + ' 件未定');
  return rows.length === correct ? correct + ' 件都判对' : details.join('，');
}

export function traceWords(table, trace) {
  const {status, steps, stop, output} = trace;
  const words = steps.map(({column, value}) => term(table, column) + '答' + truth(value));
  if (status === 'unavailable') words.push('当时无法按原问法取得' + term(table, stop));
  else if (status === 'unseen') words.push('原问法里没有这组已见读数');
  else if (status === 'unknown' && stop) words.push(term(table, stop) + '待核实');
  else {
    words.push('预判为“' + truth(output) + '”');
    if (status === 'unknown') words.push('实际结果待核实');
  }
  return words.join('，') + '。';
}

export function splitWords(table, witness) {
  if (witness.kind === 'same') return '把涉及的每项都答成是或否，两种接法在所有这些组合上都给出相同预判。缺答时仍可能走到不同的地方。';
  if (witness.kind === 'partial') return '没找到两种接法都能答且答案相反的组合。有些组合至少一边答不了，不能说总是同答。';
  const given = Object.entries(witness.values).map(([id, value]) => term(table, id) + '为' + truth(value));
  const predictions = '甲答“' + truth(witness.left) + '”，乙答“' + truth(witness.right) + '”。';
  if (witness.id === null) return '假如' + given.join('，') + '，' + predictions +
    '这只是一种试想。先查能否遇到这种情形，再查实际结果。';
  const row = table.rows.find(r => r.id === witness.id);
  return caseName(table, row.id) + '遇到了分歧。' + given.join('，') + '。' + predictions +
    (row.answer === null ? '实际结果待核。' : '记录的结果为“' + truth(row.answer) + '”。');
}

// A readable account of exactly this substitution, not a new executable
// claim. To run again, load the original method and the target claim.
export function trialNote(method, target, permitted, {trials, witness}) {
  const t = target.bundle.current;
  const names = ids => ids.map(id => term(t, id)).join('、') || '无';
  const lines = [
    '把' + quote(method.name) + '用到' + quote(t.question),
    '只核对所列情形上的预判。两边的词是否能这样相接，须由读者确认。',
    '已见　' + names(t.visible),
    '本次允许追问　' + names(permitted),
    '展开的分支若需未获准的消息，就在那一步停下，不可照着猜。',
  ];
  if (witness) lines.push('', splitWords(t, witness));
  for (const [i, trial] of trials.entries()) {
    lines.push('', (i ? '乙' : '甲') + '　' + trialSummary(trial), '',
      unfoldMethod(method, t, trial.binding, target.meaning), '', '逐件核对');
    for (const [j, trace] of trial.rows.entries()) {
      lines.push(caseName(t, trace.id) + '　' + traceWords(t, trace) + '记录为“' + truth(t.rows[j].answer) + '”。');
    }
  }
  return lines.join('\n');
}

// Offer to *show* the former substitution only when none of its referents
// changed. A reader must still check the meaning and grant access again.
export function canRestore(previous, target, bindings) {
  const a = previous.bundle.current, b = target.bundle.current;
  if (previous.meaning !== target.meaning ||
      ['question', 'observer', 'scope'].some(key => a[key] !== b[key])) return false;
  const matched = id => b.columns.some(col =>
    col.id === id && col.label === a.columns.find(c => c.id === id)?.label);
  return bindings.length > 0 && bindings.every(binding => {
    const ids = Object.values(binding);
    return ids.length && ids.every(matched) && new Set(ids).size === ids.length;
  });
}
