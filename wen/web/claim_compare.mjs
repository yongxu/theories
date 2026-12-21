import {carryDraft, recordOf} from './claim_draft.mjs';
import {distinguish} from './claim_difference.mjs';
import {assessClaim} from './claim_logic.mjs';
import {parseClaim, formatClaim} from './claim_parse.mjs';
import {resolveClaim} from './claim_record.mjs';
import {itemLabel} from './reading_edits.mjs';

// Never compare two answers to different questions, even if the labels match.
// Reversing the pair preserves the size limit and checks both sets of bindings.
export function compareDrafts(bundle, a, b, original = false) {
  if (a.meaning !== b.meaning) throw new Error('请先确认两句的结果指同一件事。');
  const pair = original ? {...bundle, before: bundle.current, current: bundle.before} : bundle;
  const [left, right] = [a, b].map(draft => {
    if (original && carryDraft(bundle, pair, draft)?.stale) {
      throw new Error('原表与现表的提问、范围、观察者或用词不一致。请用现表比较。');
    }
    return resolveClaim(recordOf(pair, draft));
  });
  const table = pair.current;
  const kinds = [left, right].map(rule => assessClaim(table, rule).kind);
  const difference = distinguish(table, left, right);
  const result = {kinds, difference};
  if (difference.kind === 'question') {
    const entries = Object.entries(difference.values);
    const matches = table.rows.filter(row => entries.every(([key, value]) => row.values[key] === value));
    const answer = row => left.action === null ? row.answer : row.ok[left.action];
    const row = matches.find(r => answer(r) === null) ?? matches[0];
    if (row) result.match = {id: row.id, answer: answer(row)};
  }
  return result;
}

function effect([a, b]) {
  if (a === b) return a ? '两句都没有被这一行推翻。' : '两句都被这一行推翻。';
  return (a ? '乙' : '甲') + '句被这一行推翻，' + (a ? '甲' : '乙') + '句没有。';
}

const statuses = {holds: '表内成立', vacuous: '没有同真行', pending: '仍待核对', refuted: '有反例'};

// The second sentence and the hypothetical answers stay here. No imaginary
// row, answer or change of scope is ever written into either table.
export function comparisonPanel({bundle, draft, apply, el, button, focusRow}, rule, modes) {
  const visit = focusRow ?? (id => document.getElementById('row-' + id).focus());
  const table = bundle.current, original = parseClaim(draft.sentence);
  const panel = el('details', 'claim-compare', el('summary', '', '两种说法，怎样才能分清？'));
  const direction = el('select');
  for (const [mode, label] of Object.entries(modes)) direction.add(new Option(label, mode));
  direction.value = rule.mode === 'if' ? 'onlyIf' : 'if';
  const cases = el('select');
  cases.add(new Option('现表', 'current'));
  cases.add(new Option('原表', 'before'));
  const terms = el('fieldset', 'term-list', el('legend', '', '乙句用哪些条件？'));
  const inputs = table.columns.map(c => {
    const input = el('input');
    input.type = 'checkbox';
    input.checked = rule.columns.includes(c.id);
    terms.append(el('label', 'builder-pick', input, itemLabel(table.columns, c.id)));
    return input;
  });
  const answer = el('div');
  answer.setAttribute('aria-live', 'polite');
  panel.append(el('p', '', '甲　' + draft.sentence), terms,
    el('div', 'tools', el('label', '', '乙句用 ', direction), el('label', '', '放到 ', cases)), answer);
  function refresh() {
    answer.replaceChildren();
    try {
      const conditions = table.columns.filter((_, i) => inputs[i].checked).map(c => c.label);
      const sentence = formatClaim({...original, conditions, mode: direction.value});
      const other = {sentence, meaning: draft.meaning};
      const before = cases.value === 'before', sample = bundle[cases.value];
      const {kinds, difference: d, match} = compareDrafts(bundle, draft, other, before);
      answer.append(el('p', '', '乙　' + sentence),
        el('p', '', '甲句' + statuses[kinds[0]] + '，乙句' + statuses[kinds[1]] + '。'));
      if (d.kind === 'equivalent') {
        answer.append(el('p', '', '按这些列的全部是非组合，两句没有逻辑差别。'));
        return;
      }
      if (d.kind === 'observed') {
        const row = sample.rows.find(r => r.id === d.id);
        const value = rule.action === null ? row.answer : row.ok[rule.action];
        const title = itemLabel(sample.rows, d.id);
        answer.append(el('p', '', '看「' + title + '」，结果为“' + (value ? '是' : '否') + '”。' + effect([d.left, d.right])));
        if (!before) answer.append(button('去看这一行', () => visit(d.id), 'link'));
      } else {
        const seen = sample.columns.filter(c => Object.hasOwn(d.values, c.id))
          .map(c => '「' + c.label + '」为' + (d.values[c.id] ? '是' : '否')).join('，');
        const outcome = (rule.action === null ? '' : '能选') + '「' + original.outcome + '」';
        const response = el('div');
        const ask = match ? match.answer === null
          ? '「' + itemLabel(sample.rows, match.id) + '」的结果待核。先核对原行，或试想两种结果。'
          : '「' + itemLabel(sample.rows, match.id) + '」已答“' + (match.answer ? '是' : '否') +
            '”。同样的条件下，还可能有另一种结果吗？'
          : '这组条件还没有完整记录。在原问范围内可能发生吗？';
        function suppose() {
          response.replaceChildren(el('p', '', '假如' + outcome + '为真，' + effect(d.yes)),
            el('p', '', '假如' + outcome + '为假，' + effect(d.no)),
            el('small', '', '这里只试算，不会改动表格。新情形要核实后才能作为反例。'));
        }
        const options = el('div', 'tools', button('试想两种结果', suppose));
        if (match && !before) {
          options.append(button('核对原行', () => visit(match.id)));
        }
        if (match?.answer !== null) {
          options.append(
            button('不在范围内', () => response.replaceChildren(el('p', '', '舍弃这个假设。若范围另有限制，可在「改问题和条件」中说明。'))),
            button('还不清楚', () => response.replaceChildren(el('p', '', '先查这种情形是否可能。已有材料不足以作答。'))));
        }
        answer.append(el('p', 'pending', '还没有哪一行能分清两句。试想，' + seen + '。' + ask), options, response);
      }
      answer.append(el('small', '', '一句话没被推翻，也可能只是没说这种情形会怎样。'),
        el('div', 'tools', button('用乙句替换甲句，在现表核对', () => apply(bundle, other))));
    } catch (error) {
      answer.replaceChildren(el('p', 'pending', error.message));
    }
  }
  panel.onchange = refresh;
  panel.ontoggle = () => { if (panel.open) refresh(); };
  return panel;
}
