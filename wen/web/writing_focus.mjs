import {tryOmissions} from './writing_conditions.mjs';
import {verifiedRepair} from './claim_repair.mjs';
import {assessClaim, repairs} from './claim_logic.mjs';
import {explainClaim} from './claim_words.mjs';
import {nextQuestion} from './writing_question.mjs';
import {itemLabel} from './reading_edits.mjs';

const status = {holds: '在这些情形中成立', pending: '还要核实', refuted: '有反例', vacuous: '还没有正面例子'};
const local = {pending: '这一行仍待核', refuted: '这一行就是反例', support: '这一行条件和结果同真', passes: '这一行没有推翻原句'};
const message = {
  if: '找得到条件都满足，结果却不成立的情形吗？',
  onlyIf: '找得到结果成立，却缺了一个条件的情形吗？',
  iff: '条件都满足，结果会不会不成立？反过来，少一个条件，结果还可能成立吗？',
};

// A failed necessary condition cannot be fixed by conjoining more terms.
// In a two-way claim, show that same case in the editor and in the advice.
export function firstCounterexample(report, rule) {
  if (rule.mode !== 'if') {
    const backward = report.rows.find(row => row.backward === false);
    if (backward) return backward.id;
  }
  return report.counterexamples[0];
}

// A hypothetical answer never becomes a case here. Following the question
// only focuses the actual blank in the evidence editor.
export function showFocus(host, record, rule, {el, button, focus, replace}) {
  const {bundle, meaning} = record, table = bundle.current;
  const report = assessClaim(table, rule);
  const words = explainClaim(table, rule, meaning, report);
  const label = id => itemLabel(table.columns, id);
  const title = el('h2', report.kind, status[report.kind]);
  host.replaceChildren(title);
  const question = nextQuestion(table, rule);
  if (question) {
    const {id, column, yes, no} = question;
    const row = itemLabel(table.rows, id);
    const term = column === null ? meaning : label(column);
    host.append(el('p', 'lead', '先看「' + row + '」。「' + term + '」成立吗？'));
    if (yes.state === no.state && yes.kind === no.kind) {
      host.append(el('p', '', '这一项无论答是答否都不够，条件和结果还要接着核实。'));
    } else {
      for (const [word, result] of [['是', yes], ['否', no]]) {
        const consequence = yes.kind === no.kind ? local[result.state] : '整句' + status[result.kind];
        host.append(el('p', 'branch', el('strong', '', '若答“' + word + '”'), consequence + '。'));
      }
      if (yes.kind === no.kind) host.append(el('small', '', '这一步只能分清这一行。整句仍待核。'));
    }
    host.append(button('回到这一项核实', () => focus(id, column), 'link'));
  } else if (report.kind === 'refuted') {
    const id = firstCounterexample(report, rule);
    host.append(el('p', 'lead', words.details.find(d => d.id === id).text),
      button('查看反例' + (report.counterexamples.length > 1 ? '（共 ' + report.counterexamples.length + ' 件）' : ''),
        () => focus(id, null), 'link'));
    if (report.unresolved.length) host.append(el('p', '', '另有 ' + report.unresolved.length + ' 件仍待核，不影响这个反例。'));
    const proposals = [];
    for (const ids of repairs(table, rule)) {
      const draft = verifiedRepair(record, rule, ids);
      if (!draft) continue;
      const hidden = ids.filter(id => !table.visible.includes(id));
      const option = el('div', 'repair', el('p', '', draft.sentence));
      if (hidden.length) option.append(el('small', '', '「' + hidden.map(label).join('」「') + '」尚未列为当时可见。作判断前能得知吗？'));
      option.append(button('用这句再核对', () => replace(draft), 'link'));
      proposals.push(option);
      if (proposals.length === 3) break;
    }
    if (proposals.length) {
      host.append(el('p', '', '补上条件能避开表中反例，也缩小了原来的承诺。这样的改法仍合你的意思吗？'), ...proposals);
    } else {
      const backward = rule.mode !== 'if' && report.rows.find(row => row.id === id).backward === false;
      const help = backward
        ? '结果已经成立，却少了原句要求的条件。再加条件也消不掉这个反例。请重看哪一项真的必需。'
        : '有没有条件能把这件事和结果成立的情形分开？可以补一个条件，再逐件核实。';
      host.append(el('p', '', help));
    }
  } else {
    const trials = tryOmissions(record);
    if (trials.length) {
      host.append(el('p', 'lead', '少要求一项，原来的承诺还守得住吗？'));
      for (const {column, sentence, kind, id} of trials) {
        const row = id && itemLabel(table.rows, id);
        const reason = kind === 'refuted' ? '「' + row + '」成了反例。'
          : kind === 'pending' ? '「' + row + '」还要核实。' : '在现表仍成立。';
        const line = el('div', 'omission', el('p', '', '去掉「' + label(column) + '」，' + reason));
        if (id) line.append(button('查看这一件', () => focus(id), 'link'));
        line.append(button('试用去掉这项的句子', () => replace({sentence}), 'link'));
        host.append(line);
      }
      host.append(el('small', '', '每次只改一句里的一个条件，保留所有事实。各自可以去掉的条件，一起去掉仍需重查。'));
    } else {
      host.append(el('p', 'lead', words.verdict), el('p', '', message[rule.mode]));
    }
  }
}
