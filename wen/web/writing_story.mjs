import {tryOmissions} from './writing_conditions.mjs';
import {resolveClaim} from './claim_record.mjs';
import {assessClaim} from './claim_logic.mjs';
import {explainClaim} from './claim_words.mjs';
import {evaluate} from './reading.mjs';
import {itemLabel} from './reading_edits.mjs';

const quote = text => `“${text}”` + (/[。！？!?]$/u.test(text.trimEnd()) ? '' : '。');
const truth = value => value === null ? '未知' : value ? '是' : '否';
const unspecified = new Set(['未定', '待补', '谁来判断尚未说明', '时刻和前提待补',
  'Observer unspecified', 'Time and assumptions unspecified']);

function evidence(report, words, name) {
  // A blank may precede the row that already refutes the claim.
  const id = report.counterexamples[0] ?? report.unresolved[0];
  if (id) return words.details.find(detail => detail.id === id);
  if (report.support.length) {
    const first = report.support[0];
    return {id: first, text: `例如${name(first)}满足全部条件，答案也是“是”。`};
  }
  const first = report.rows[0];
  const conditions = first.left === null ? '条件是否全满足还不清楚'
    : first.left ? '条件全部满足' : '条件没有全满足';
  return {id: first.id, text: `例如${name(first.id)}，${conditions}，答案为“${truth(first.right)}”。`};
}

function perspective(bundle, view, name, column) {
  const table = bundle.current;
  const {observer, visible, rows} = table;
  const who = unspecified.has(observer.trim()) ? '谁来判断仍未定。' : `换到「${observer}」的位置，凭当时所见能判出答案吗？`;
  const seen = visible.length ? `表中列为可见的有${visible.map(column).join('、')}。` : '表中没有列出当时可见的消息。';
  const start = who + seen;
  if (view.witness) {
    const [yes, no] = view.witness;
    const shared = visible.length === 1 ? `，都为“${truth(rows.find(r => r.id === yes).values[visible[0]])}”` : '';
    return start + `${name(yes)}和${name(no)}的可见记录相同${shared}，答案却分别为“是”和“否”。照同一份记录给同一个答案，至少会错一行。`;
  }
  let gap = '';
  if (view.unresolved.length) {
    const id = view.unresolved[0];
    const row = rows.find(r => r.id === id);
    const gaps = visible.filter(key => row.values[key] === null).map(column);
    if (row.answer === null) gaps.push('答案');
    gap = `${name(id)}的${gaps.join('、')}待核。`;
  }
  if (rows[0].answer !== null && rows.every(r => r.answer === rows[0].answer)) {
    return start + gap + `所列情形的答案全是“${truth(rows[0].answer)}”，照表作答无需区分各行。`;
  }
  if (!gap) return start + '在这些行里，相同的可见记录总对应同一个答案，可以据此逐行判别。';
  // Missing readings can be irrelevant. Only a successful projection is
  // conclusive here: dropping a column can itself create a conflict.
  const complete = visible.filter(key => rows.every(r => r.values[key] !== null));
  if (complete.length && complete.length < visible.length) {
    const current = {...table, visible: complete};
    if (evaluate({...bundle, current}).current.kind === 'rule') {
      return start + gap + `只看每行都填全的${complete.map(column).join('、')}，也能按表逐行判别。`;
    }
  }
  return start + gap + '本次分组核对尚不完整。仅凭可见记录能否逐行判对，还未定。';
}

export function story(record) {
  const rule = resolveClaim(record);
  if (rule.action !== null) throw new TypeError('这一页只读真假表，行动表请另行核对。');
  const {bundle, sentence, meaning} = record;
  const {before, current: table} = bundle;
  const report = assessClaim(table, rule);
  const words = explainClaim(table, rule, meaning, report);
  const view = evaluate(bundle).current;
  const name = id => {
    const i = table.rows.findIndex(row => row.id === id);
    return `第 ${String(i + 1).padStart(2, '0')} 行「${table.rows[i].label}」`;
  };
  const column = id => `「${itemLabel(table.columns, id)}」`;
  const question = before.question === table.question ? '原话是' + quote(table.question)
    : '原表写的是' + quote(before.question) + '现表改成了' + quote(table.question);
  const scope = unspecified.has(table.scope.trim()) ? '适用范围仍未定。' : '这次限定的范围是' + quote(table.scope);
  const unseen = rule.columns.filter(key => !table.visible.includes(key));
  const gap = unseen.length && table.visible.length ? `标准句里的${unseen.map(column).join('、')}没有列为当时可见。` : '';
  const example = evidence(report, words, name);
  const verdict = report.kind === 'pending' && report.unresolved.length === 1 ? '还不能判定。' : words.verdict;
  const mentioned = new Set([example.id, ...(view.witness ?? view.unresolved.slice(0, 1))]);
  const trials = tryOmissions(record);
  const test = trials.find(t => t.kind === 'refuted') ?? trials.find(t => t.kind === 'pending') ?? trials[0];
  let limit = '';
  if (test) {
    if (test.id) mentioned.add(test.id);
    limit = '试着只去掉' + column(test.column) + '这一项。';
    limit += test.kind === 'refuted' ? name(test.id) + '就成了反例。其余条件都满足，结果却不成立。'
      : test.kind === 'pending' ? name(test.id) + '还要核实，暂时不能断定其余条件就够了。'
      : '在所列情形里，其余条件仍然够用。不能据此一次去掉更多条件。';
  }
  const rest = table.rows.length - mentioned.size;
  return [
    question + scope,
    '标准句写作' + quote(sentence) + '原话中没有写进这句的意思，仍待确认。',
    words.reading + verdict + example.text,
    ...(limit ? [limit] : []),
    perspective(bundle, view, name, column) + gap,
    `共核对现表 ${table.rows.length} 行` + (rest ? `，其中 ${rest} 行未展开。` : '。')
      + '表中的对应关系不能说明因果，也没有检验真人在现场能否判对。',
  ].join('\n\n');
}
