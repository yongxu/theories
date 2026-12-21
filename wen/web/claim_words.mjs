import {actionName, itemLabel} from './reading_edits.mjs';

function verdict({kind, counterexamples, unresolved, support}) {
  const pending = unresolved.length ? `还有 ${unresolved.length} 行待核。` : '';
  if (kind === 'refuted') return `表中有 ${counterexamples.length} 行反例，这句话不成立。${pending}`;
  if (kind === 'pending') return `表中暂未发现反例。${pending}`;
  if (kind === 'vacuous') return '表中没有反例，也没有一行能确认条件和结果同时成立。';
  return `这句话在所列情形里成立。条件和结果同时成立的有 ${support.length} 行。`;
}

// The report decides which rows count. Labels and row numbers are for display only.
export function explainClaim(table, rule, outcome, report) {
  const column = id => `「${itemLabel(table.columns, id)}」`;
  const conditions = rule.columns.map(column).join('且');
  const action = rule.action === null ? null : actionName(table, rule.action);
  const yes = action === null ? `「${outcome}」成立` : `选「${action}」可行`;
  const no = action === null ? `「${outcome}」却不成立` : `选「${action}」却不可行`;
  const forwardQuestion = action === null ? `「${outcome}」都成立吗？` : `选「${action}」都可行吗？`;
  const checkResult = `满足${conditions}的每一行，${forwardQuestion}`;
  const reading = {
    if: `“只要”从条件查结果。${checkResult}`,
    onlyIf: `“只有”从结果倒查。${yes}的每一行，都满足${conditions}吗？`,
    iff: `“当且仅当”要查两头。${checkResult}反过来，${yes}的每一行也都满足条件吗？`,
  }[rule.mode];

  const counterexamples = new Set(report.counterexamples);
  const unresolved = new Set(report.unresolved);
  const details = [];
  let contrast;
  for (const [i, {id, left, right, forward, backward}] of report.rows.entries()) {
    const row = table.rows[i];
    const where = `第 ${String(i + 1).padStart(2, '0')} 行「${row.label}」`;
    const selected = value => rule.columns.filter(key => row.values[key] === value).map(column);
    if (forward === false || backward === false) {
      const [fails, other] = forward === false ? ['只要', '只有'] : ['只有', '只要'];
      const mismatch = forward === false ? `条件已满足，${no}` : `${yes}，但${selected(false).join('、')}为“否”`;
      contrast ??= `${where}，${mismatch}。这一行推翻了“${fails}”，没推翻“${other}”。`;
      if (counterexamples.has(id)) details.push({id, text: `${where}是“${fails}”的反例。${mismatch}。`});
    } else if (unresolved.has(id)) {
      // A known false conjunct already settles the left side, even with blank cells.
      const cells = left === null ? selected(null) : [];
      if (right === null) cells.push(action === null ? `答案「${outcome}」` : `选项「${action}」`);
      details.push({id, text: `${where}待核。请核对${cells.join('、')}。`});
    }
  }
  contrast ??= '这些行还没分出“只要”和“只有”。有没有条件都满足、结果却不成立的情形？反过来呢？';
  return {reading, verdict: verdict(report), details, contrast};
}
