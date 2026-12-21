import {assessClaim} from './claim_logic.mjs';
import {resolveClaim} from './claim_record.mjs';
import {keyOf, record} from './reading.mjs';

// 重放假定两表中的“是”含义相同。表里填了答复，不保证当事人有权问、来得及问。
// 只沿原表算出的方案走，行名、叶子里的原行编号和现表答案都不参与选问。
export function replayInquiry(before, current, plan, permitted) {
  if (plan?.kind !== 'plan') throw new TypeError('请先在原表上找出追问方案。');
  if (permitted !== undefined && !Array.isArray(permitted)) throw new TypeError('请列出现表允许追问的各项。');
  const available = new Set([...current.visible, ...(permitted ?? plan.allowed)]);
  const roots = new Map(plan.groups.map(group => [keyOf(group.seen), group.root]));
  const changed = ['question', 'observer', 'scope'].some(key => before[key] !== current[key]);

  function checkColumn(id) {
    const old = before.columns.find(c => c.id === id);
    const now = current.columns.find(c => c.id === id);
    if (!old || !now) return 'unavailable';
    if (old.label !== now.label) return 'changed';
  }

  // The old grouping needs every free reading it used, in its own order.
  function checkContext() {
    if (changed) return 'changed';
    for (const id of plan.visible) {
      if (!current.visible.includes(id)) return 'unavailable';
      const issue = checkColumn(id);
      if (issue) return issue;
    }
  }

  const issue = checkContext();
  return current.rows.map(row => {
    const steps = [];
    const result = (status, output = null) => ({id: row.id, status, output, steps});
    if (issue) return result(issue);
    const seen = record(row, plan.visible);
    if (!seen) return result('unknown');
    let node = roots.get(keyOf(seen));
    if (!node) return result('unseen');

    while (!Object.hasOwn(node, 'answer')) {
      const {column} = node;
      if (!plan.allowed.includes(column) || !available.has(column)) return result('unavailable');
      const problem = checkColumn(column);
      if (problem) return result(problem);
      const value = row.values[column];
      if (value === null) return result('unknown');
      steps.push({column, value});
      node = value ? node.yes : node.no;
    }
    const output = node.answer;
    const actual = row.answer;
    return result(actual === null ? 'unknown' : actual === output ? 'correct' : 'wrong', output);
  });
}

// A bad answer to a particular case may go beyond what a one-way claim
// promised. Compare only after replay, so no verdict can steer a question.
export function compareMistakes(claim, trace) {
  const rule = resolveClaim(claim);
  const report = assessClaim(claim.bundle.current, rule);
  const notes = new Map();
  for (const {id, status} of trace) {
    if (status !== 'wrong') continue;
    const row = report.rows.find(r => r.id === id);
    let note;
    if (report.counterexamples.includes(id)) note = '这一件也推翻了当前句子。';
    else if (report.unresolved.includes(id)) note = '这一件是否推翻当前句子还待核实。';
    else if (rule.mode === 'if' && row.left === false) {
      note = '“只要”的条件没满足。这句话没说此时结果一定是“否”。';
    } else if (rule.mode === 'onlyIf' && row.left === true) {
      note = '“只有”的条件满足了。这句话没说此时结果一定是“是”。';
    } else note = '旧答错了，这一件却没有推翻当前句子。';
    notes.set(id, note);
  }
  return {notes, counterexamples: report.counterexamples};
}
