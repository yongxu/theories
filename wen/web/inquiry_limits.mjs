import {checkRule} from './claim_logic.mjs';

// On a complete table assessClaim takes the strongest contribution of any row.
const rank = {vacuous: 0, holds: 1, refuted: 2};

function contribution(mode, left, right) {
  if (left && !right && mode !== 'onlyIf') return rank.refuted;
  if (right && !left && mode !== 'if') return rank.refuted;
  return left && right ? rank.holds : rank.vacuous;
}

const completions = value => value === null ? [false, true] : [value];

function rowChoices(row, {columns, mode, action}, visible, open) {
  const values = columns.map(key => open || visible.has(key) ? row.values[key] : null);
  const condition = values.includes(false) ? false : values.includes(null) ? null : true;
  const outcome = !open ? null : action === null ? row.answer : row.ok[action];

  // With no known false conjunct, even one unknown allows both conjunctions.
  // Keep one projection per contribution, without filling any actual cells.
  const choices = [];
  for (const left of completions(condition)) {
    for (const right of completions(outcome)) {
      choices[contribution(mode, left, right)] ??= {id: row.id, left, right};
    }
  }
  return choices;
}

// table is already validated. Only opened rows disclose their hidden cells.
// Every undisclosed or null cell may independently take either Boolean value.
export function inquiryLimits(table, rule, opened) {
  checkRule(table, rule);
  if (!Array.isArray(opened)) throw new TypeError('Invalid opened');
  const closed = new Set(table.rows.map(row => row.id));
  for (const id of opened) {
    if (!closed.delete(id)) throw new TypeError('Invalid or repeated row id in opened');
  }
  const visible = new Set(table.visible);
  const choices = table.rows.map(row => rowChoices(row, rule, visible, !closed.has(row.id)));

  // The weakest possible table uses each row's weakest contribution.
  // A stronger kind is possible iff one row can supply it. Change only that row.
  const weakest = choices.map(row => row.findIndex(Boolean));
  const lower = Math.max(...weakest);
  const witnesses = {};
  for (const kind of ['holds', 'refuted', 'vacuous']) {
    const target = rank[kind];
    if (target < lower) continue;
    const pivot = target === lower ? -1 : choices.findIndex(row => row[target]);
    if (target > lower && pivot < 0) continue;
    witnesses[kind] = choices.map((row, i) => ({...row[i === pivot ? target : weakest[i]]}));
  }
  return {possible: Object.keys(witnesses), witnesses};
}
