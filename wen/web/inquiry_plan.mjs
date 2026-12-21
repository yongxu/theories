import {evaluate, keyOf, record, schema} from './reading.mjs';
import {decisionTree} from './inquiry_tree.mjs';
import {fixedQuestions} from './inquiry_fixed.mjs';

// Ask about the result of one as-yet unidentified case. No row name, answer
// or truth value of the author's implication is an observation at run time.
export function planInquiry(table, permitted) {
  // Validate at the same boundary as the reader. Only fully recorded columns
  // are eligible, even when a partial column happens to work in one branch.
  evaluate({schema, before: table, current: table});
  const hidden = table.columns.map(c => c.id).filter(id => !table.visible.includes(id));
  if (permitted === undefined) permitted = hidden;
  if (!Array.isArray(permitted) || new Set(permitted).size !== permitted.length ||
      ![...permitted].every(id => hidden.includes(id))) throw new TypeError('请从尚不可见的条件中选择可问的项。');
  const skipped = [];
  const complete = id => {
    const gap = table.rows.find(row => row.values[id] === null);
    if (!gap) return true;
    skipped.push({column: id, id: gap.id});
    return false;
  };
  const visible = table.visible.filter(complete);
  const allowed = hidden.filter(id => permitted.includes(id) && complete(id));
  const basis = {visible, allowed, skipped};
  const snapshot = {...table, visible};
  const all = {...table, visible: [...table.visible, ...permitted]};
  const conflict = evaluate({schema, before: table, current: all}).current.witness;
  // Two complete opposing rows suffice, even if a third row is unfinished.
  if (conflict) return {...basis, kind: 'blocked', witness: conflict};
  const missing = table.rows.find(row => row.answer === null);
  if (missing) return {...basis, kind: 'pending', id: missing.id, column: null};
  const fixed = fixedQuestions(snapshot, allowed);
  if (fixed.kind === 'blocked') {
    // The unprojected table has no definite witness. Only the restriction
    // to complete columns failed. Never promote that pair to impossibility.
    return {...basis, kind: 'pending', ...skipped[0]};
  }
  const cells = new Map();
  for (const row of table.rows) {
    const seen = record(row, visible), key = keyOf(seen);
    if (!cells.has(key)) cells.set(key, {seen, rows: []});
    cells.get(key).rows.push(row);
  }
  const groups = [...cells.values()].map(({seen, rows}) => {
    const list = cells.size === 1 ? fixed : fixedQuestions({...snapshot, rows}, allowed);
    const tree = decisionTree(rows, allowed);
    if (list.kind !== 'fixed' || tree.kind !== 'tree' || tree.depth > list.columns.length) {
      throw new Error('固定清单和追问的结果不一致，请保留这张表。');
    }
    return {seen, rows, columns: list.columns, depth: tree.depth, root: tree.root};
  });
  const perGroup = Math.max(...groups.map(g => g.columns.length));
  const depth = Math.max(...groups.map(g => g.depth));
  return {...basis, kind: 'plan', fixed, perGroup, depth, groups};
}

// Try a different first question on the remaining cases. Both branches
// use the best continuation. A constant question costs one and tells nothing.
export function tryFirst(rows, allowed, column) {
  if (!allowed.includes(column)) throw new TypeError('请选择还可追问的一项。');
  if (!rows.length || !rows.every(r => typeof r.values[column] === 'boolean')) {
    throw new TypeError('第一问需要每一件事都有明确的回答。');
  }
  const rest = allowed.filter(id => id !== column);
  const branch = value => {
    const subset = rows.filter(row => row.values[column] === value);
    if (!subset.length) return null;
    const tree = decisionTree(subset, rest);
    if (tree.kind !== 'tree') throw new Error('剩下的消息不足以判明结果。');
    return tree;
  };
  const yes = branch(true), no = branch(false);
  return {column, yes: yes?.root, no: no?.root, depth: 1 + Math.max(yes?.depth ?? 0, no?.depth ?? 0)};
}

// A finite illustration, not a law imported from the prose. Yesterday every
// reservation was at the east branch. Today the west branch also holds books.
export function libraryClaim() {
  const columns = [{id: 'east', label: '书留在东馆'}, {id: 'eastopen', label: '东馆开门'}, {id: 'westopen', label: '西馆开门'}];
  const rows = [];
  for (const east of [true, false]) {
    for (const eastopen of [true, false]) for (const westopen of [true, false]) {
      const label = (east ? '书在东馆' : '书在西馆') + '，' +
        (eastopen ? (westopen ? '两馆都开' : '仅东馆开') : (westopen ? '仅西馆开' : '两馆都关'));
      rows.push({id: 'r' + (rows.length + 1), label, values: {east, eastopen, westopen},
        answer: east ? eastopen : westopen});
    }
  }
  const current = {
    question: '只要东馆开门，就能取到书。', observer: '去取预约书的人',
    scope: '假设书恰好留在东、西两馆之一。只问此刻能否到留书的那一馆取书。每次可查一项，回复准确、及时。',
    columns, rows, visible: [],
  };
  const before = structuredClone(current);
  before.rows = before.rows.slice(0, 4);
  return {schema: 'wen-claim-v1', sentence: '只要「东馆开门」，就「能取到书」。', meaning: '能取到书',
    bundle: {schema, before, current}};
}
