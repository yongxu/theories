import {checkFlags, checkTable, entries, evaluate, keyOf, record, schema, serializeBundle} from './reading.mjs';
import {maxActions} from './response.mjs';

function replyTable(table, signal, sourceIds) {
  checkTable(table, 'table', 'ok', ['actions']);
  const actions = entries(table.actions, maxActions, ['id', 'label'], 'table.actions');
  table.rows.forEach((row, i) => checkFlags(row.ok, actions, `table.rows[${i}].ok`));
  const {scope, columns} = table;
  const ids = new Set(columns.map(c => c.id));
  if (!ids.has(signal)) throw new TypeError('请选择表中已有的消息列。');
  if (!Array.isArray(sourceIds) || new Set(sourceIds).size !== sourceIds.length
      || ![...sourceIds].every(id => ids.has(id) && id !== signal)) {
    throw new TypeError('发信人的读数只能选其他列，每列至多选一次。');
  }

  const rows = table.rows.map(({id, label, values}) => ({id, label, values, answer: values[signal]}));
  const question = columns.find(c => c.id === signal).label;
  const observer = `答复「${signal}」列的回信人`;
  return {question, observer, scope, columns, rows, visible: sourceIds};
}

// The oneReplyIff case where the only acceptable message is the true bit.
// A row ID locates evidence, never a sender input. Unseen readings have no reply.
function diagnose(full) {
  const {rows, visible: sourceIds} = full;
  const visible = sourceIds.filter(id => rows.every(row => row.values[id] !== null));
  // A conflict must survive all selected columns. Conversely a rule on just
  // the fully known columns suffices, even while the finer grouping is open.
  const {before, current} = evaluate({schema, before: full, current: {...full, visible}});
  const {witness, unresolved} = before;
  // Pending does not promise any successful completion. We do not enumerate
  // assignments that might each force a different conflicting pair.
  if (witness || current.kind !== 'rule') {
    return {kind: witness ? 'blocked' : 'pending', visible: [...sourceIds], cells: [], witness, unresolved};
  }
  const cells = new Map(current.rule.map(cell => [keyOf(cell.seen), {...cell, rows: []}]));
  for (const row of rows) cells.get(keyOf(record(row, visible))).rows.push(row.id);
  return {kind: 'rule', visible, cells: [...cells.values()], witness, unresolved};
}

export function diagnoseReply(table, signal, sourceIds) {
  return diagnose(replyTable(table, signal, sourceIds));
}

export function replyPair(table, signal, sourceIds) {
  const full = replyTable(table, signal, sourceIds);
  const before = {...full, visible: []};
  const current = {...full, visible: diagnose(full).visible};
  // The wire limit and independent editable copies apply only at export.
  return JSON.parse(serializeBundle({schema, before, current}));
}
