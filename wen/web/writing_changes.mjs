import {formatClaim} from './claim_parse.mjs';
import {resolveClaim, serializeClaim} from './claim_record.mjs';
import {maxColumns, maxRows, schema} from './reading.mjs';

function exact(value, keys) {
  return value && typeof value === 'object' && !Array.isArray(value)
    && Reflect.ownKeys(value).length === keys.length && keys.every(key => Object.hasOwn(value, key));
}

// An ID still in the original table must not identify a different case or
// condition when the two tables are compared.
function fresh(prefix, before, current) {
  const used = new Set([...before, ...current].map(item => item.id));
  let n = 1;
  while (used.has(prefix + n)) n++;
  return prefix + n;
}

function writeCase({before, current}, change) {
  const replace = Object.hasOwn(change, 'id');
  const keys = ['type', 'label', 'values', 'answer'];
  if (replace) keys.push('id');
  if (!exact(change, keys)) throw new TypeError('请完整填写情形、各条件和答案，不要增减字段。');
  const {rows, columns} = current;
  const index = replace ? rows.findIndex(row => row.id === change.id) : rows.length;
  if (index < 0) throw new TypeError('现表找不到这个情形编号，请重新选择。');
  if (!replace && rows.length >= maxRows) throw new TypeError(`一张表最多写 ${maxRows} 种情形。`);
  const {label, values, answer} = change;
  if (typeof label !== 'string' || !label.trim() || [...label].length > 500) {
    throw new TypeError('请用 1 到 500 字写明情形。');
  }
  const flag = value => value === null || typeof value === 'boolean';
  const ids = columns.map(c => c.id);
  if (!exact(values, ids) || !ids.every(id => flag(values[id])) || !flag(answer)) {
    throw new TypeError('请逐项核对现表的全部条件和答案。每项只能是“是”“否”或“未填”。');
  }
  const id = replace ? change.id : fresh('r', before.rows, rows);
  rows[index] = {id, label, values: {...values}, answer};
}

// Only pin replaces the comparison table. A new sentence can change which
// conditions matter, but cannot redefine what a recorded “yes” means.
export function editRecord(record, change) {
  if (record?.bundle?.schema !== schema) throw new TypeError('这里只能编辑真假表，不能编辑行动表。');
  resolveClaim(record);
  if (!change || !Object.hasOwn(change, 'type')) throw new TypeError('请指定要做的修改。');
  function fields(...keys) {
    if (!exact(change, ['type', ...keys])) throw new TypeError('请核对本次修改的字段，不要增减。');
  }
  const before = structuredClone(record.bundle.before);
  const current = structuredClone(record.bundle.current);
  const next = {...record, bundle: {schema, before, current}};
  switch (change.type) {
    case 'case':
      writeCase(next.bundle, change);
      break;
    case 'column': {
      fields('label');
      const {label} = change;
      formatClaim({mode: 'if', conditions: [label], outcome: record.meaning});
      if (current.columns.some(c => c.label === label)) throw new TypeError('现表已有同名条件，请写清区别。');
      if (current.columns.length >= maxColumns) throw new TypeError(`一张表最多写 ${maxColumns} 个条件。`);
      const id = fresh('c', before.columns, current.columns);
      current.columns.push({id, label});
      for (const row of current.rows) row.values[id] = null;
      break;
    }
    case 'visible': {
      fields('ids');
      const {ids} = change;
      if (!Array.isArray(ids) || ids.length > current.columns.length || Reflect.ownKeys(ids).length !== ids.length + 1
          || new Set(ids).size !== ids.length || ![...ids].every(id => current.columns.some(c => c.id === id))) {
        throw new TypeError('请只选现表中当时能看到的条件，不能重复。');
      }
      current.visible = [...ids];
      break;
    }
    case 'sentence':
      fields('sentence');
      next.sentence = change.sentence;
      break;
    case 'pin':
      fields();
      next.bundle.before = structuredClone(current);
      break;
    default:
      throw new TypeError('不认识这项修改。');
  }
  serializeClaim(next);
  return next;
}
