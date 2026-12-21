import {quote} from './inquiry_note.mjs';
import {valuesAt} from './reason_evidence.mjs';

function names(labels) {
  if (!Array.isArray(labels)) throw new TypeError('请按条件顺序给出名称。');
  return [...labels].map((text, i) => {
    if (typeof text !== 'string' || !text.trim()) throw new TypeError(`请写出第 ${i + 1} 项的名称。`);
    // Keep our position marker outside the quotes, even if a label contains one.
    const repeated = labels.indexOf(text) !== labels.lastIndexOf(text);
    return quote(text) + (repeated ? `（第 ${i + 1} 项）` : '');
  });
}

// Preserve both the author's wording and the scope of each negation.
export function sayForm(root, labels) {
  const terms = names(labels);
  const path = new Set();
  function read(node, parent) {
    if (!node || typeof node !== 'object' || Array.isArray(node) || path.has(node)) {
      throw new TypeError('请提供没有循环的表达式。');
    }
    const keys = Reflect.ownKeys(node);
    if (keys.length === 1 && keys.includes('value') && typeof node.value === 'boolean') {
      return node.value ? '恒成立' : '恒不成立';
    }
    if (keys.length === 2 && keys.includes('slot') && keys.includes('positive')) {
      if (!Number.isInteger(node.slot) || node.slot < 0 || node.slot >= terms.length) {
        throw new RangeError('条件位置超出名称列表。');
      }
      if (typeof node.positive !== 'boolean') throw new TypeError('请说明这个条件是否取反。');
      return terms[node.slot] + (node.positive ? '' : '不成立');
    }
    const {op} = node;
    if (keys.length !== 3 || !['op', 'left', 'right'].every(k => keys.includes(k))
        || (op !== 'and' && op !== 'or')) throw new TypeError('请用“且”或“或”连接两个条件。');
    path.add(node);
    const phrase = read(node.left, op) + (op === 'and' ? '且' : '或') + read(node.right, op);
    path.delete(node);
    return parent && parent !== op ? `（${phrase}）` : phrase;
  }
  return read(root);
}

export function sayInput(ids, index, labels) {
  const terms = names(labels);
  if (!Array.isArray(ids) || ids.length !== terms.length || new Set(ids).size !== ids.length
      || ![...ids].every(id => typeof id === 'string' && id.trim())) {
    throw new TypeError('请为每个条件提供一个不重复的列编号。');
  }
  const values = valuesAt(ids, index);
  return ids.map((id, i) => terms[i] + (values[id] ? '成立' : '不成立')).join('，');
}
