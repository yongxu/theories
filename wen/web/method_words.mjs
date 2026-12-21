import {questionSteps, quote} from './inquiry_note.mjs';
import {checkBinding, methodSlots} from './method_apply.mjs';
import {itemLabel} from './reading_edits.mjs';

function label(table, id) {
  if (!table.columns.some(c => c.id === id)) throw new TypeError(`找不到编号为${quote(id)}的列，请重新核对对应关系。`);
  return quote(itemLabel(table.columns, id));
}

// Unfold the saved program without looking up either table's cases or answers.
// A substitution describes the required readings. It grants no permission.
export function unfoldMethod(method, table = null, binding = null, meaning = null) {
  if ((table === null) !== (binding === null)) throw new TypeError('换用问法时，请同时提供新表和列的对应关系。');
  if (table?.actions) throw new TypeError('这份问法只适用于真假表。');
  const {source, program} = method;
  const original = source.bundle.current;
  const mapping = table && checkBinding(method, table, binding, []);
  const slots = mapping ? [...mapping.keys()] : methodSlots(method);
  const name = id => mapping ? label(table, mapping.get(id)) : label(original, id);
  const list = ids => ids.map(name).join('、') || '无';
  const lines = [
    `问法　${quote(method.name)}`,
    `原话　${quote(original.question)}`,
    `判断人　${quote(original.observer)}`,
    `范围　${quote(original.scope)}`,
    `这套问法从原表得来，用于判别${quote(source.meaning)}是否成立，不核验原话。遇到新情形仍可能判错。`,
  ];
  if (mapping) {
    lines.push('',
      `换到新问题　${quote(table.question)}`,
      `判断人　${quote(table.observer)}`,
      `范围　${quote(table.scope)}`,
      meaning?.trim() ? `这次要判别${quote(meaning)}是否成立。` : '这次“是”指什么还未说明，请先核对。',
      ...slots.map(id => `${label(original, id)} → ${name(id)}`),
      '请逐项核对两边的含义，尤其是“是”和“否”的方向。');
  }
  const context = table ?? original;
  const output = table ? meaning : source.meaning;
  if (slots.some(id => context.columns.some(c => c.id === (mapping ? mapping.get(id) : id) && c.label === output))) {
    lines.push('有读数和结果同名。请确认它能独立取得，不能直接抄下要判断的答案。');
  }
  lines.push('',
    `起初就要看见　${list(program.visible)}`,
    `按分支再查　${list(slots.filter(id => !program.visible.includes(id)))}`);
  if (mapping) {
    const missing = program.visible.filter(id => !table.visible.includes(mapping.get(id)));
    if (missing.length) lines.push(`新表未把${list(missing)}列为已见，起步条件不满足，请停在“未定”。`);
  }
  lines.push('假定所用消息都能独立取得、答复准确，提问不改变处境。有权问吗？来得及吗？请另行核实。',
    '若消息未知、问不到或已见的组合没有列出，就停在“未定”，不要当作“否”。',
    ...questionSteps(program, name, '预判'));
  return lines.join('\n');
}
