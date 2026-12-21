import {itemLabel} from './reading_edits.mjs';

function answer(value) {
  if (typeof value !== 'boolean') throw new TypeError('读数或结果未定，不能写成“是”或“否”。');
  return value ? '是' : '否';
}

// Keep a multiline label from looking like another instruction on paper.
export function quote(text) {
  if (!/[「」\p{Cc}\u2028\u2029]/u.test(text)) return `「${text}」`;
  return JSON.stringify(text).replace(/[\u0085\u2028\u2029]/gu, ch => '\\u' + ch.charCodeAt(0).toString(16).padStart(4, '0'));
}

export function inquiryNote(record, plan) {
  if (plan?.kind !== 'plan') throw new TypeError('请先找出一套可用的追问办法。');
  const {current: table} = record.bundle;
  if (table.actions) throw new TypeError('这份问法只适用于真假表。');
  const name = id => quote(itemLabel(table.columns, id));
  const list = ids => ids.map(name).join('、') || '无';
  const skipped = plan.skipped.map(({column}) => column);
  const excluded = table.columns.map(c => c.id).filter(id =>
    !table.visible.includes(id) && !plan.allowed.includes(id) && !skipped.includes(id));
  const lines = [
    `要判别的是${quote(record.meaning)}是否成立`,
    `原话　${quote(table.question)}`,
    `判断人　${quote(table.observer)}`,
    `范围　${quote(table.scope)}`,
    '',
    `假定眼前的情形就在现表 ${table.rows.length} 行之中，且消息准确。这份问法不核验原话，也不保证能判对新情形。`,
    '追问前先确认消息能独立取得，有权问、来得及等到答复。若问不到、读数未知、情形不在表内或找不到相符的组，就停在“未定”，不要当作“否”。',
    '',
    `已见且可用，不计问数　${list(plan.visible)}`,
    `可追加且已填全，每项一问　${list(plan.allowed)}`,
    `未列为可问　${list(excluded)}`,
    `有缺失，整列跳过　${skipped.map(id => name(id) + (table.visible.includes(id) ? '（已见）' : '（可追加）')).join('、') || '无'}`,
    '',
    '要覆盖表内所有情形，最少得预留几次追问？',
    `事先固定一份清单　${plan.fixed.columns.length} 问　${list(plan.fixed.columns)}`,
    `按已见消息分组，每组固定一份清单　${plan.perGroup} 问`,
    `按每次答复选下一问　${plan.depth} 问`,
  ];

  return [...lines, ...questionSteps(plan, name, '表内结果')].join('\n');
}

// Give questions, never rows, unique destinations across the whole sheet.
// A transferred method yields a prediction, not the target table's answer.
export function questionSteps({visible, groups}, name, result) {
  const lines = [];
  let number = 0;
  function destination(node) {
    if (Object.hasOwn(node, 'answer')) return `${result}为“${answer(node.answer)}”`;
    const mark = `〔${++number}〕`;
    const slot = lines.push('') - 1;
    const yes = destination(node.yes), no = destination(node.no);
    lines[slot] = `${mark}问${name(node.column)}吗？　是 → ${yes}　否 → ${no}`;
    return mark;
  }

  if (groups.some(({root}) => !Object.hasOwn(root, 'answer'))) {
    lines.push('', `按答复追问时，沿箭头找下一题。看到${result}就停。`);
  }
  if (visible.length) lines.push('先找已见消息全部相符的那一组。');
  for (const [index, group] of groups.entries()) {
    const seen = visible.map((id, i) => `${name(id)}为“${answer(group.seen[i])}”`);
    const start = seen.length ? `第 ${index + 1} 组　${seen.join('，')}` : '从这里开始';
    lines.push('');
    const slot = lines.push('') - 1;
    lines[slot] = `${start} → ${destination(group.root)}`;
  }
  return lines;
}
