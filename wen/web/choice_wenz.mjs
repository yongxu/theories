// Both closed formulas refer to the same cells. A balanced fold keeps even
// 128 rows × 12 actions within 11 levels of Boolean operations.
import {checkFlags, checkTable, entries} from './reading.mjs';
import {maxActions} from './response.mjs';

function fold(op, terms) {
  if (terms.length === 1) return terms[0];
  const mid = Math.floor(terms.length / 2);
  return `(${op} ${fold(op, terms.slice(0, mid))} ${fold(op, terms.slice(mid))})`;
}

function judgment(name, expression, holds) {
  // The kernel must reduce the actual matrix expression to 真 or 空.
  const claim = name + '可选';
  const theorem = holds ? `${claim} := 真立`
    : `(非 ${claim}) := (函 ([据 : ${claim}]) 据)`;
  return [
    `(出 用 透 ${claim} (理) () : 理境 := (然真 ${expression}))`,
    `(出 律 藏 ${name}判定 (理) () : ${theorem})`,
  ];
}

export function emitOrderWenz(table) {
  checkTable(table, 'table', 'ok', ['actions']);
  const ids = entries(table.actions, maxActions, ['id', 'label'], 'table.actions');
  const actions = [...ids];
  const matrix = table.rows.map((row, i) => {
    checkFlags(row.ok, ids, `table.rows[${i}].ok`);
    return actions.map(id => {
      const value = row.ok[id];
      if (typeof value !== 'boolean') throw new TypeError(`请先补全行 ${row.id} 的行动 ${id} 是否可行。`);
      return value;
    });
  });

  const each = matrix.every(row => row.some(Boolean));
  const common = actions.some((_, j) => matrix.every(row => row[j]));
  // Only validated ASCII ids enter comments. No display text is copied.
  const lines = [
    '; 只核对所列各行和行动。是否能凭当时可见的读数作选择，要另行判断。',
    `; ${actions.map((id, j) => `项${j + 1}（${id}）`).join('、')}`,
    '(子 行动次序',
  ];
  const cells = matrix.map((row, i) => {
    lines.push(`; 行${i + 1}（${table.rows[i].id}）`);
    return row.map((value, j) => {
      const name = `行${i + 1}项${j + 1}`;
      lines.push(`(出 用 透 ${name} (理) () : 然否 := ${value ? '真然' : '假然'})`);
      return name;
    });
  });

  const byRow = cells.map(row => fold('然或', row));
  const byAction = actions.map((_, j) => fold('然合', cells.map(row => row[j])));
  lines.push('',
    '; 每行至少有一个可行的行动，允许各行选得不同。',
    ...judgment('逐行', fold('然合', byRow), each), '',
    '; 有同一个行动在每行都可行。',
    ...judgment('共同', fold('然或', byAction), common),
    ')', '');
  return {source: lines.join('\n'), each, common};
}
