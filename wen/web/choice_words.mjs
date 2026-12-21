import {itemLabel} from './reading_edits.mjs';

function short(text, suffix = '') {
  const chars = [...text];
  return chars.length > 16 ? chars.slice(0, 16).join('') + '…' + suffix : text;
}

export function describeOrder(table, signalId, views) {
  const cases = new Map(table.rows.map((row, i) => [row.id, {
    name: `${String(i + 1).padStart(2, '0')}「${short(row.label)}」`, values: row.values,
  }]));
  const name = id => cases.get(id).name;
  const group = rows => rows.slice(0, 2).map(name).join('、') + (rows.length > 2 ? `等 ${rows.length} 行` : '');
  const label = (items, id) => `「${short(itemLabel(items, id), ' [' + id + ']')}」`;
  const action = id => label(table.actions, id);
  const signal = id => label(table.columns, id);
  const message = signal(signalId);
  const others = table.visible.filter(id => id !== signalId);

  function read({kind, cells, unresolved, noAction, fallback}, mode) {
    let gap = '';
    if (unresolved.length) {
      const id = unresolved[0];
      const columns = mode === 'early' ? [signalId, ...others] : others;
      const missing = columns.find(key => cases.get(id).values[key] === null);
      gap = `${name(id)}的${signal(missing)}未知，分组待定。`;
    }
    if (noAction.length) return `${name(noAction[0])}排除了全部选项。${gap}`;
    if (kind === 'blocked') {
      const cell = cells.find(c => !c.upper.length);
      const example = cell.rejects[0];
      return `${group(cell.rows)}没有共同选项。` + (gap || `例如${action(example.action)}在${name(example.row)}不可行。`);
    }
    if (fallback) {
      const policy = fallback.visible.length
        ? '只用填全的可见列，原来各行仍有保证。'
        : '所有行仍可选' + action(fallback.cells[0].lower[0]) + '。';
      return gap + '可以不看缺读数的列。' + policy;
    }
    if (gap) return gap;
    if (kind === 'pending') {
      const missing = cells.find(c => !c.lower.length).missing[0];
      return `还不能定。请核对${name(missing.row)}能否选${action(missing.action)}。`;
    }
    if (mode === 'common') return `所有行都可选${action(cells[0].lower[0])}。`;
    const example = cell => `${group(cell.rows)}可选${action(cell.lower[0])}`;
    if (mode !== 'each' && cells.length <= 2) return cells.map(example).join('。') + '。';
    const count = mode === 'each' ? `${cells.length} 行` : `${cells.length} 组`;
    return `${count}各有可行选项。例如${example(cells[0])}。`;
  }

  const context = others.length ? '其余可见消息照旧。' : '';
  const words = {
    each: '若知道是哪一行再选，' + read(views.each, 'each'),
    common: '若不看消息统一选，' + read(views.common, 'common'),
    late: `${context}若选定后才知道${message}，` + read(views.late, 'late'),
    early: `若先问清${message}再选，` + read(views.early, 'early'),
  };

  // Compare only fully accounted-for splits. An unknown in the old group
  // cannot witness that a newly confirmed choice used to be impossible.
  const byRow = new Map();
  for (const cell of views.early.cells) {
    for (const id of cell.rows) byRow.set(id, cell);
  }
  for (const old of views.late.cells) {
    const parts = new Set(old.rows.map(id => byRow.get(id)));
    if (parts.has(undefined) || parts.size !== 2) continue;
    for (const part of parts) {
      const lost = old.rejects.find(r => part.lower.includes(r.action));
      if (!lost) continue;
      const pick = action(lost.action);
      const value = cases.get(part.rows[0]).values[signalId] ? '是' : '否';
      const change = `只看原来这组，${name(lost.row)}排除了${pick}。若先知道${message}，答“${value}”的${group(part.rows)}就可选${pick}。`;
      return {...words, change, rows: [...old.rows]};
    }
  }
  return {...words, change: '目前还看不出，先知道这条消息能让哪一组多一个可行选项。', rows: []};
}
