export function el(tag, ...contents) {
  const node = document.createElement(tag);
  node.append(...contents);
  return node;
}
export function save(data, filename) {
  const type = filename.endsWith('.json') ? 'application/json' : 'text/plain;charset=utf-8';
  const a = el('a');
  a.href = URL.createObjectURL(new Blob([data], {type}));
  a.download = filename;
  a.click();
  setTimeout(() => URL.revokeObjectURL(a.href), 30000);
}
export function grid(headings, rows) {
  const table = el('table', el('thead', el('tr', ...headings.map(h => el('th', h)))));
  const body = el('tbody');
  for (const cells of rows) body.append(el('tr', ...cells.map(c => c instanceof Element ? c : el('td', c))));
  table.append(body);
  return table;
}
