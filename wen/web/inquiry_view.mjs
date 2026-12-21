// The table before disclosure is constructed from the visible columns and
// opened rows only. No row label, hidden id, assessment or hint goes into it.
import {inquiryLimits} from './inquiry_limits.mjs';
import {itemLabel} from './reading_edits.mjs';

const names = {holds: '表内成立', refuted: '有反例', vacuous: '未被反驳，但没有同真行'};
const reading = value => value === null ? '未知' : value ? '是' : '否';

function el(tag, text) {
  const item = document.createElement(tag);
  if (text !== undefined) item.textContent = text;
  return item;
}

export function showInquiry(target, table, rule, outcome, opened, onOpen) {
  const visible = table.columns.filter(c => table.visible.includes(c.id));
  const hidden = table.columns.filter(c => !table.visible.includes(c.id));
  const headings = el('tr');
  for (const label of ['情形', ...visible.map(c => itemLabel(table.columns, c.id)), '材料']) {
    headings.append(el('th', label));
  }
  target.replaceChildren(headings);
  for (const [i, row] of table.rows.entries()) {
    const tr = el('tr'), n = '第 ' + (i + 1) + ' 行', cell = el('td');
    tr.append(el('td', n));
    for (const col of visible) tr.append(el('td', reading(row.values[col.id])));
    tr.append(cell);
    target.append(tr);
    const display = () => {
      const facts = el('td');
      facts.colSpan = visible.length + 2;
      const result = rule.action === null ? row.answer : row.ok[rule.action];
      const extra = hidden.map(c => itemLabel(table.columns, c.id) + '　' + reading(row.values[c.id]));
      extra.push(outcome + '　' + reading(result));
      facts.textContent = extra.join('　·　');
      const detail = el('tr');
      detail.className = 'opened';
      detail.append(facts);
      cell.replaceChildren(el('span', '已展开'));
      tr.after(detail);
      return detail;
    };
    if (opened.includes(row.id)) display();
    else {
      const button = el('button', '查看');
      button.type = 'button';
      button.setAttribute('aria-label', '查看' + n);
      button.onclick = () => {
        if (!onOpen(row.id)) return;
        display().scrollIntoView({block: 'nearest', inline: 'nearest'});
        cell.tabIndex = -1;
        cell.focus({preventScroll: true});
      };
      cell.append(button);
    }
  }
}

function openedRows(table, opened) {
  if (!opened.length) return '没有展开额外材料';
  return '依次展开了第 ' + opened.map(id => table.rows.findIndex(r => r.id === id) + 1).join('、') + ' 行';
}

export function inquiryNote(first, table) {
  const {opened, response} = first.inquiry;
  const note = el('div');
  note.className = 'own-reading';
  note.append(el('strong', '本轮显示程序判断前 · 首稿'), el('p', openedRows(table, opened) + '。'));
  if (response) {
    note.append(el('p', '判断从「' + first.decision + '」到「' + response.decision + '」。'),
      el('p', '根据　' + response.reason), el('p', '当时打算　' + response.action));
  } else note.append(el('p', '没有另记判断，随后页面显示了结果。'));
  return note;
}

// Reconstruct the reader's information even after later edits. A witness
// gives a hypothetical projection only; it never modifies the original.
export function inquirySummary(first, {record, rule}) {
  const table = record.bundle.current;
  const {opened} = first.inquiry;
  const {possible, witnesses} = inquiryLimits(table, rule, opened);
  const box = el('div');
  box.append(el('h3', '只凭当时展示的读数，能定到哪一步？'));
  box.append(el('p', openedRows(table, opened) + '。保留首稿可见的读数和这些行已知的值。未展示或未知的格子可各自填是或否。这里不从题面或制度规则另作推断。'));
  let result;
  if (possible.length === 1) result = '所有相容填法都得到「' + names[possible[0]] + '」。';
  else if (!possible.includes('refuted')) {
    result = '无论怎么补，表内都没有反例。还不能定的是，有没有一行同时满足条件和结果。';
  } else {
    result = '只凭这些读数还不能定。不同填法可以得到' + possible.map(k => '「' + names[k] + '」').join('、') + '。';
  }
  box.append(el('strong', result));
  const more = el('details');
  more.append(el('summary', possible.length > 1 ? '比较这些填法' : '看一种相容填法'));
  const differences = [];
  more.append(el('p', '每格依次列出「所有条件同时满足」和「结果成立」的真假。'));
  const grid = el('table'), head = el('tr'), scroll = el('div');
  scroll.className = 'scroll';
  head.append(el('th', '首稿'));
  for (const k of possible) head.append(el('th', names[k]));
  grid.append(head);
  for (const [i, row] of table.rows.entries()) {
    const tr = el('tr');
    tr.append(el('td', '第 ' + (i + 1) + ' 行' + (opened.includes(row.id) ? ' · 已展开' : '')));
    const pairs = possible.map(k => {
      const {left, right} = witnesses[k][i];
      return reading(left) + ' / ' + reading(right);
    });
    if (new Set(pairs).size > 1) {
      tr.className = 'differs';
      differences.push(i + 1);
    }
    for (const pair of pairs) tr.append(el('td', pair));
    grid.append(tr);
  }
  scroll.append(grid);
  if (differences.length) {
    more.append(el('p', '下面的填法只在第 ' + differences.join('、') + ' 行有差别。'));
  }
  more.append(scroll);
  box.append(more, el('p', '这些填法只用来比较可能性，不改动原件。'));
  return box;
}
