import {choiceKind, orderPair, orderViews} from './choice_order.mjs';
import {describeOrder} from './choice_words.mjs';
import {replyPanel} from './choice_reply_panel.mjs';
import {timingNote} from './choice_time.mjs';
import {emitOrderWenz} from './choice_wenz.mjs';
import {itemLabel} from './reading_edits.mjs';
import {serializeBundle} from './response.mjs';

const $ = name => document.getElementById('order-' + name);
const questions = {
  each: '每种情形各有可行的选项吗？',
  common: '有同一个选项适合所有情形吗？',
  late: '先选择，后得知，能保证选对吗？',
  early: '先得知，再选择，能保证选对吗？',
};
const results = {rule: ['能', 'correct'], blocked: ['不能', 'wrong'], pending: ['待核', 'pending']};
const clocks = ['left', 'wait', 'act'];

// Time is a local exploration. Never transplant the previous wait or
// deadline into a new question, handoff, or signal.
export function resetOrder() {
  $('signal').replaceChildren();
  $('reply').replaceChildren();
  for (const field of clocks) $(field).value = '';
}

export function renderOrder({bundle, enabled, el, button, download, useVisible}) {
  const table = bundle.current;
  const panel = document.getElementById('order');
  panel.hidden = !enabled || !table.actions;
  if (panel.hidden) return;
  const select = $('signal');
  const previous = select.value;
  const name = id => itemLabel(table.columns, id);
  const appended = table.visible.length === bundle.before.visible.length + 1
    && bundle.before.visible.every((id, i) => table.visible[i] === id)
    ? table.visible.at(-1) : null;
  select.replaceChildren(...table.columns.map(c => new Option(name(c.id), c.id)));
  const active = table.columns.some(c => c.id === previous);
  select.value = active ? previous : appended ?? table.columns.find(c => !table.visible.includes(c.id))?.id ?? table.columns[0].id;
  const clearTimes = () => { for (const field of clocks) $(field).value = ''; };
  if (!active) clearTimes();

  function refresh() {
    const signal = select.value;
    const other = table.visible.filter(id => id !== signal);
    const views = orderViews(table, signal);
    const words = describeOrder(table, signal, views);
    replyPanel($('reply'), table, signal, views, {button, el, download});
    const current = table.visible.includes(signal) ? 'early' : 'late';
    $('rest').textContent = other.length ? '两次都知道 ' + other.map(name).join('、') + '。' : '除此之外，两次都没有其他消息。';
    function card(key) {
      const [answer, color] = results[choiceKind(views[key])];
      const node = el('section', '', el('h3', '', questions[key], el('strong', color, answer)), el('p', '', words[key]));
      if (key === current) node.append(el('small', '', '下表现在按这种顺序选。'));
      else if (key === 'late' || key === 'early') {
        node.append(button('让下表按这个顺序选', () => useVisible(key === 'early' ? [...other, signal] : other), 'link'));
      }
      return node;
    }
    $('fixed').replaceChildren(card('each'), card('common'));
    $('stages').replaceChildren(card('late'), card('early'));
    const links = words.rows.map(id => {
      const i = table.rows.findIndex(r => r.id === id);
      return button('看第 ' + (i + 1) + ' 行', () => document.getElementById('row-' + id).focus(), 'link');
    });
    const group = links.length > 6
      ? [el('details', '', el('summary', '', '查看这组的 ' + links.length + ' 行'), ...links)] : links;
    $('change').replaceChildren(el('p', '', words.change), ...group);
    function time() {
      $('time').textContent = timingNote(views, Object.fromEntries(clocks.map(k => [k, $(k).value])));
    }
    for (const k of clocks) $(k).oninput = time;
    time();
    $('warning').textContent = '';
    $('export').onclick = () => {
      try {
        const pair = orderPair(table, signal);
        download(serializeBundle(pair), 'order.json');
      } catch (err) {
        $('warning').textContent = '未导出。' + (err.message.includes('1 MiB') ? '复制现表后两版合计超过 1 MiB。' : err.message);
      }
    };
    $('source').onclick = () => {
      try {
        const generated = emitOrderWenz(table);
        for (const key of ['each', 'common']) {
          if (views[key].kind !== (generated[key] ? 'rule' : 'blocked')) throw new Error('表格与生成的判定不同，请检查。');
        }
        download(generated.source, 'order.wenz', 'text/plain');
        $('warning').textContent = '已生成源码。请另用《文》核验。';
      } catch (err) {
        $('warning').textContent = '未生成量词证明。' + err.message;
      }
    };
  }
  select.onchange = () => { clearTimes(); refresh(); };
  panel.ontoggle = () => { if (panel.open) refresh(); };
  if (panel.open) refresh();
}
