import {diagnoseReply, replyPair} from './choice_reply.mjs';
import {choiceKind} from './choice_order.mjs';
import {serializeBundle} from './reading.mjs';
import {itemLabel} from './reading_edits.mjs';

const flag = x => x ? '是' : '否';

// Test the sender separately. In particular, a failed reply is not a
// certificate that the receiver needs this message or cannot act otherwise.
export function replyPanel(host, table, signal, views, {button, el, download}) {
  const name = id => itemLabel(table.columns, id);
  const cases = id => itemLabel(table.rows, id);
  const selected = host.dataset.signal === signal
    ? [...host.querySelectorAll('input:checked')].map(node => node.value) : [];
  host.dataset.signal = signal;
  const inputs = el('fieldset', 'term-list', el('legend', '', '如果不能直接看到「' + name(signal) + '」，回信人能看到什么？'));
  const choices = table.columns.filter(c => c.id !== signal).map(({id}) => {
    const node = el('input');
    node.type = 'checkbox';
    node.value = id;
    node.checked = selected.includes(id);
    inputs.append(el('label', 'builder-pick', node, name(id)));
    return node;
  });
  inputs.append(el('small', '', choices.length
    ? '不勾选时，只能对所有情形回同一句话。这里的勾选不改变收信人能看到什么。'
    : '表里没有其他消息，只能对所有情形回同一句话。可以在下表另加一列再试。'));
  const answer = el('div');
  answer.setAttribute('aria-live', 'polite');

  function show() {
    const source = choices.filter(c => c.checked).map(c => c.value);
    const proof = diagnoseReply(table, signal, source);
    const {kind, visible, witness, cells, unresolved} = proof;
    answer.replaceChildren();
    if (kind === 'blocked') {
      answer.append(el('p', 'wrong', '凭所选消息，回信人分不清「' + cases(witness[0]) + '」和「' + cases(witness[1]) +
        '」。前者要答“是”，后者要答“否”，没法保证照实回答。'));
      for (const id of witness) {
        answer.append(button('看第 ' + (table.rows.findIndex(r => r.id === id) + 1) + ' 行',
          () => document.getElementById('row-' + id).focus(), 'link'));
      }
    } else if (kind === 'pending') {
      answer.append(el('p', 'pending', '所选消息或要回的内容还没填齐。当前检查未定，没有穷尽每种补法。'));
    } else {
      answer.append(el('p', 'correct', '在这张表里，凭' + (visible.length ? '「' + visible.map(name).join('」「') + '」' : '固定的一句答复') +
        '就能如实回答。' + (source.length > visible.length ? '没有用到未填全的列。' : '')));
      const list = el('details', 'reply-list', el('summary', '', '核对 ' + cells.length + ' 组读数和答复'));
      for (const cell of cells) {
        const seen = cell.seen.map((v, i) => '「' + name(visible[i]) + '」为' + flag(v)).join('，');
        list.append(el('p', '', (seen || '所有情形') + '　→　答“' + flag(cell.answer) + '”'));
      }
      answer.append(list);
    }
    if (unresolved.length) {
      answer.append(el('p', '', '原选列或所问列有空缺，共 ' + unresolved.length + ' 行。先看「' + cases(unresolved[0]) + '」。'));
    }
    const link = choiceKind(views.late) === 'rule' ? '收信人不等这句也有可行选法。'
      : choiceKind(views.early) === 'blocked' ? '即使提前收到正确答复，收信人仍不能保证选对。'
      : choiceKind(views.early) === 'pending' ? '收到答复能否选对，还要核对行动表。'
      : kind === 'rule' ? '假如这句答复及时送达，收信人结合原有消息就有可行选法。'
      : '上面的提前选法假定能收到正确答复。眼下还不能靠这位回信人作保证。';
    const error = el('p', 'pending');
    answer.append(el('p', '', link), button('导出回信人两版表', () => {
      try {
        download(serializeBundle(replyPair(table, signal, source)), 'reply.json');
        error.textContent = '';
      } catch (err) {
        error.textContent = '未能导出。' + (err.message.includes('1 MiB') ? '两版合计超过 1 MiB。' : err.message);
      }
    }), error, el('small', '', '原表不看任何消息，现表按上面的列复查。这里仅问能否如实答这一列，未验证传递、时限或其他沟通方式。'));
  }
  inputs.onchange = show;
  host.replaceChildren(inputs, answer);
  show();
}
