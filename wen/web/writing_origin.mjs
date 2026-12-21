import {fromQuestion, recordOf} from './claim_draft.mjs';
import {formatClaim} from './claim_parse.mjs';
import {suggestReading} from './writing_phrase.mjs';

// Keep the author's exact words apart from the proposed sentence. Only a
// confirmed sentence contributes columns, and it supplies no observations.
export function mountOrigin(host, {onConfirm, onEdit}) {
  function el(tag, className, ...children) {
    const node = host.ownerDocument.createElement(tag);
    node.className = className;
    node.append(...children);
    return node;
  }
  function area(name, placeholder, value = '', rows = 1) {
    const field = el('textarea', '');
    field.id = 'origin-' + name;
    field.rows = rows;
    field.placeholder = placeholder;
    field.value = value;
    return field;
  }
  function button(name, text) {
    const control = el('button', 'primary', text);
    control.id = 'origin-' + name;
    control.type = 'button';
    return control;
  }
  function checkText(text, label) {
    if ([...text].length > 500) throw new Error(label + '最多写 500 个字。');
    if (/[\uD800-\uDFFF]/u.test(text)) throw new Error(label + '里有不完整的字符，请重新输入。');
  }

  const raw = area('raw', '只要书在馆，就能借到书。');
  raw.setAttribute('aria-label', '原话');
  const read = button('read', '读一读');
  const error = el('p', 'origin-error');
  error.setAttribute('role', 'alert');
  error.hidden = true;
  function feedback(message) {
    error.hidden = !message;
    error.textContent = message;
  }
  const entry = el('div', 'origin-entry', raw, read);
  const root = el('div', 'writing-origin', entry, error);
  const previous = el('details', 'origin-previous');
  host.replaceChildren(root);

  let active = null;
  raw.oninput = () => {
    // Save text only, never controls or a binding to the new wording.
    if (active) {
      const list = el('dl', '');
      for (const [label, value] of active.snapshot()) {
        list.append(el('dt', '', label), el('dd', '', value || '（未填）'));
      }
      previous.replaceChildren(el('summary', '', '上一稿（只供参照）'), list);
      previous.open = false;
      active.panel.remove();
      active = null;
      root.append(error, previous);
      read.hidden = false;
      feedback('原话改了，请重新读一读。');
    } else feedback('');
    onEdit();
  };
  read.onclick = () => {
    const source = raw.value;
    try {
      if (!source.trim()) throw new Error('请先写下你想说的话。');
      checkText(source, '原话');
      review(source, suggestReading(source));
    } catch (err) {
      feedback(err.message);
    }
  };

  function review(source, guess) {
    const note = el('p', 'origin-note', guess
      ? '我试着这样读。哪里偏了，请直接改。'
      : '我还没读准。请在下面自己填，原话会保留。');
    const conditions = area('conditions', '书在馆\n借书证有效', guess?.conditions.join('\n'), 2);
    const outcome = area('outcome', '能借到书', guess?.outcome);
    const fields = el('div', 'origin-fields',
      el('label', '', '条件，每行一个', conditions),
      el('label', '', '结果，答案为“是”表示什么？', outcome));
    const directions = el('fieldset', 'origin-modes', el('legend', '', '你想说到哪一步？'));
    const modes = [
      ['if', '只要…就…', '条件齐了就够。不承诺每一项都必需。'],
      ['onlyIf', '只有…才…', '条件缺一不可。不承诺齐了就够。'],
      ['iff', '当且仅当', '两头都承诺。齐了就够，缺一不可。'],
    ].map(([mode, title, explanation]) => {
      const radio = el('input', '');
      radio.type = 'radio';
      radio.name = 'origin-mode';
      radio.value = mode;
      radio.checked = guess?.mode === mode;
      directions.append(el('label', 'origin-pick', radio,
        el('span', '', el('strong', '', title), ' ', explanation)));
      return {mode, title, radio};
    });
    const selected = () => modes.find(item => item.radio.checked);
    const observer = area('observer', '借书的人');
    const scope = area('scope', '今天闭馆前');
    const context = el('div', 'origin-context',
      el('label', '', '谁来判断？（可不填）', observer),
      el('label', '', '在什么范围内？（可不填）', scope));
    const preview = el('p', 'origin-preview');
    preview.setAttribute('role', 'status');
    const confirm = button('confirm', '确认这句，开始记事');
    const panel = el('div', 'origin-review', note, fields, directions, context, preview,
      el('small', '', '原话中未写进判断的内容不会核验。改动原话后，上一稿只供参照。'), error, confirm);
    active = {
      panel,
      snapshot: () => [
        ['原话', source], ['条件', conditions.value], ['结果', outcome.value],
        ['方向', selected()?.title], ['谁来判断', observer.value], ['范围', scope.value],
      ],
    };
    read.hidden = true;
    root.append(panel);

    function update() {
      feedback('');
      preview.textContent = '';
      confirm.disabled = true;
      try {
        if (source !== raw.value) throw new Error('原话改了，请重新读一读。');
        if (!conditions.value.trim()) throw new Error('请先写出条件。');
        if (!outcome.value.trim()) throw new Error('请写出结果。');
        const mode = selected()?.mode;
        if (!mode) throw new Error('请选一个方向。');
        const sentence = formatClaim({mode, conditions: conditions.value.split('\n'), outcome: outcome.value});
        preview.textContent = sentence;
        checkText(observer.value, '观察者');
        checkText(scope.value, '范围');
        confirm.disabled = false;
        return sentence;
      } catch (err) {
        feedback(err.message);
      }
    }
    panel.oninput = () => {
      onEdit();
      update();
    };
    confirm.onclick = () => {
      if (active?.panel !== panel) return;
      const sentence = update();
      if (!sentence) return;
      try {
        const {bundle, draft} = fromQuestion(source, sentence);
        for (const table of [bundle.before, bundle.current]) {
          if (observer.value.trim()) table.observer = observer.value;
          if (scope.value.trim()) table.scope = scope.value;
        }
        onConfirm(recordOf(bundle, draft));
      } catch (err) {
        feedback(err.message);
      }
    };
    feedback('');
    confirm.disabled = true;
    if (guess) update();
    note.tabIndex = -1;
    note.focus({preventScroll: true});
  }
}
