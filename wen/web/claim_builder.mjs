import {formatClaim, parseClaim} from './claim_parse.mjs';

// A sentence names a column or action by its wording alone.
function unique(items, label) {
  const matches = items.filter(item => item.label === label);
  return matches.length === 1 ? matches[0] : null;
}

function confirmed(table, draft) {
  if (!draft || draft.stale) return null;
  let claim;
  try {
    claim = parseClaim(draft.sentence);
  } catch {
    return null;
  }
  if (table && !claim.conditions.every(label => unique(table.columns, label))) return null;
  if (table?.actions) {
    const action = unique(table.actions, claim.outcome);
    if (!action || action.id !== draft.meaning) return null;
  } else if (claim.choice || claim.outcome !== draft.meaning) return null;
  return claim;
}

// This lives inside the editor's form. Only the editor can confirm a claim.
export function mountBuilder(host, {table, draft, use}) {
  function el(tag, ...children) {
    const node = host.ownerDocument.createElement(tag);
    node.append(...children);
    return node;
  }
  function phrase(value, placeholder, rows = 1) {
    const field = el('textarea');
    field.rows = rows;
    field.placeholder = placeholder;
    field.value = value ?? '';
    return field;
  }
  function pick(group, type, value, text, checked) {
    const control = el('input');
    control.type = type;
    control.value = value;
    control.checked = checked;
    const label = el('label', control, text);
    label.className = 'builder-pick';
    group.append(label);
    return control;
  }

  const initial = confirmed(table, draft);
  const actions = table?.actions;
  const panel = el('details', el('summary', '分步写'));
  panel.className = 'claim-builder';
  const first = el('fieldset', el('legend', '1　哪些条件要一起满足？'));
  let conditions;
  if (table) {
    // Preserve the writer's order when reopening a conjunction.
    const names = initial?.conditions ?? [];
    const columns = [...names.map(name => unique(table.columns, name)),
      ...table.columns.filter(c => !names.includes(c.label))];
    const boxes = columns.map(({label, id}) => {
      const repeated = !unique(table.columns, label);
      const text = repeated ? label + '（重名，请先改列名）' : label;
      const box = pick(first, 'checkbox', id, text, names.includes(label));
      box.disabled = repeated;
      return box;
    });
    conditions = () => columns.filter((_, i) => boxes[i].checked && !boxes[i].disabled).map(c => c.label);
  } else {
    const lines = phrase(initial?.conditions.join('\n'), '书在馆\n借书证有效', 2);
    first.append(el('label', '每行写一个条件，不用加引号。', lines));
    conditions = () => lines.value.split('\n');
  }
  panel.append(first);

  let result;
  if (actions) {
    result = el('select');
    for (const {id, label} of [{id: '', label: '请选择'}, ...actions]) {
      const repeated = id !== '' && !unique(actions, label);
      const option = el('option', repeated ? label + '（重名，请先改名）' : label);
      option.value = id;
      option.disabled = repeated;
      result.append(option);
    }
    result.value = initial ? draft.meaning : '';
    panel.append(el('label', '2　想核对哪个行动能不能选？', result));
  } else {
    result = phrase(initial?.outcome, '今天能借到');
    panel.append(el('label', '2　答案为“是”表示什么？', result));
  }

  const third = el('fieldset', el('legend', '3　你想承诺到哪一步？'));
  const modes = [
    ['if', '只要…就…　条件齐了就够。不承诺每一项都必需。'],
    ['onlyIf', '只有…才…　条件缺一不可。不承诺齐了就够。'],
    ['iff', '当且仅当　两个方向都承诺。齐了就够，缺一不可。'],
  ].map(([mode, text]) => {
    const radio = pick(third, 'radio', mode, text, initial?.mode === mode);
    radio.name = 'claim-builder-direction';
    return radio;
  });
  const preview = el('p');
  preview.setAttribute('role', 'status');
  const fill = el('button', '填入这句话');
  fill.type = 'button';
  panel.append(third, preview, fill, el('small', ' 填入后，请再读一遍并确认含义。'));

  function update() {
    try {
      const terms = conditions();
      if (!terms.length || terms.some(text => !text.trim())) {
        throw new Error(table ? '请至少选一个条件。' : '请写出条件，每行一项，不留空行。');
      }
      const meaning = result.value;
      let outcome = meaning;
      if (actions) {
        const action = actions.find(a => a.id === meaning);
        if (!action || !unique(actions, action.label)) throw new Error('请选择一个没有重名的行动。');
        outcome = action.label;
      } else if (!meaning.trim()) throw new Error('请写出答案为“是”时的结果。');
      const mode = modes.find(radio => radio.checked)?.value;
      if (!mode) throw new Error('请选定你要说的方向。');
      const sentence = formatClaim({mode, conditions: terms, outcome, choice: !!actions});
      preview.className = 'builder-preview';
      preview.textContent = sentence;
      fill.disabled = false;
      return {sentence, meaning};
    } catch (error) {
      preview.className = 'builder-preview pending';
      preview.textContent = error.message;
      fill.disabled = true;
    }
  }
  panel.oninput = update;
  fill.onclick = () => {
    const next = update();
    if (!next) return;
    panel.open = false;
    use(next);
  };
  host.replaceChildren(panel);
  update();
}
