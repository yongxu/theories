import {knownPolicy} from './choice_order.mjs';
import {renderOrder, resetOrder} from './choice_panel.mjs';
import {renderClaim} from './claim_panel.mjs';
import {carryDraft, sampleClaim} from './claim_draft.mjs';
import {parseClaimRecord} from './claim_record.mjs';
import {meaningWarning} from './claim_trace.mjs';
import {
  alternatives, maxBytes, maxColumns, maxRows, parseJson, schema,
} from './reading.mjs';
import {maxActions, schema as responseSchema} from './response.mjs';
import {actionName, appendCase, differentAnswers, editContext, engine, itemLabel, reconsider, setAction, workingSignals} from './reading_edits.mjs';

const $ = id => document.getElementById(id);
const storageKey = 'jiandao_living_lang';
let lang = new URLSearchParams(location.search).get('lang');
if (!lang) {
  try { lang = localStorage.getItem(storageKey); } catch { /* storage is optional */ }
}
const t = (zh, en) => lang === 'en' ? en : zh;
const word = value => value === null ? t('未知', 'Unknown') : value ? t('是', 'Yes') : t('否', 'No');
const number = i => String(i + 1).padStart(2, '0');
const join = list => list.join(t('、', ', '));
const names = (table, ids) => join(ids.map(id => itemLabel(table.columns, id)))
  || t('无需读数', 'No signals');
const caseName = (table, id) => {
  const i = table.rows.findIndex(row => row.id === id);
  return number(i) + ' ' + table.rows[i].label;
};
const statuses = () => ({
  correct: bundle.current.actions ? t('可行', 'Works') : t('相符', 'Match'),
  wrong: bundle.current.actions ? t('不可行', 'Fails') : t('不符', 'Mismatch'),
  unseen: t('未见', 'Unseen'),
  changed: t('仅对照', 'Changed'), unknown: t('待核', 'Unknown'),
});

function el(tag, cls, ...children) {
  const node = document.createElement(tag);
  if (cls) node.className = cls;
  node.append(...children);
  return node;
}

function button(label, action, cls, hint) {
  const node = el('button', cls, label);
  node.type = 'button';
  node.onclick = action;
  if (hint) {
    node.title = hint;
    node.setAttribute('aria-label', hint);
  }
  return node;
}

let bundle, draft = null;
const examples = new Map();
let version = 0;
let example = null;
const history = [];

// Only the examples supply answers. The editor never infers them from a label.
function loadExample(which) {
  if (which === 'own' || which === 'choice') {
    const table = {
      question: t('你想问什么？', 'What do you want to ask?'),
      observer: t('谁来判断尚未说明', 'Observer unspecified'), scope: t('时刻和前提待补', 'Time and assumptions unspecified'),
      columns: [{id: 'c1', label: t('信号一', 'Signal 1')}], visible: ['c1'],
      rows: [{id: 'r1', label: t('第一种情形', 'First case'), values: {c1: null}, answer: null}],
    };
    if (which === 'choice') {
      table.actions = [{id: 'a1', label: t('选项一', 'Option 1')}];
      table.rows[0].ok = {a1: null};
      delete table.rows[0].answer;
    }
    return {schema: table.actions ? responseSchema : schema, before: structuredClone(table), current: table};
  }
  const next = structuredClone(examples.get(['open', 'joke'].includes(which) ? 'access' : which));
  for (const side of ['before', 'current']) {
    const table = next[side];
    if (which === 'adapter') {
      if (lang === 'en') {
        table.question = 'Which single cable should I bring for tomorrow’s presentation?';
        table.observer = 'The person packing today';
        table.scope = 'The laptop outputs USB-C or Mini DP. The projector takes HDMI or VGA. We know the first port and can ask about the second. Assume each cable works exactly when both ends match. No swaps.';
        table.columns[0].label = 'Laptop outputs USB-C';
        table.columns[1].label = 'Projector takes HDMI';
        table.actions.forEach((a, i) => {
          a.label = ['USB-C to HDMI', 'USB-C to VGA', 'Mini DP to HDMI', 'Mini DP to VGA'][i];
          table.rows[i].label = a.label;
        });
      }
      continue;
    }
    if (which === 'pickup' || which === 'rehearsal') {
      if (lang === 'en') {
        const choice = which === 'rehearsal';
        table.question = choice ? 'Can we book a rehearsal time before we know the lineup?'
          : 'Can I collect my parcel from the locker now?';
        table.observer = choice ? 'The person booking today' : 'The recipient';
        table.scope = choice ? 'Each lineup has a time. We must book once, for everyone, and cannot change it.'
          : '“It has arrived. Can I pick it up today?” Here we ask about self-service now. An expired code might be replaced this afternoon.';
        const columns = choice ? ['Morning works'] : ['At the station', 'Valid code', 'Locker working'];
        const labels = choice ? ['Lineup A', 'Lineup B', 'Lineup C']
          : ['In transit, no code', 'Ready', 'Code expired', 'Code sent in advance', 'Locker down'];
        table.columns.forEach((c, i) => { c.label = columns[i]; });
        table.rows.forEach((r, i) => { r.label = labels[i]; });
        table.actions?.forEach((a, i) => { a.label = ['Morning', 'Noon', 'Evening'][i]; });
      }
      continue;
    }
    if (lang === 'en') {
      table.question = 'Can I enter the shop with my stroller now?';
      table.observer = 'Customer outside';
      table.scope = side === 'before'
        ? 'East has stairs only. West has a ramp. Consider these three cases and no other barriers.'
        : 'East has stairs only. West can open alone. The ramp may close for repairs. Ignore other barriers.';
      table.columns.forEach((c, i) => { c.label = ['East open', 'West open', 'Ramp usable'][i]; });
      const labels = ['Both closed', 'East only', 'Both open', 'West only', 'Both open, ramp closed'];
      table.rows.forEach((r, i) => { r.label = labels[i]; });
    }
    if (which === 'open') {
      table.question = t('至少有一扇门开着吗？', 'Is at least one door open?');
      if (side === 'before') table.visible = ['east'];
      for (const r of table.rows) r.answer = r.values.east || r.values.west;
    } else if (which === 'joke') {
      table.question = t('本店有两扇门吗？', 'Does this shop have two doors?');
      table.scope = t('老板要求两块牌永远说同一句真话。第二天，顾客还在门外。',
        'The owner wanted both signs to always tell the same truth. Next morning, customers were still outside.');
      table.visible = [];
      for (const r of table.rows) r.answer = true;
    }
  }
  return next;
}

function commit(next, selected = null, nextDraft = null, freshTable = false) {
  engine(next).serializeBundle(next); // Refuse a draft that the next reader could not open.
  if (bundle) {
    if (history.length === 24) history.shift();
    history.push({bundle, example, draft});
  }
  if (selected || freshTable || !bundle || ['question', 'observer', 'scope'].some(k => bundle.current[k] !== next.current[k])
      || JSON.stringify(bundle.current.columns) !== JSON.stringify(next.current.columns)
      || JSON.stringify(bundle.current.actions) !== JSON.stringify(next.current.actions)) resetOrder();
  version++;
  bundle = next;
  draft = nextDraft;
  example = selected;
  $('message').textContent = '';
  render();
}

function update(edit, focusId) {
  const next = structuredClone(bundle);
  try {
    edit(next.current);
    commit(next, null, carryDraft(bundle, next, draft));
    if (focusId) $(focusId)?.focus({preventScroll: true});
    return true;
  } catch (error) {
    render();
    if ($('editor').open) throw error;
    $('message').textContent = t('修改未生效。', 'Edit not applied. ') + error.message;
  }
}

// Keep identities stable across both snapshots, even when a column is removed.
function fresh(collection, prefix) {
  const used = new Set([...bundle.current[collection], ...bundle.before[collection]].map(x => x.id));
  let n = 1;
  while (used.has(prefix + n)) n++;
  return prefix + n;
}

function editor(title, fields, hint, save, remove, confirmAnswers, removeLabel) {
  version++; // An older file read must not swap the table beneath this draft.
  const box = $('editor');
  $('edit-title').textContent = title;
  $('edit-hint').textContent = hint;
  $('invalid').textContent = '';
  $('fields').replaceChildren();
  const controls = fields.map(([name, value]) => {
    const field = el('textarea');
    field.rows = value.length > 32 ? 3 : 2;
    field.value = value;
    field.required = true;
    $('fields').append(el('label', '', name, field));
    return field;
  });
  if (confirmAnswers) $('fields').append(confirmAnswers);
  $('remove').hidden = !remove;
  if (remove) {
    $('remove').textContent = removeLabel || t('删除此列', 'Delete signal');
    $('remove').onclick = () => { remove(); box.close(); };
  }
  box.querySelector('form').onsubmit = event => {
    event.preventDefault();
    const values = controls.map(field => field.value);
    if (values.some(v => !/\P{White_Space}/u.test(v) || [...v].length > 500)) {
      $('invalid').textContent = t('请填写每一项，每项最多 500 字。', 'Fill each field with 1–500 characters.');
      return;
    }
    try {
      save(...values);
      box.close();
    } catch (error) {
      $('invalid').textContent = t('修改未生效。', 'Edit not applied. ') + error.message;
    }
  };
  box.showModal();
  controls[0].select();
}

function startQuestion(which) {
  editor(t('先写下你想问的原话', 'Start in your own words'), [
    [which === 'choice' ? t('你想做什么决定？', 'What decision are you facing?') : t('你想问什么？', 'What do you want to ask?'), ''],
  ], t('原话会留在原表里。接下来点「改问题和条件」，说明谁在什么时候要知道什么。',
    'Your words stay in the original table. Next, edit the question and scope to specify who needs to know what, and when.'),
  question => {
    const initial = loadExample(which);
    initial.before.question = initial.current.question = question;
    commit(initial);
  });
}

function editQuestion() {
  const {question, observer, scope} = bundle.current;
  const keep = el('input');
  keep.type = 'checkbox';
  editor(t('问题和条件', 'Question and assumptions'), [
    [bundle.current.actions ? t('要做哪个选择？', 'What decision?') : t('要回答的真假问题', 'Yes or no question'), question],
    [t('谁要知道', 'Who needs to know?'), observer],
    [t('原话怎么理解？写下时刻、条件和另一种可能的解释。', 'Give the original wording, time, assumptions and another possible reading.'), scope],
  ], t('更改问句会清空现表答案。只改观察者或条件时，核对过的答案可以保留。原表不变。',
    'A new question clears the answers. When only the observer or scope changes you can keep answers you checked. The previous table stays available.'),
  (q, o, s) => update(table => editContext(table, {question: q, observer: o, scope: s}, keep.checked)),
  null, el('label', '', keep, t(' 我已逐行核对新条件下的答案，保留它们。', ' I have checked each answer under the new conditions. Keep them.')));
}

function compareQuestion() {
  const {current} = bundle;
  editor(t('换个问法', 'Try another interpretation'), [
    [t('同样的事，你还可能在问什么？', 'What else could you be asking?'), current.question],
    [t('这一次，哪些条件算数？', 'Which conditions apply this time?'), current.scope],
  ], t('把当前表留作原表，沿用记录，清空新问题的答案。找一行让两种问法给出不同结果。旧的两版可先导出。',
    'Use the current table as the new baseline. Keep its observations and clear all answers. Find a case where the answers differ. Export first to keep the earlier pair.'),
  (question, scope) => {
    if (question === current.question) throw new Error(t('请改写问句。', 'Change the question first.'));
    const next = reconsider(current, question, scope);
    commit(next, null, carryDraft(bundle, next, draft));
  });
}

function editAction(action) {
  const id = action?.id ?? fresh('actions', 'a');
  const remove = action && bundle.current.actions.length > 1
    ? () => update(table => setAction(table, id, null)) : null;
  editor(action ? t('修改选项', 'Edit option') : t('添加选项', 'Add an option'),
    [[t('可以采取什么行动？', 'Which action can you take?'), action?.label ?? '']],
    t('新增或改名后，请逐行确认这个选项是否可行。', 'Check each case after adding or renaming an option.'),
    label => update(table => setAction(table, id, label)), remove, null, t('删除选项', 'Delete option'));
}

function editSignal(column) {
  const id = column?.id ?? fresh('columns', 'c');
  const remove = column && bundle.current.columns.length > 1 ? () => update(table => {
    table.visible = table.visible.filter(x => x !== id);
    table.columns = table.columns.filter(c => c.id !== id);
    for (const r of table.rows) delete r.values[id];
  }) : null;
  editor(column ? t('修改记录', 'Change a signal') : t('加一种记录', 'New signal'),
    [[t('用一个能回答是或否的问题命名', 'A question with a yes or no answer'), column?.label ?? '']],
    t('新列默认不可见。改名后清空该列，留待重新核对。', 'New signals start hidden. Renaming clears the column for review.'),
    label => update(table => {
      if (label === column?.label) return;
      if (column) table.columns.find(c => c.id === id).label = label;
      else table.columns.push({id, label});
      for (const r of table.rows) r.values[id] = null;
    }), remove);
}

function editRow(row, copy = false) {
  const id = row && !copy ? row.id : fresh('rows', 'r');
  const title = !row ? t('补一行', 'Add a case') : copy ? t('再添一种情形', 'Duplicate a case') : t('修改行名', 'Rename case');
  editor(title, [[t('这次遇到了什么', 'What happened?'), row?.label ?? '']],
    copy ? t('只复制当时可见的读数。其余记录和答案留空。', 'Copy only the visible readings. Leave other signals and the answer open.')
      : t('行名只作说明。读数和答案由你分别提供。', 'A label describes the case. You supply the readings and answer.'),
    label => update(table => {
      if (row && !copy) table.rows.find(r => r.id === id).label = label;
      else appendCase(table, id, label, row);
    }, 'row-' + id));
}

function picker(row, column, action) {
  const id = action ? 'ok-' + row.id + '-' + action.id : column ? 'signal-' + row.id + '-' + column.id : 'answer-' + row.id;
  const value = action ? row.ok[action.id] : column ? row.values[column.id] : row.answer;
  const choices = [true, false, null];
  const select = el('select', 'value v' + value);
  select.id = id;
  const table = bundle.current;
  const label = action ? actionName(table, action.id) : column ? names(table, [column.id]) : table.question;
  select.setAttribute('aria-label', caseName(table, row.id) + ' · ' + label);
  for (const option of choices) select.add(new Option(word(option), String(option), false, option === value));
  select.onchange = () => update(table => {
    const r = table.rows.find(item => item.id === row.id);
    const next = choices[select.selectedIndex];
    if (action) r.ok[action.id] = next;
    else if (column) r.values[column.id] = next;
    else r.answer = next;
  }, id);
  return select;
}

function renderSignals(table) {
  const group = $('signals');
  group.replaceChildren(el('span', '', t('当时看得见', 'Visible then')));
  for (const column of table.columns) {
    const input = el('input');
    input.type = 'checkbox';
    input.id = 'see-' + column.id;
    input.checked = table.visible.includes(column.id);
    input.onchange = () => update(next => {
      if (input.checked) next.visible.push(column.id);
      else next.visible = next.visible.filter(id => id !== column.id);
    }, input.id);
    group.append(el('label', '', input, names(table, [column.id])));
  }
}

function renderTable(table, result, replay) {
  const editable = !!replay;
  const header = el('tr', '', el('th', '', t('处境', 'Case')));
  for (const c of table.columns) {
    const label = names(table, [c.id]);
    const name = editable ? button(label, () => editSignal(c), 'link', t('改列名或删除 · ', 'Edit or delete · ') + label) : label;
    header.append(el('th', table.visible.includes(c.id) ? '' : 'hidden-signal', name));
  }
  if (table.actions) {
    for (const a of table.actions) {
      const label = actionName(table, a.id);
      const name = editable ? button(label, () => editAction(a), 'link', t('改选项 · ', 'Edit option · ') + label) : label;
      header.append(el('th', 'actual', name));
    }
  } else header.append(el('th', 'actual', t('答案', 'Answer')));
  if (editable) header.append(el('th', '', table.actions ? t('旧选择', 'Old pick') : t('旧读法', 'Old rule')), el('th', 'actions', t('操作', 'Edit')));
  const body = el('tbody');
  table.rows.forEach((row, i) => {
    const name = editable ? button(row.label, () => editRow(row), 'link', t('改行名 · ', 'Rename · ') + row.label) : row.label;
    const title = el('th', 'case', el('span', 'ordinal', number(i)), name);
    title.scope = 'row';
    title.title = row.id;
    const witness = result.witness?.includes(row.id) || result.noAction?.includes(row.id)
      || result.cells?.some(c => !c.upper.length && c.rejects.some(x => x.row === row.id));
    const tr = el('tr', witness ? 'witness' : '', title);
    if (editable) {
      tr.id = 'row-' + row.id;
      tr.tabIndex = -1;
    }
    for (const c of table.columns) {
      tr.append(el('td', table.visible.includes(c.id) ? '' : 'hidden-signal',
        editable ? picker(row, c) : word(row.values[c.id])));
    }
    if (table.actions) {
      for (const a of table.actions) {
        tr.append(el('td', 'actual', editable ? picker(row, null, a) : word(row.ok[a.id])));
      }
    } else tr.append(el('td', 'actual', editable ? picker(row) : word(row.answer)));
    if (editable) {
      const old = replay[i];
      const cell = el('td', 'old');
      if (old) {
        if (old.output !== null) cell.append(table.actions ? actionName(bundle.before, old.output) : word(old.output));
        cell.append(el('span', old.status, statuses()[old.status]));
      } else cell.append('—');
      const duplicate = button(t('复制', 'Copy'), () => editRow(row, true), 'link', t('复制 · ', 'Duplicate · ') + row.label);
      duplicate.disabled = table.rows.length === maxRows;
      const remove = button('×', () => update(next => next.rows.splice(i, 1)), 'remove',
        t('移除 · ', 'Remove · ') + row.label);
      remove.disabled = table.rows.length === 1;
      tr.append(cell, el('td', 'actions', duplicate, remove));
    }
    body.append(tr);
  });
  const grid = el('table', '', el('thead', '', header), body);
  grid.setAttribute('aria-label', table.question);
  return grid;
}

function renderRule(table, result) {
  const list = el('dl', 'lookup');
  for (const entry of result.rule) {
    const labels = entry.seen.map((v, i) => {
      const name = names(table, [table.visible[i]]);
      return name + ' ' + word(v);
    });
    list.append(el('dt', '', join(labels) || t('不看任何信号', 'No input')), el('dd', '', '→ ' + word(entry.answer)));
  }
  const details = el('details', 'rule', el('summary', '', t('查看这套读法', 'Inspect the lookup table')),
    list, el('small', '', t('未见读数不作答。', 'Unseen readings get no answer.')));
  return details;
}

function explain(table, result) {
  const section = el('section', result.kind);
  const unresolved = result.unresolved.map(id => number(table.rows.findIndex(r => r.id === id)));
  if (result.kind === 'split') {
    const [yes, no] = result.witness.map(id => table.rows.findIndex(r => r.id === id));
    const pair = number(yes) + ' / ' + number(no);
    section.append(el('h2', '', t('同样的读数，两种答案', 'Same readings, different answers')),
      el('p', '', t('第 ' + pair + ' 行在可见列上完全相同。只看这些信号，换任何读法都无法两次答对。',
        'Cases ' + pair + ' agree on every visible signal. No rule using only these can get both right.')));
    const evidence = el('div', 'pair');
    for (const i of [yes, no]) {
      const row = table.rows[i];
      evidence.append(el('div', '', el('span', 'ordinal', number(i)), el('span', '', row.label),
        el('strong', '', word(row.answer))));
    }
    section.append(evidence);
  } else if (result.kind === 'rule') {
    section.append(el('h2', '', t('这张表有读法', 'A rule works on this table')),
      el('p', '', t('在所列情形里，同样的可见读数都给出同一个答案。', 'Each visible reading has one answer in the listed cases.')),
      renderRule(table, result));
  } else {
    section.append(el('h2', '', t('还不能定', 'Still open')));
  }
  if (unresolved.length) {
    section.append(el('p', 'pending', t('第 ' + join(unresolved) + ' 行还缺可见读数或答案。',
      'Missing readings or answers in ' + join(unresolved) + '.')));
  }
  return section;
}

function showOptions(table) {
  const choices = alternatives(table);
  const section = el('section', 'options', el('h3', '', t('换一种看法', 'Try other signals')));
  if (!choices) {
    section.append(el('p', '', t('先填好每行的答案，再找足够的记录。', 'Supply each answer first to search for sufficient signals.')));
  } else if (!choices.length) {
    section.append(el('p', '', t('把填全的列都接上也不够。还有什么情况没记下来？', 'Even all complete signals together fall short. What else could you record?')));
  } else {
    section.append(el('p', '', t('只看已填全的列，下面每一组都足够。再去掉组内任一项就不够了。',
      'Each set below suffices among fully recorded columns. No signal can be removed from a set.')));
    const list = el('div', 'choices');
    for (const ids of choices) {
      const same = ids.length === table.visible.length && ids.every(id => table.visible.includes(id));
      const use = button((same ? '✓ ' : '↳ ') + names(table, ids), () => update(next => { next.visible = ids; }));
      use.disabled = same;
      list.append(use);
    }
    section.append(list);
  }
  section.append(el('small', '', t('谁能及时取得这些消息？谁有权把它们交给观察者？',
    'Who can get the signals in time, and who may share them with the observer?')));
  return section;
}

function explainChoice(table, result) {
  const row = id => caseName(table, id);
  const action = id => actionName(table, id);
  const section = el('section', result.kind);
  const fallback = knownPolicy(table, result);
  const heading = fallback ? t('略去缺读数的列也有办法', 'A rule works without incomplete signals')
    : result.noAction.length ? t('有的处境没有可行选项', 'Some cases rule out every option')
    : result.kind === 'blocked' ? t('无法提前选定', 'No common choice')
    : result.kind === 'pending' ? t('还要问清楚', 'More information needed')
    : t('可以按读数来选', 'A choice for each reading');
  section.append(el('h2', '', heading));
  if (result.noAction.length) {
    section.append(el('p', '', join(result.noAction.map(row))
      + t(' 排除了全部选项。即使认出是哪一行，也要另找办法。', ' rules out every option. Identifying the case alone cannot help.')));
  }
  if (result.unresolved.length) {
    section.append(el('p', 'pending', join(result.unresolved.map(row))
      + t(' 的可见读数待补。下方只列读数完整的情形。', ' needs more readings. Only complete observations are grouped below.')));
  }
  for (const cell of result.cells) {
    const item = el('div', 'cell');
    const seen = cell.seen.map((v, i) => names(table, [table.visible[i]]) + ' · ' + word(v));
    item.append(el('h3', '', join(seen) || t('不问任何消息', 'With no signals')),
      el('small', '', join(cell.rows.map(row))));
    if (!cell.upper.length) {
      const list = el('ul', 'rejections');
      for (const x of cell.rejects) {
        list.append(el('li', '', action(x.action) + t('在这行不可行 · ', ' ruled out by ') + row(x.row)));
      }
      item.append(list);
    } else if (!cell.lower.length) {
      item.append(el('p', '', t('还没被排除的选项有 ', 'Still open — ') + join(cell.upper.map(action))));
      for (const {row: id, action: a} of cell.missing) {
        const label = t('核对 ', 'Check ') + row(id) + t('，', ' · ') + action(a) + t('可行吗？', ' possible?');
        if (table === bundle.current) {
          item.append(button(label, () => $('ok-' + id + '-' + a).focus(), 'link pending'));
        } else item.append(el('p', 'pending', label));
      }
    } else {
      item.append(el('p', 'correct', t('这些行都可选 ', 'Works for these cases — ') + join(cell.lower.map(action))));
    }
    section.append(item);
  }
  if (result.kind === 'rule') {
    section.append(el('small', '', t('重放时按列顺序选第一个可行项。没见过的读数不作选择。', 'Replay picks the first common option in menu order and abstains on unseen signals.')));
  }
  return section;
}

function nextChoice(result) {
  const block = el('section', 'options', el('h3', '', t('还能改变什么？', 'What can change?')));
  if (result.noAction.length) {
    block.append(el('p', '', t('能否增加选项，或改变让它们都不可行的条件？', 'Can you add an option or change a condition blocking them all?')));
  } else if (result.kind === 'blocked') {
    const options = workingSignals(bundle);
    block.append(el('p', '', options.length
      ? t('保留原来的消息，再加下面任意一项，表内就有办法。', 'Keeping the old signals, any one addition below suffices on this table.')
      : t('单加一项已填全的记录，还得不到完整办法。', 'No single additional complete signal settles this table.')));
    const list = el('div', 'choices');
    for (const c of options) list.append(button('+ ' + names(bundle.current, [c.id]), () => update(next => next.visible.push(c.id))));
    block.append(list);
  } else if (result.unresolved.length) {
    const table = bundle.current;
    const fallback = knownPolicy(table, result);
    if (fallback) {
      const advice = fallback.visible.length
        ? t('只保留以下读数也能选对。', 'These readings suffice. ') + names(table, fallback.visible)
        : t('每一行都能选', 'All cases accept ') + actionName(table, fallback.cells[0].lower[0]);
      block.append(el('p', '', advice), button(t('试用这个选法', 'Use this rule'),
        () => update(next => { next.visible = fallback.visible; })));
      return block;
    }
    const id = result.unresolved[0];
    const row = table.rows.find(r => r.id === id);
    const key = table.visible.find(k => row.values[k] === null);
    block.append(el('p', '', t('有的行还没分组。即使每组暂时都有办法，补完也可能无解。可以先试填「是」，撤销后再试「否」。',
      'Some cases are still ungrouped. Even if each group has a choice now, completing the readings could rule out every policy. Try Yes, undo, then try No.')),
    button(t('先看 ', 'Check ') + caseName(table, id) + ' · ' + names(table, [key]),
      () => $('signal-' + id + '-' + key).focus(), 'link pending'));
  } else if (result.kind === 'pending') {
    block.append(el('p', '', t('先核对还没填的选项。未知的格子不能当作否。', 'Check the missing options. Unknown is not a refusal.')));
  } else {
    block.append(el('p', '', t('把这次选择留作对照。再补一种可能的情形，看看旧办法还行不行。', 'Save this rule as a baseline, then try another case.')));
  }
  block.append(el('small', '', t('决定之前，谁能及时、可靠地取得这些消息？', 'Who can get this information reliably before the decision?')));
  return block;
}

function renderDelta({replay}) {
  const {before, current} = bundle;
  const old = new Map(before.rows.map(r => [r.id, r]));
  const gone = before.rows.filter(r => !current.rows.some(x => x.id === r.id));
  const added = current.rows.filter(r => !old.has(r.id));
  const changed = current.rows.filter(row => {
    const prior = old.get(row.id);
    return prior && (row.label !== prior.label || row.answer !== prior.answer || current.actions?.some(a => row.ok[a.id] !== prior.ok[a.id])
      || current.columns.some(c => Object.hasOwn(prior.values, c.id) && row.values[c.id] !== prior.values[c.id]));
  });
  const box = $('delta');
  box.replaceChildren(el('h3', '', before.actions
    ? t('旧选择在新情形下还可行吗？', 'Does the old choice still work?')
    : t('把旧读法用在这里', 'Replay the old rule here')));
  const notes = [];
  if (before.question !== current.question) {
    box.append(el('p', '', t('原先问的是「', 'Previously asked “') + before.question + t('」', '”')));
    const contrast = differentAnswers(bundle);
    for (const x of contrast) {
      const target = caseName(current, x.id) + (x.action ? ' · ' + actionName(current, x.action) : '');
      box.append(el('p', 'contrast', target + t(' · 记录相同，所填答案从「', ' · same recorded values, answers changed from “')
        + word(x.old) + t('」变成「', '” to “') + word(x.now) + t('」。', '”.')));
    }
    if (!contrast.length) {
      box.append(el('p', '', t('找一行记录不变的情形，试试两问的答案会不会不同。', 'Try both questions on the same recorded case. Do your answers differ?')));
    }
  }
  if (removedOrAdded()) notes.push(t('可见记录已变。', 'The visible signals changed. '));
  if (before.visible.some(key => !current.visible.includes(key))) {
    notes.push(t('重放假定还能取得原来的读数。', 'Replay assumes the old readings are still obtainable. '));
  }
  if (before.actions && before.actions.some(a => !current.actions.some(b => a.id === b.id && a.label === b.label))) {
    notes.push(t('原选项已改名或移除。', 'An original option was renamed or removed. '));
  }
  if (before.scope !== current.scope) notes.push(t('前提或范围已变。', 'The scope or assumptions changed. '));
  if (added.length) notes.push(t('新增 ' + added.length + ' 行。', added.length + ' added. '));
  if (changed.length) notes.push(t('改动 ' + changed.length + ' 行。', changed.length + ' edited. '));
  if (gone.length) {
    notes.push(t('删去了 ', 'Removed ') + join(gone.map(r => caseName(before, r.id))) + t('。这些情形还会发生吗？', '. Could these cases still occur?'));
  }
  if (!replay.length) {
    box.append(el('p', '', t('原表没有完整办法可供重放。', 'No complete rule in the previous table to replay.')));
  } else if (replay[0].status === 'changed') {
    box.append(el('p', '', t('两版所问或条件已变。旧输出只供对照，不判断正误。', 'The question or its interpretation changed. Old outputs are shown without scoring.')));
  } else {
    const groups = ['wrong', 'unseen', 'unknown'].map(status => {
      const cases = replay.flatMap((item, i) => item.status === status ? [number(i)] : []);
      return cases.length ? el('span', status, statuses()[status] + ' · ' + join(cases)) : null;
    }).filter(Boolean);
    box.append(el('p', 'replay', (before.visible.length ? t('只读 ', 'Using ') : '') + names(before, before.visible),
      ...groups.length ? groups : [el('span', 'correct', t('符合每行所填', 'Matches every supplied row'))]));
  }
  if (notes.length) box.append(el('small', '', notes.join('')));

  function removedOrAdded() {
    return before.visible.length !== current.visible.length || before.visible.some(key => !current.visible.includes(key));
  }
}

function render() {
  const result = engine(bundle).evaluate(bundle);
  const {before, current} = bundle;
  const choosing = !!current.actions;
  const context = table => table.observer + ' · ' + table.scope;
  document.documentElement.lang = t('zh-Hans', 'en');
  document.title = t('见道 · 换一处，再看', 'Reconsider · Seeing the Way');
  $('home').href = './?lang=' + t('zh', 'en');
  const labels = {
    back: t('活文工作台', 'Living Wen'), lang: t('EN', '中文'), open: t('打开文件', 'Open file'),
    save: t('导出两版', 'Export both'), undo: t('撤销', 'Undo'),
    question: current.question, context: context(current), edit: t('改问题和条件', 'Edit question & scope'),
    compare: t('换个问法', 'Ask differently'), 'new-action': t('＋ 加选项', '+ Option'),
    cases: t('哪些情形可能发生？', 'Which cases are possible?'), 'new-column': t('＋ 加一列', '+ Signal'),
    add: t('＋ 补一行', '+ Case'), help: choosing
      ? t('灰列在决定时不可见。读数和可行性分开填写，同名也不会自动同步。', 'Dimmed signals are hidden at decision time. Enter readings and options separately, even when labels match.')
      : t('逐格编辑。灰列暂不可见，答案由人填写。', 'Edit any cell. Dimmed signals are hidden. You supply the answers.'),
    previous: choosing ? t('查看原表和旧选择', 'Inspect the original table and choices')
      : t('查看原表和旧读法', 'Inspect the original table and rule'),
    pin: t('把当前表留作下次对照', 'Use current table as baseline'),
    'handoff-title': t('怎样让另一个人复查？', 'How can another reader check this?'),
    cancel: t('取消', 'Cancel'), apply: t('保存', 'Save'),
    limits: t('仅就所列处境作判断。文字由人解释，页面只算真假值。数据留在本页，离开前请按需导出。',
      'Limited to listed cases. You interpret the words. This page computes from the values. Export to keep your work.'),
  };
  for (const [id, label] of Object.entries(labels)) $(id).textContent = label;
  $('save').disabled = $('lang').disabled = false;
  if (draft) $('save').textContent = t('只导出两版表', 'Tables only');
  $('claims').hidden = lang === 'en' && !draft;
  renderClaim({
    bundle, draft, el, button, download,
    editing: () => { version++; },
    apply: (next, claim) => commit(next, null, claim),
  });
  renderOrder({
    bundle, enabled: lang !== 'en', el, button, download,
    useVisible: visible => update(table => { table.visible = visible; }),
  });
  $('undo').disabled = !history.length;
  $('new-column').disabled = current.columns.length === maxColumns;
  $('new-action').hidden = !choosing;
  $('new-action').disabled = current.actions?.length === maxActions;
  $('add').disabled = current.rows.length === maxRows;
  $('samples').replaceChildren(el('span', '', t('从这里开始', 'Start with')));
  for (const [id, label] of [
    ['access', t('推车进店', 'Stroller')], ['open', t('至少一门开', 'Open door')],
    ['joke', t('老板的要求', 'The joke')], ['pickup', t('自助取件', 'Parcel pickup')],
    ['rehearsal', t('订排练时间', 'Rehearsal')], ['adapter', t('带哪根线', 'Cable')], ['own', t('自己提问', 'Ask your own')], ['choice', t('自己选行动', 'Your decision')],
  ]) {
    if (!['own', 'choice'].includes(id) && !examples.has(['open', 'joke'].includes(id) ? 'access' : id)) continue;
    const sample = button(label, () => {
      if (['own', 'choice'].includes(id)) startQuestion(id);
      else {
        commit(loadExample(id), id, lang === 'en' ? null : sampleClaim(id));
        if (id === 'adapter') $('order').open = true;
      }
    });
    sample.setAttribute('aria-pressed', String(id === example));
    $('samples').append(sample);
  }
  renderSignals(current);
  const scroll = $('rows').scrollLeft;
  $('rows').replaceChildren(renderTable(current, result.current, result.replay));
  $('rows').scrollLeft = scroll;
  const report = choosing ? explainChoice : explain;
  $('answer').replaceChildren(report(current, result.current), choosing ? nextChoice(result.current) : showOptions(current));
  renderDelta(result);
  $('original').replaceChildren(el('h3', '', before.question), el('p', '', context(before)),
    el('p', '', t('可见 · ', 'Visible · ') + names(before, before.visible)),
    el('div', 'scroll', renderTable(before, result.before)), report(before, result.before));
  $('instructions').replaceChildren(
    el('p', '', t('导出两版，将文件交给下一位读者。对方可在这里打开文件，或在仓库根目录用下列命令分别复算。请把文件名换成实际路径。',
      'Export both tables. The next reader can reopen the file here or use these commands from the repository root with the actual file path.')),
    el('pre', '', choosing
      ? 'python3 -B -m mirror response --input-json response.json\npython3 -B wen/bridges/replay_response.py --build --input-json response.json'
      : 'python3 -B -m mirror reading --input-json reading.json\npython3 -B wen/bridges/replay_reading.py --build --input-json reading.json'),
    el('p', '', choosing
      ? t('文件只保存输入。Lean 只核对两版表内的共同选择，要求可见记录和行动格填全。消息能否取得、旧法比较和原话含义另核。',
        'Inputs only. Lean checks common choices for tables with complete visible signals and action entries. Signal availability, replay and interpretation are separate.')
      : t('文件仅含输入。页面不签发回执。Lean 只核对读数和答案都已知的投影，发现冲突时借《文》的读出判排除读法。',
      'Files carry inputs only. This page issues no receipt. Lean checks the known projection and uses the exported Wen law to rule out a reader when cases conflict.')));
  document.querySelector('main').hidden = false;
}

$('lang').onclick = () => {
  lang = t('en', 'zh');
  try { localStorage.setItem(storageKey, lang); } catch { /* session only */ }
  if (example) {
    bundle = loadExample(example);
    draft = lang === 'en' ? null : sampleClaim(example);
  }
  version++;
  render();
};
$('undo').onclick = () => {
  const prior = history.pop();
  if (!prior) return;
  resetOrder();
  ({bundle, example, draft} = prior);
  version++;
  $('message').textContent = '';
  render();
};
$('edit').onclick = editQuestion;
$('compare').onclick = compareQuestion;
$('new-action').onclick = () => editAction();
$('cancel').onclick = () => $('editor').close();
$('new-column').onclick = () => editSignal();
$('add').onclick = () => editRow();
$('pin').onclick = () => {
  try {
    commit({...bundle, before: structuredClone(bundle.current)}, null, draft);
  } catch (error) {
    $('message').textContent = t('原表未变。', 'Baseline unchanged. ') + error.message;
  }
};
$('save').onclick = () => download(engine(bundle).serializeBundle(bundle),
  bundle.current.actions ? 'response.json' : 'reading.json');

function download(text, name, type = 'application/json') {
  const blob = new Blob([text], {type});
  const link = el('a');
  link.href = URL.createObjectURL(blob);
  link.download = name;
  link.click();
  setTimeout(() => URL.revokeObjectURL(link.href), 1000);
}
$('open').onclick = () => $('file').click();
$('file').onchange = async event => {
  const file = event.target.files[0];
  event.target.value = '';
  if (!file) return;
  const request = ++version;
  try {
    if (file.size > maxBytes) throw new Error(t('文件超过 1 MiB。', 'File exceeds 1 MiB.'));
    const bytes = await file.arrayBuffer();
    if (request !== version) return;
    const text = new TextDecoder('utf-8', {fatal: true, ignoreBOM: true}).decode(bytes);
    const input = parseJson(text);
    let caution = '';
    if (input?.schema === 'wen-claim-v1') {
      const {bundle: tables, sentence, meaning} = parseClaimRecord(text);
      caution = draft ? meaningWarning({bundle, meaning: draft.meaning}, {bundle: tables, meaning})
        : '没有可对照的单句，未比较释义和答案的变化。';
      commit(tables, null, {sentence, meaning}, true);
      $('claims').open = true;
    } else {
      commit(input, null, null, true);
      if (input.current.actions && input.current.visible.length === input.before.visible.length + 1
          && input.before.visible.every((id, i) => id === input.current.visible[i])) $('order').open = true;
    }
    $('message').textContent = t('已打开并重算 · ', 'Recomputed · ') + file.name + (caution ? ' · ' + caution : '');
  } catch (error) {
    if (request === version) $('message').textContent = t('文件未载入，原表未动。', 'File not loaded. No changes. ') + error.message;
  }
};

const sources = [['access', 'reading-doors', schema], ['pickup', 'reading-pickup', schema],
  ['rehearsal', 'response-rehearsal', responseSchema], ['adapter', 'response-adapter', responseSchema]];
await Promise.all(sources.map(async ([id, file, kind]) => {
  try {
    const response = await fetch('./' + file + '.json');
    if (response.ok) examples.set(id, engine({schema: kind}).parseBundle(await response.text()));
  } catch { /* The editor and local files are usable without examples. */ }
}));
if (!bundle) {
  const requested = new URLSearchParams(location.search).get('example');
  const id = examples.has(requested) ? requested : examples.has('access') ? 'access' : 'own';
  commit(loadExample(id), id, lang === 'en' ? null : sampleClaim(id));
  if (new URLSearchParams(location.search).get('claim') === '1') $('claims').open = true;
  if (new URLSearchParams(location.search).get('order') === '1' || id === 'adapter') $('order').open = true;
  if (examples.size !== sources.length) $('message').textContent = t('部分样例未载入。', 'Some examples are unavailable.');
} else render();
