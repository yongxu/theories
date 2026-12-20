import {
  alternatives, changeContext, evaluate, maxBytes, maxColumns, maxRows, newCase, parseBundle, schema, serializeBundle,
} from './reading.mjs';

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
const names = (table, ids) => join(ids.map(id => table.columns.find(c => c.id === id).label))
  || t('无需读数', 'No signals');
const statuses = () => ({
  correct: t('答对', 'Correct'), wrong: t('答错', 'Wrong'), unseen: t('未见', 'Unseen'),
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

let bundle;
let doors;
let version = 0;
let example = null;
const history = [];

// Only the examples supply answers. The editor never infers them from a label.
function loadExample(which) {
  if (which === 'own') {
    const table = {
      question: t('你想问什么？', 'What do you want to ask?'),
      observer: t('观察者', 'Observer'), scope: t('请说明时刻和前提', 'Describe the time and assumptions'),
      columns: [{id: 'c1', label: t('信号一', 'Signal 1')}], visible: ['c1'],
      rows: [{id: 'r1', label: t('第一种情形', 'First case'), values: {c1: null}, answer: null}],
    };
    return {schema, before: structuredClone(table), current: table};
  }
  const next = structuredClone(doors);
  for (const side of ['before', 'current']) {
    const table = next[side];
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

function commit(next, selected = null) {
  serializeBundle(next); // Refuse a draft that the next reader could not open.
  if (bundle) {
    if (history.length === 24) history.shift();
    history.push({bundle, example});
  }
  version++;
  bundle = next;
  example = selected;
  $('message').textContent = '';
  render();
}

function update(edit, focusId) {
  const next = structuredClone(bundle);
  edit(next.current);
  try {
    commit(next);
    if (focusId) $(focusId)?.focus({preventScroll: true});
  } catch (error) {
    render();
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

function editor(title, fields, hint, save, remove, confirmAnswers) {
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
    $('remove').textContent = t('删除此列', 'Delete signal');
    $('remove').onclick = () => { remove(); box.close(); };
  }
  box.querySelector('form').onsubmit = event => {
    event.preventDefault();
    const values = controls.map(field => field.value);
    if (values.some(v => !/\P{White_Space}/u.test(v) || [...v].length > 500)) {
      $('invalid').textContent = t('请填写每一项，每项最多 500 字。', 'Fill each field with 1–500 characters.');
      return;
    }
    save(...values);
    box.close();
  };
  box.showModal();
  controls[0].select();
}

function editQuestion() {
  const {question, observer, scope} = bundle.current;
  const keep = el('input');
  keep.type = 'checkbox';
  editor(t('问题和条件', 'Question and assumptions'), [
    [t('要回答的真假问题', 'Yes or no question'), question],
    [t('谁要知道', 'Who needs to know?'), observer],
    [t('在何时、凭哪些前提、谁还能改变什么', 'When, under what conditions, and who can still act?'), scope],
  ], t('更改问句会清空现表答案。只改观察者或条件时，核对过的答案可以保留。原表不变。',
    'A new question clears the answers. When only the observer or scope changes you can keep answers you checked. The previous table stays available.'),
  (q, o, s) => update(table => changeContext(table, {question: q, observer: o, scope: s}, keep.checked)),
  null, el('label', '', keep, t(' 我已逐行核对新条件下的答案，保留它们。', ' I have checked each answer under the new conditions. Keep them.')));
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
      else table.rows.push(newCase(table, id, label, row));
    }, 'row-' + id));
}

function picker(row, column) {
  const id = column ? 'signal-' + row.id + '-' + column.id : 'answer-' + row.id;
  const value = column ? row.values[column.id] : row.answer;
  const choices = [true, false, null];
  const select = el('select', 'value v' + value);
  select.id = id;
  select.setAttribute('aria-label', row.label + ' · ' + (column?.label ?? bundle.current.question));
  for (const option of choices) select.add(new Option(word(option), String(option), false, option === value));
  select.onchange = () => update(table => {
    const r = table.rows.find(item => item.id === row.id);
    const next = choices[select.selectedIndex];
    if (column) r.values[column.id] = next;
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
    group.append(el('label', '', input, column.label));
  }
}

function renderTable(table, result, replay) {
  const editable = !!replay;
  const header = el('tr', '', el('th', '', t('处境', 'Case')));
  for (const c of table.columns) {
    const name = editable ? button(c.label, () => editSignal(c), 'link', t('改列名或删除 · ', 'Edit or delete · ') + c.label) : c.label;
    header.append(el('th', table.visible.includes(c.id) ? '' : 'hidden-signal', name));
  }
  header.append(el('th', 'actual', t('答案', 'Answer')));
  if (editable) header.append(el('th', '', t('旧读法', 'Old rule')), el('th', 'actions', t('操作', 'Edit')));
  const body = el('tbody');
  table.rows.forEach((row, i) => {
    const name = editable ? button(row.label, () => editRow(row), 'link', t('改行名 · ', 'Rename · ') + row.label) : row.label;
    const title = el('th', 'case', el('span', 'ordinal', number(i)), name);
    title.scope = 'row';
    title.title = row.id;
    const witness = result.witness?.includes(row.id);
    const tr = el('tr', witness ? 'witness' : '', title);
    if (editable) {
      tr.id = 'row-' + row.id;
      tr.tabIndex = -1;
    }
    for (const c of table.columns) {
      tr.append(el('td', table.visible.includes(c.id) ? '' : 'hidden-signal',
        editable ? picker(row, c) : word(row.values[c.id])));
    }
    tr.append(el('td', 'actual', editable ? picker(row) : word(row.answer)));
    if (editable) {
      const old = replay[i];
      const cell = el('td', 'old');
      if (old) {
        if (old.output !== null) cell.append(word(old.output));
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
      const name = table.columns.find(c => c.id === table.visible[i]).label;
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

function renderDelta({replay}) {
  const {before, current} = bundle;
  const old = new Map(before.rows.map(r => [r.id, r]));
  const gone = before.rows.filter(r => !current.rows.some(x => x.id === r.id));
  const added = current.rows.filter(r => !old.has(r.id));
  const changed = current.rows.filter(row => {
    const prior = old.get(row.id);
    return prior && (row.label !== prior.label || row.answer !== prior.answer
      || current.columns.some(c => Object.hasOwn(prior.values, c.id) && row.values[c.id] !== prior.values[c.id]));
  });
  const box = $('delta');
  box.replaceChildren(el('h3', '', t('把旧读法用在这里', 'Replay the old rule here')));
  const notes = [];
  if (removedOrAdded()) notes.push(t('可见记录已变。', 'The visible signals changed. '));
  if (before.visible.some(key => !current.visible.includes(key))) {
    notes.push(t('重放假定还能取得原来的读数。', 'Replay assumes the old readings are still obtainable. '));
  }
  if (before.scope !== current.scope) notes.push(t('前提或范围已变。', 'The scope or assumptions changed. '));
  if (added.length) notes.push(t('新增 ' + added.length + ' 行。', added.length + ' added. '));
  if (changed.length) notes.push(t('改动 ' + changed.length + ' 行。', changed.length + ' edited. '));
  if (gone.length) {
    notes.push(t('删去了 ', 'Removed ') + join(gone.map(r => r.label)) + t('。这些情形还会发生吗？', '. Could these cases still occur?'));
  }
  if (!replay.length) {
    box.append(el('p', '', t('原表没有完整读法，无法重放。', 'No complete rule in the previous table to replay.')));
  } else if (replay[0].status === 'changed') {
    box.append(el('p', '', t('问句、观察者或原来的列名变了。旧输出只供对照，不判断正误。',
      'The question, observer or an old signal label changed. Old outputs are shown without scoring.')));
  } else {
    const groups = ['wrong', 'unseen', 'unknown'].map(status => {
      const cases = replay.flatMap((item, i) => item.status === status ? [number(i)] : []);
      return cases.length ? el('span', status, statuses()[status] + ' · ' + join(cases)) : null;
    }).filter(Boolean);
    box.append(el('p', 'replay', (before.visible.length ? t('只读 ', 'Using ') : '') + names(before, before.visible),
      ...groups.length ? groups : [el('span', 'correct', t('每行都答对', 'All rows correct'))]));
  }
  if (notes.length) box.append(el('small', '', notes.join('')));

  function removedOrAdded() {
    return before.visible.length !== current.visible.length || before.visible.some(key => !current.visible.includes(key));
  }
}

function render() {
  const result = evaluate(bundle);
  const {before, current} = bundle;
  const context = table => table.observer + ' · ' + table.scope;
  document.documentElement.lang = t('zh-Hans', 'en');
  document.title = t('见道 · 换一处，再看', 'Reconsider · Seeing the Way');
  $('home').href = './?lang=' + t('zh', 'en');
  const labels = {
    back: t('活文工作台', 'Living Wen'), lang: t('EN', '中文'), open: t('打开文件', 'Open file'),
    save: t('导出两版', 'Export both'), undo: t('撤销', 'Undo'),
    question: current.question, context: context(current), edit: t('改问题和条件', 'Edit question & scope'),
    cases: t('哪些情形可能发生？', 'Which cases are possible?'), 'new-column': t('＋ 加一列', '+ Signal'),
    add: t('＋ 补一行', '+ Case'), help: t('逐格编辑。灰列暂不可见，答案由人填写。', 'Edit any cell. Dimmed signals are hidden. You supply the answers.'),
    previous: t('查看原表和旧读法', 'Inspect the original table and rule'),
    pin: t('把当前表留作下次对照', 'Use current table as baseline'),
    'handoff-title': t('怎样让另一个人复查？', 'How can another reader check this?'),
    cancel: t('取消', 'Cancel'), apply: t('保存', 'Save'),
    limits: t('仅就所列处境作判断。文字由人解释，页面只算真假值。数据留在本页，离开前请按需导出。',
      'Limited to listed cases. You interpret the words. This page computes from the values. Export to keep your work.'),
  };
  for (const [id, label] of Object.entries(labels)) $(id).textContent = label;
  $('save').disabled = $('lang').disabled = false;
  $('undo').disabled = !history.length;
  $('new-column').disabled = current.columns.length === maxColumns;
  $('add').disabled = current.rows.length === maxRows;
  $('samples').replaceChildren(el('span', '', t('从这里开始', 'Start with')));
  for (const [id, label] of [
    ['access', t('推车进店', 'Stroller')], ['open', t('至少一门开', 'Open door')],
    ['joke', t('老板的要求', 'The joke')], ['own', t('自己的问题', 'Your question')],
  ]) {
    if (!doors && id !== 'own') continue;
    const sample = button(label, () => {
      commit(loadExample(id), id);
      if (id === 'own') editQuestion();
    });
    sample.setAttribute('aria-pressed', String(id === example));
    $('samples').append(sample);
  }
  renderSignals(current);
  const scroll = $('rows').scrollLeft;
  $('rows').replaceChildren(renderTable(current, result.current, result.replay));
  $('rows').scrollLeft = scroll;
  $('answer').replaceChildren(explain(current, result.current), showOptions(current));
  renderDelta(result);
  $('original').replaceChildren(el('h3', '', before.question), el('p', '', context(before)),
    el('p', '', t('可见 · ', 'Visible · ') + names(before, before.visible)),
    el('div', 'scroll', renderTable(before, result.before)), explain(before, result.before));
  $('instructions').replaceChildren(
    el('p', '', t('导出两版，将文件交给下一位读者。对方可在这里打开文件，或在仓库根目录用下列命令分别复算。请把文件名换成实际路径。',
      'Export both tables. The next reader can reopen the file here or use these commands from the repository root with the actual file path.')),
    el('pre', '', 'python3 -B -m mirror reading --input-json reading.json\n' +
      'python3 -B wen/bridges/replay_reading.py --build --input-json reading.json'),
    el('p', '', t('文件仅含输入。页面不签发回执。Lean 只核对读数和答案都已知的投影，发现冲突时借《文》的读出判排除读法。',
      'Files carry inputs only. This page issues no receipt. Lean checks the known projection and uses the exported Wen law to rule out a reader when cases conflict.')));
  document.querySelector('main').hidden = false;
}

$('lang').onclick = () => {
  lang = t('en', 'zh');
  try { localStorage.setItem(storageKey, lang); } catch { /* session only */ }
  if (example) bundle = loadExample(example);
  version++;
  render();
};
$('undo').onclick = () => {
  const prior = history.pop();
  if (!prior) return;
  ({bundle, example} = prior);
  version++;
  $('message').textContent = '';
  render();
};
$('edit').onclick = editQuestion;
$('cancel').onclick = () => $('editor').close();
$('new-column').onclick = () => editSignal();
$('add').onclick = () => editRow();
$('pin').onclick = () => commit({...bundle, before: structuredClone(bundle.current)});
$('save').onclick = () => {
  const blob = new Blob([serializeBundle(bundle)], {type: 'application/json'});
  const link = el('a');
  link.href = URL.createObjectURL(blob);
  link.download = 'reading.json';
  link.click();
  setTimeout(() => URL.revokeObjectURL(link.href), 1000);
};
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
    commit(parseBundle(new TextDecoder('utf-8', {fatal: true, ignoreBOM: true}).decode(bytes)));
    $('message').textContent = t('已打开并重算 · ', 'Recomputed · ') + file.name;
  } catch (error) {
    if (request === version) $('message').textContent = t('文件未载入，原表未动。', 'File not loaded. No changes. ') + error.message;
  }
};

try {
  const response = await fetch('./reading-doors.json');
  if (!response.ok) throw new Error('HTTP ' + response.status);
  doors = parseBundle(await response.text());
  if (!bundle) commit(loadExample('access'), 'access');
} catch (error) {
  if (!bundle) commit(loadExample('own'), 'own');
  $('message').textContent = t('门牌样例未载入。', 'Example unavailable. ') + error.message;
}
