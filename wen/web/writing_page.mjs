import {assessClaim} from './claim_logic.mjs';
import {mountOrigin} from './writing_origin.mjs';
import {editRecord} from './writing_changes.mjs';
import {makeMethod, serializeMethod} from './method_record.mjs';
import {libraryClaim} from './inquiry_plan.mjs';
import {inquiryPanel} from './inquiry_panel.mjs';
import {story} from './writing_story.mjs';
import {firstCounterexample, showFocus} from './writing_focus.mjs';
import {comparisonPanel} from './claim_compare.mjs';
import {recordOf, sampleClaim} from './claim_draft.mjs';
import {parseClaimRecord, resolveClaim, serializeClaim} from './claim_record.mjs';
import {itemLabel} from './reading_edits.mjs';
import {maxBytes, maxColumns, maxRows, parseBundle, schema} from './reading.mjs';

const $ = id => document.getElementById(id);
const modes = {if: '只要…就…', onlyIf: '只有…才…', iff: '当且仅当'};
const stack = [];
const excluded = new Set();
let methodName = '';
let current, selected, dirty = false, generation = 0;
const notify = text => { $('notice').textContent = text; };
function el(tag, cls, ...content) {
  const node = document.createElement(tag);
  if (cls) node.className = cls;
  node.append(...content);
  return node;
}
function button(text, onclick, cls) {
  const node = el('button', cls, text);
  node.type = 'button';
  node.onclick = onclick;
  return node;
}
function touched() {
  generation++;
  dirty = true;
  notify('');
}
function mayReplace() {
  return !dirty || window.confirm('离开将清空本页的修改。若要保留，请先确认单句文件已经存好。继续吗？');
}
window.addEventListener('beforeunload', event => {
  if (dirty) { event.preventDefault(); event.returnValue = true; }
});

function start(record = null, source = '') {
  if (record) {
    if (record.bundle.schema !== schema) throw new Error('这是行动表。请在「对照两版表」页面打开，原文件没有改变。');
    resolveClaim(record);
  }
  generation++;
  stack.length = 0;
  excluded.clear();
  methodName = '';
  $('ask').open = false;
  $('ask-body').replaceChildren();
  current = record;
  dirty = false;
  notify('');
  $('begin').hidden = !!record;
  $('work').hidden = !record;
  for (const key of ['new', 'undo', 'save']) $(key).hidden = !record;
  if (record) {
    $('origin').replaceChildren();
    const table = record.bundle.current;
    const rule = resolveClaim(record);
    const report = assessClaim(table, rule);
    selected = firstCounterexample(report, rule) ?? report.unresolved[0] ?? table.rows[0].id;
    $('mark').textContent = source;
    render();
  } else {
    mountOrigin($('origin'), {onEdit: touched, onConfirm: claim => {
      start(claim, '我的原话');
      touched();
    }});
  }
  window.scrollTo(0, 0);
}

function commit(change) {
  const next = editRecord(current, change);
  if (stack.length === 16) stack.shift();
  stack.push({record: current, selected});
  current = next;
  if (change.type === 'case' && !change.id) selected = current.bundle.current.rows.at(-1).id;
  touched();
  render();
}

function changeOrExplain(change) {
  try { commit(change); return true; }
  catch (err) {
    render();
    notify(err.message);
    $('notice').scrollIntoView({block: 'nearest'});
  }
}

$('undo').onclick = () => {
  if (!stack.length) return;
  ({record: current, selected} = stack.pop());
  touched();
  render();
};
$('new').onclick = () => { if (mayReplace()) start(); };
$('pin').onclick = () => {
  if (window.confirm('用眼前的材料替换原表吗？要留下更早的原表，请先导出单句。')) {
    if (changeOrExplain({type: 'pin'})) notify('已把此刻的材料留作原表。以后修改只动现表。');
  }
};

function askName(type) {
  const t = current.bundle.current;
  const row = t.rows.find(r => r.id === selected);
  const column = type === 'column', rename = type === 'rename';
  const box = $('name'), input = $('entry');
  $('title').textContent = column ? '补一个条件' : rename ? '给这件事改名' : '再记一件事';
  $('prompt').textContent = column ? '这是一项能答“是”或“否”的条件。先逐件核实，再决定是否写进判断。'
    : rename ? '只修改名称。已经填过的答案会保留。' : '这一件怎么称呼？条件和答案会留空。';
  input.value = rename ? row.label : '';
  $('error').textContent = '';
  box.querySelector('form').onsubmit = event => {
    event.preventDefault();
    const label = input.value;
    const blank = {values: Object.fromEntries(t.columns.map(c => [c.id, null])), answer: null};
    try {
      commit(column ? {type: 'column', label} : {type: 'case', ...(rename ? row : blank), label});
      box.close();
    } catch (err) { $('error').textContent = err.message; }
  };
  box.showModal();
  input.select();
}
$('cancel').onclick = () => $('name').close();
$('term').onclick = () => askName('column');
$('add').onclick = () => askName('new');
$('rename').onclick = () => askName('rename');

function focus(id, key) {
  selected = id;
  drawCase();
  const field = key === undefined ? $('cases')
    : $(key === null ? 'answer' : 'fact-' + key).querySelector('input:checked');
  field.focus();
  field.scrollIntoView({block: 'nearest'});
}

function drawCase() {
  const t = current.bundle.current, row = t.rows.find(r => r.id === selected);
  $('cases').value = selected;
  function field(key, title, value) {
    const id = key === null ? 'answer' : 'fact-' + key;
    const line = el('div', 'fact', el('span', '', title));
    line.id = id;
    line.setAttribute('role', 'radiogroup');
    line.setAttribute('aria-label', title);
    const picks = el('div', 'picks');
    for (const [v, name] of [[true, '是'], [false, '否'], [null, '未知']]) {
      const control = el('input');
      control.type = 'radio';
      control.name = id;
      control.value = String(v);
      control.checked = value === v;
      control.onchange = () => {
        const changed = key === null ? {...row, answer: v} : {...row, values: {...row.values, [key]: v}};
        changeOrExplain({type: 'case', ...changed});
        $(id).querySelector('input:checked').focus({preventScroll: true});
      };
      picks.append(el('label', '', control, el('span', '', name)));
    }
    line.append(picks);
    return line;
  }
  $('facts').replaceChildren(...t.columns.map(c => field(c.id, itemLabel(t.columns, c.id), row.values[c.id])),
    field(null, '结果 · ' + current.meaning, row.answer));
}

$('cases').onchange = () => { selected = $('cases').value; drawCase(); };
function render() {
  const {bundle} = current, t = bundle.current;
  const rule = resolveClaim(current);
  $('undo').disabled = !stack.length;
  $('sentence').textContent = current.sentence;
  $('source').textContent = '原话　' + t.question;
  $('add').disabled = t.rows.length >= maxRows;
  $('term').disabled = t.columns.length >= maxColumns;
  $('cases').replaceChildren(...t.rows.map(({id}, i) => new Option((i + 1) + ' · ' + itemLabel(t.rows, id), id)));
  drawCase();
  $('observer').textContent = t.observer + ' · ' + t.scope;
  $('signals').replaceChildren(...t.columns.map(c => {
    const check = el('input');
    check.type = 'checkbox';
    check.checked = t.visible.includes(c.id);
    check.value = c.id;
    check.onchange = () => {
      const ids = check.checked ? [...t.visible, c.id] : t.visible.filter(x => x !== c.id);
      changeOrExplain({type: 'visible', ids});
      $('signals').querySelector('input[value="' + c.id + '"]').focus({preventScroll: true});
    };
    return el('label', 'builder-pick', check, itemLabel(t.columns, c.id));
  }));
  function replace({sentence}) {
    if (!changeOrExplain({type: 'sentence', sentence})) return;
    $('sentence').scrollIntoView({block: 'nearest'});
  }
  showFocus($('inspect'), current, rule, {el, button, focus, replace});
  $('compare').replaceChildren(comparisonPanel({bundle, draft: current, apply: (_, other) => replace(other),
    el, button, focusRow: focus}, rule, modes));
  $('story').textContent = story(current);
  updateInquiry();
}

function nameMethod(host, permitted) {
  const name = el('input'), message = el('p');
  name.id = 'method-name';
  name.type = 'text';
  name.placeholder = '给问法取个名字';
  name.value = methodName;
  name.setAttribute('aria-label', '问法的名字');
  name.oninput = () => { touched(); methodName = name.value; message.textContent = ''; };
  message.setAttribute('role', 'status');
  const link = el('a', '', '打开问法，换一件事再用 ↗');
  link.href = './method.html';
  link.target = '_blank';
  link.rel = 'noopener';
  const save = button('下载问法文件', () => {
    try {
      const method = makeMethod(name.value, current, permitted);
      download(serializeMethod(method), 'application/json', 'method.json');
      message.textContent = '请确认问法文件已存好。换一件事时，用「打开问法」选这个文件。';
    } catch (err) { message.textContent = err.message; }
  }, 'primary');
  host.append(el('details', 'name-method', el('summary', '', '把这套问法取名留给下一人'),
    el('p', '', '保存推荐的问法和每一处分支，包括原话、两版材料和这里勾选的可问范围。试改的顺序和试答不写入。'),
    el('div', 'tools', name, save), message, link));
}

function updateInquiry() {
  if (current && $('ask').open) {
    inquiryPanel($('ask-body'), current, excluded, {el, button, focus, download, nameMethod});
  } else {
    $('ask-body').replaceChildren();
  }
}
$('ask').ontoggle = updateInquiry;

function download(value, type, filename) {
  const a = el('a');
  a.href = URL.createObjectURL(new Blob([value], {type}));
  a.download = filename;
  a.click();
  setTimeout(() => URL.revokeObjectURL(a.href), 30000);
}
$('save').onclick = () => {
  download(serializeClaim(current), 'application/json', 'claim.json');
  // The browser can still cancel a download. Only loading a saved file
  // gives us a copy we know the reader can open again.
  notify('已请求下载单句文件。离开前请确认文件已存好。');
};
$('text').onclick = () => download(story(current) + '\n', 'text/plain;charset=utf-8', '文.txt');

// An earlier file read may not replace the writer's work, even while naming
// a case. No record is sent to another page or saved in browser storage.
async function openRecord(read, name) {
  const job = ++generation;
  try {
    const record = await read();
    if (job === generation && !$('name').open && mayReplace()) start(record, name);
  } catch (err) {
    if (job === generation) notify('没有打开。' + err.message);
  }
}
$('open').onclick = () => $('file').click();
$('file').onchange = () => {
  const file = $('file').files[0];
  $('file').value = '';
  if (file) openRecord(async () => {
    if (file.size > maxBytes) throw new Error('文件上限是 1 MiB。');
    const data = new TextDecoder('utf-8', {fatal: true}).decode(await file.arrayBuffer());
    return parseClaimRecord(data);
  }, '接手的原话');
};

async function example(id) {
  if (id === 'pickup') {
    const response = await fetch('./reading-pickup.json');
    if (!response.ok) throw new Error('未能载入取件例子。');
    const bundle = parseBundle(await response.text());
    for (const t of [bundle.before, bundle.current]) {
      t.scope = '试例只问此刻能否自助取件。先试一个猜想，码有效就够了。';
    }
    return recordOf(bundle, sampleClaim('pickup'));
  }
  const table = {
    question: '只要录音灯亮着，就能录下演出。', observer: '台下的场务',
    scope: '两场试演的假设例子，只问录音机有没有留下完整录音。',
    columns: [{id: 'lamp', label: '录音灯亮着'}, {id: 'card', label: '存储卡已插入'}],
    visible: ['lamp'], rows: [
      {id: 'a', label: '上午试演', values: {lamp: true, card: true}, answer: true},
      {id: 'b', label: '下午试演', values: {lamp: true, card: false}, answer: null},
    ],
  };
  const before = structuredClone(table);
  before.rows.pop();
  return recordOf({schema, current: table, before},
    {sentence: '只要「录音灯亮着」，就「能录下演出」。', meaning: '能录下演出'});
}
function openExample(id) {
  if (id === 'library') {
    if (!mayReplace()) return;
    start(libraryClaim(), '试例 · 取书');
    $('ask').open = true;
    if (location.hash === '#ask') $('ask').scrollIntoView({block: 'start'});
    return;
  }
  openRecord(() => example(id), id === 'studio' ? '试例 · 录音' : '试例 · 取件');
}
start();
for (const button of document.querySelectorAll('[data-example]')) button.onclick = () => openExample(button.dataset.example);
const id = new URLSearchParams(location.search).get('example');
if (['studio', 'pickup', 'library'].includes(id)) openExample(id);
