import {parseClaimRecord, serializeClaim} from './claim_record.mjs';
import {schema, maxBytes} from './reading.mjs';
import {itemLabel} from './reading_edits.mjs';
import {planInquiry} from './inquiry_plan.mjs';
import {makeMethod, parseMethod, serializeMethod} from './method_record.mjs';
import {applyMethod, methodSlots} from './method_apply.mjs';
import {candidates} from './method_candidates.mjs';
import {unfoldMethod} from './method_words.mjs';
import {audioClaim, bothTracks, libraryMethod} from './method_example.mjs';
import {canRestore, truth, term, caseName, testReadings, trialSummary, traceWords, splitWords, trialNote} from './method_trial.mjs';

const $ = id => document.getElementById(id);
function el(tag, ...contents) {
  const node = document.createElement(tag);
  node.append(...contents);
  return node;
}
function button(label, onclick, cls = 'link') {
  const b = el('button', label);
  b.type = 'button';
  b.className = cls;
  b.onclick = onclick;
  return b;
}
function save(data, filename) {
  const type = filename.endsWith('.json') ? 'application/json' : 'text/plain;charset=utf-8';
  const a = el('a');
  a.href = URL.createObjectURL(new Blob([data], {type}));
  a.download = filename;
  a.click();
  setTimeout(() => URL.revokeObjectURL(a.href), 30000);
}
function grid(headings, rows) {
  const table = el('table', el('thead', el('tr', ...headings.map(h => el('th', h)))));
  const body = el('tbody');
  for (const cells of rows) body.append(el('tr', ...cells.map(c => c instanceof Element ? c : el('td', c))));
  table.append(body);
  return table;
}

let method, target, stage, sampleSource, generation = 0;
let nameDraft = '';
function leaveName() {
  return !nameDraft || window.confirm('这会清空正在填写的新名字。需要保留问法时请先另存。继续吗？');
}
window.addEventListener('beforeunload', event => {
  if (nameDraft) { event.preventDefault(); event.returnValue = true; }
});
const current = () => target.bundle.current;
const old = () => method.source.bundle.current;
const permitted = () => [...$('permitted').querySelectorAll('input:checked')].map(c => c.value);
const proposed = () => ['a','b'].slice(0, $('two').checked ? 2 : 1).map(key =>
  Object.fromEntries(methodSlots(method).map(id => [id, $(key + '-' + id).value])));

function clearTrial() {
  generation++;
  $('out').hidden = $('next').hidden = true;
  $('text').onclick = null;
  $('error').textContent = $('notice').textContent = '';
  for (const id of ['paths', 'substitution', 'tally', 'difference', 'renew']) $(id).replaceChildren();
}
function fields(bindings) {
  clearTrial();
  const table = current();
  const slots = methodSlots(method);
  $('bindings').replaceChildren();
  $('two').checked = bindings.length === 2;
  $('two').disabled = !slots.length;
  $('bindings').className = $('two').checked ? '' : 'single';
  if (!slots.length) {
    $('bindings').append(el('p', '原表里结果恒定，问法直接给出同一个预判。这里没有可换的位置。'));
    return;
  }
  function line(...nodes) {
    const row = el('div', ...nodes);
    row.className = 'bind-row';
    $('bindings').append(row);
  }
  line(el('span', '原问法'), el('span', '接法甲'), el('span', '接法乙'));
  function select(id, key, value) {
    const menu = el('select');
    menu.id = key + '-' + id;
    menu.setAttribute('aria-label', (key === 'a' ? '甲' : '乙') + ' · ' + itemLabel(old().columns, id));
    menu.add(new Option('请选择对应项', ''));
    for (const c of table.columns) menu.add(new Option(itemLabel(table.columns, c.id), c.id));
    menu.value = value ?? '';
    menu.onchange = clearTrial;
    return menu;
  }
  for (const id of slots) {
    const label = el('span', itemLabel(old().columns, id));
    if (method.program.visible.includes(id)) label.append(el('small', ' 须事先可见'));
    line(label, select(id, 'a', bindings[0]?.[id]), select(id, 'b', bindings[1]?.[id]));
  }
}
$('two').onchange = () => {
  clearTrial();
  $('bindings').className = $('two').checked ? '' : 'single';
};
function showCandidates(report, suggest = true) {
  const host = $('matches');
  host.replaceChildren();
  if (report.kind === 'limit') {
    host.textContent = '接法超过 4096 种，没有逐一试算。可以少选几项或直接指定接法。';
    return;
  }
  if (!report.total) {
    host.textContent = '起步所需的已见列或可用的不同列不够，无法把每个位置都接到不同的可用列。已指定的接法仍可逐件试走。';
    return;
  }
  host.textContent = '只看所列读数和结果。' + report.total + ' 种一一对应中，' + report.fit + ' 种逐件判对，' +
    report.wrong + ' 种有错' + (report.pending ? '，' + report.pending + ' 种待核' : '') + '。';
  host.append('只试全部位置都可用的接法，不据此认定两处词义相同。');
  if (suggest && report.examples.length) {
    host.append(button(report.fit === 1 ? '填入这一种' : '填入其中两种', () => {
      fields(report.examples);
      $('bindings').scrollIntoView({block:'nearest'});
    }));
  }
}
$('search').onclick = () => showCandidates(candidates(method, current(), permitted()));
function context(savedPermissions = null) {
  $('restore').hidden = true;
  $('restore').onclick = null;
  const t = current();
  $('notice').textContent = '';
  $('intro').textContent = sampleSource && stage !== null
    ? '原来先看书留在哪个馆，再查那一馆开不开门。把这套问法带到录音室，哪一路有声才算数？'
    : '保留原问法的每一步，只换它所问的事。请核对两边的用词、可见消息和“是”的含义。';
  $('old-label').textContent = sampleSource ? '取书 · 示例问法' : '打开的问法';
  $('title').textContent = method.name;
  $('from').textContent = old().question;
  $('expansion').textContent = unfoldMethod(method);
  $('new-label').textContent = stage === null ? '打开的新单句' : '试播 · 假设例子';
  $('meaning').textContent = '这次要判明「' + target.meaning + '」';
  $('to').textContent = t.scope;
  $('target-summary').textContent = '看这 ' + t.rows.length + ' 件事的记录';
  $('facts').replaceChildren(el('p', t.observer + '的原话　' + t.question),
    grid(['情形', ...t.columns.map(c => itemLabel(t.columns, c.id)), '结果'],
      t.rows.map(r => [itemLabel(t.rows, r.id), ...t.columns.map(c => truth(r.values[c.id])), truth(r.answer)])));
  $('known').textContent = t.visible.length ? '已见且不计问数的消息有' + t.visible.map(id => term(t, id)).join('、') + '。' : '没有事先可见的消息。';
  $('permitted').replaceChildren();
  for (const c of t.columns.filter(c => !t.visible.includes(c.id))) {
    const box = el('input');
    box.type = 'checkbox';
    box.value = c.id;
    box.checked = savedPermissions ? savedPermissions.includes(c.id) : stage !== null;
    box.onchange = () => {
      clearTrial();
      $('matches').replaceChildren();
    };
    const label = el('label', box, itemLabel(t.columns, c.id));
    label.className = 'builder-pick';
    $('permitted').append(label);
  }
  if (t.columns.some(c => c.label === target.meaning)) {
    $('permitted').append(el('strong', '有一项和结果同名。请核实它能独立取得，并非照抄结果。'));
    $('permissions').open = true;
  }
  $('matches').replaceChildren();
  $('advance').hidden = stage === null;
  $('again').hidden = stage === 0;
  $('more').hidden = stage === 3;
  $('more').textContent = ['加入四次两轨不同的试播', '加入第九次试播', '补查九次的总音量，并允许追问这一项'][stage] ?? '';
}
function recordedResult(trials, t) {
  const cell = row => {
    const td = el('td', traceWords(t, row));
    if (row.status === 'wrong') td.className = 'wrong';
    return td;
  };
  const area = el('div', grid(['情形', ...trials.map((_, i) => i ? '接法乙' : '接法甲'), '实际结果'],
    t.rows.map((r,i) => [itemLabel(t.rows, r.id), ...trials.map(trial => cell(trial.rows[i])), truth(r.answer)])));
  area.className = 'scroll';
  area.tabIndex = 0;
  area.setAttribute('aria-label', '问法逐行重放');
  return area;
}
function challenge(source, allowed) {
  const prompt = el('div');
  const tryAnother = button('用九次记录拟出的问法，再试一件', () => {
    const next = audioClaim(4);
    const ninth = makeMethod('九次试播后', source, allowed);
    const binding = Object.fromEntries(methodSlots(ninth).map(id => [id, id]));
    const tenth = next.bundle.current;
    const trace = applyMethod(ninth, tenth, binding, allowed).at(-1);
    const line = '这件事是看过新问法后专门构造的。改选备用轨，两轨都有声，总音量关闭。';
    const answer = trace.status === 'wrong' ? '这次记录为“否”，问法判错了。'
      : trace.status === 'correct' ? '这次记录为“否”，问法没有判错。' : '问法停在未定。';
    const agree = source.bundle.current.rows.filter(row => bothTracks(row.values) === row.answer).length;
    const alternate = bothTracks(tenth.rows.at(-1).values);
    prompt.replaceChildren(el('p', line), el('p', traceWords(tenth, trace) + answer),
      el('p', '再试一个人为提出的解释。两轨都受总音量控制，选中的轨道有声且总音量打开才有声。前九次它判对了 ' +
        agree + ' 次，第十次它答“' + truth(alternate) + '”。要判断真实设备是哪种情况，还得查设备。'),
      button('另存含第十次的单句', () => save(serializeClaim(next), 'ten.json')));
  });
  prompt.append(tryAnother);
  return prompt;
}
function newPlan(t, allowed, trials) {
  const plan = planInquiry(t, allowed);
  const renew = $('renew');
  $('next').hidden = false;
  if (plan.kind === 'blocked') {
    const [yes, no] = plan.witness;
    renew.append(el('p', '即使用上已见和勾选的所有消息，' + caseName(t, yes) + '和' + caseName(t, no) +
      '仍完全一样，结果却相反。换问法也分不开。还有什么消息能分开这两件事？'));
    return;
  }
  if (plan.kind !== 'plan') {
    renew.append(el('p', '现有材料还没算出一套能逐件判对的问法。先核对' + caseName(t, plan.id) + '里的' +
      (plan.column ? term(t, plan.column) : '结果') + '。'));
    return;
  }
  renew.append(el('p', '在这张表上重新选问题，只用填全的列，最多追加 ' + plan.depth +
    ' 问能逐件判对。用来选问法的材料同时也用来核对，还没有拿新情形检验。'));
  const error = trials[0].rows.find(row => row.status === 'wrong');
  if (error) {
    const actual = t.rows.find(row => row.id === error.id);
    renew.append(el('p', '例如' + caseName(t, error.id) + '，甲答“' + truth(error.output) +
      '”。重新选出的问法在这件事上答“' + truth(actual.answer) + '”。'));
  }
  const name = el('input'), preview = el('pre'), warning = el('p');
  name.id = 'new-name';
  name.type = 'text';
  name.placeholder = '给新问法取名';
  name.value = nameDraft;
  name.oninput = () => { generation++; nameDraft = name.value; warning.textContent = ''; };
  name.setAttribute('aria-label', '新问法的名字');
  warning.setAttribute('role', 'alert');
  const view = el('details', el('summary', '展开从新表求出的问法'), preview);
  const source = target;
  view.ontoggle = () => {
    if (!view.open) return;
    try { preview.textContent = unfoldMethod(makeMethod('待取名', source, allowed)); }
    catch (err) { preview.textContent = err.message; }
  };
  const controls = el('div', name, button('另存新问法', () => {
    warning.textContent = '';
    try {
      const next = makeMethod(name.value, source, allowed);
      save(serializeMethod(next), 'new-method.json');
    } catch (err) { warning.textContent = err.message; }
  }, 'primary'));
  controls.className = 'tools';
  if (stage === 3 && allowed.length === 4) renew.append(challenge(source, allowed));
  renew.append(view, controls, warning, el('small', '新文件保留这次的单句和两版材料。它不会继承旧问法的名字、对应关系或核对结果。'));
}
function run() {
  clearTrial();
  const t = current(), allowed = permitted();
  try {
    const bindings = proposed();
    if (bindings.some(b => Object.values(b).includes(''))) throw new Error('请为每个位置选择对应项，不同位置要接到不同的列。');
    const result = testReadings(method, t, bindings, allowed);
    const {trials, witness} = result;
    for (const [i, trial] of trials.entries()) {
      const heading = el('h2', (i ? '乙' : '甲') + '　' + trialSummary(trial));
      heading.className = trial.wrong ? 'wrong' : trial.undetermined ? '' : 'correct';
      $('tally').append(heading);
      $('substitution').append(el('details', el('summary', '展开接法' + (i ? '乙' : '甲')),
        el('pre', unfoldMethod(method, t, trial.binding, target.meaning))));
    }
    if (witness) {
      const title = witness.kind !== 'split' ? '能分清两种接法吗？'
        : witness.id === null ? '下一次，找这样一种情形' : '这件事能分开两种接法';
      $('difference').append(el('strong', title), splitWords(t, witness));
    }
    $('paths').append(recordedResult(trials, t));
    $('text').onclick = () => save(trialNote(method, target, allowed, result) + '\n', 'method-use.txt');
    newPlan(t, allowed, trials);
    $('out').hidden = false;
  } catch (err) { $('error').textContent = err.message; }
}
$('check').onclick = () => {
  run();
  if (!$('out').hidden) $('out').scrollIntoView({block:'nearest'});
};

function example() {
  nameDraft = '';
  sampleSource = true;
  stage = 0;
  method = libraryMethod();
  target = audioClaim(stage);
  context();
  // Choose the two interpretations using only the first four records. Later
  // evidence is allowed to defeat both, never to silently reorder them.
  const report = candidates(method, current(), permitted());
  fields(report.examples);
  showCandidates(report, false);
  $('guidance').textContent = '先不看列名，从前四次试播中找逐件判对的接法。再看看哪一次试播能淘汰其中一种。';
  run();
}
function showStage(next) {
  const bindings = proposed(), allowed = permitted();
  if (!leaveName()) return;
  nameDraft = '';
  if (next === 3) allowed.push('volume');
  stage = next;
  target = audioClaim(stage);
  context(allowed);
  fields(bindings);
  showCandidates(candidates(method, current(), permitted()), false);
  $('guidance').textContent = '保留刚才的对应，再用这 ' + current().rows.length + ' 件事核对一次。';
  run();
  if ($('out').hidden) $('error').scrollIntoView({block:'nearest'});
  else $('tally').scrollIntoView({block:'start'});
}
$('more').onclick = () => { if (stage !== null && stage < 3) showStage(stage + 1); };
$('again').onclick = () => showStage(0);
$('reset').onclick = () => {
  if (window.confirm('重开示例会换掉本页的问法、单句和试填内容。继续吗？')) example();
};
$('download-method').onclick = () => save(serializeMethod(method), 'method.json');
$('source-claim').onclick = () => save(serializeClaim(method.source), 'source.json');
$('target-claim').onclick = () => save(serializeClaim(target), 'target.json');

for (const key of ['source', 'target']) {
  const input = $(key + '-file');
  $('import-' + key).onclick = () => input.click();
  input.onchange = async () => {
    const file = input.files[0];
    input.value = '';
    if (!file) return;
    const job = ++generation;
    try {
      if (file.size > maxBytes) throw new Error('文件不能超过 1 MiB。');
      const text = new TextDecoder('utf-8', {fatal:true}).decode(await file.arrayBuffer());
      if (generation !== job) return;
      const previous = target, previousMap = proposed();
      if (key === 'source') {
        const next = parseMethod(text);
        if (!leaveName()) return;
        method = next;
        sampleSource = false;
      } else {
        const next = parseClaimRecord(text);
        if (next.bundle.schema !== schema) throw new Error('本页只接受真假表的单句。');
        if (!leaveName()) return;
        target = next;
        stage = null;
      }
      nameDraft = '';
      context([]);
      fields([]);
      if (key === 'target' && canRestore(previous, target, previousMap)) {
        $('restore').hidden = false;
        $('restore').onclick = () => {
          fields(previousMap);
          $('restore').hidden = true;
        };
      }
      $('permissions').open = true;
      $('guidance').textContent = '请先核对每个问题在两边是什么意思，尤其注意是和否的方向。再勾选可以追问的列。本页不凭同名自动连接。';
      $('notice').textContent = '已打开' + file.name + '。更换材料后，请重新指定对应和可问范围。';
    } catch (err) {
      if (job === generation) $('notice').textContent = '没有打开。' + err.message;
    }
  };
}
example();
