import {verifiedRepair} from './claim_repair.mjs';
import {recordOf, sampleClaim, reviseClaim as suggest} from './claim_draft.mjs';
import {repairs} from './claim_logic.mjs';
import {parseClaim} from './claim_parse.mjs';
import {serializeClaim} from './claim_record.mjs';
import {explainClaim} from './claim_words.mjs';
import {compareClaims, inspectClaim, reviseClaim} from './revision_claims.mjs';
import {inquiryNote, inquirySummary, showInquiry} from './inquiry_view.mjs';
import {begin, beginInquiry, change, decisions, handoff, receive, review} from './revision_session.mjs';
import {maxBytes, serializeJson} from './reading.mjs';
import {itemLabel} from './reading_edits.mjs';

const $ = id => document.getElementById(id);
function el(tag, value) {
  const node = document.createElement(tag);
  if (value !== undefined) node.textContent = value;
  return node;
}
function button(label, run) {
  const b = el('button', label);
  b.onclick = guard(run);
  return b;
}
function guard(run) {
  return async event => {
    $('error').hidden = true;
    $('error').textContent = '';
    try { await run(event); }
    catch (err) {
      $('error').textContent = err.message;
      $('error').hidden = false;
      $('error').scrollIntoView({block: 'nearest'});
    }
  };
}
function download(text, name) {
  const a = el('a');
  a.href = URL.createObjectURL(new Blob([text], {type: 'application/json'}));
  a.download = name + '.json';
  a.click();
  setTimeout(() => URL.revokeObjectURL(a.href), 30000);
}

let history = [], inheritedPauses = [], round = null, source, example, loading, savedState;
let priorRecord, checking;
const examples = document.querySelectorAll('[data-example]');
const kind = {holds: '表内成立', pending: '待核', refuted: '有反例', vacuous: '没有同真行'};
const valueOf = v => v === null ? '未知' : v ? '是' : '否';
const currentText = () => round ? serializeJson(round.versions.at(-1).claim) : source;
const archive = () => handoff(round ? [...history, round] : history);

function fits(rounds) {
  try { handoff(rounds, {reserveWithdrawals: true}); }
  catch (err) {
    if (err instanceof TypeError && err.message.includes('1 MiB')) return false;
    throw err;
  }
  return true;
}

function showTable({record, rule, report}) {
  const table = record.bundle.current;
  const outcome = parseClaim(record.sentence).outcome;
  $('question').textContent = table.question;
  $('scope').textContent = table.observer + ' · ' + table.scope;
  $('row-count').textContent = table.rows.length + ' 种情形';
  // Labels and answers may themselves disclose a counterexample. Before the
  // reader commits, reveal only the observations designated by this table.
  const columns = round ? table.columns : table.columns.filter(c => table.visible.includes(c.id));
  $('table-title').textContent = round ? '核对全部材料' : '当时能看到什么？';
  const visible = table.visible.map(id => itemLabel(table.columns, id)).join('、');
  const missing = rule.columns.filter(id => !table.visible.includes(id));
  $('visibility').textContent = round ? (missing.length
    ? '当时看不见' + missing.map(id => '「' + itemLabel(table.columns, id) + '」').join('、')
      + '。要按这句话行动，还得找到及时取得这些消息的办法。'
    : '这句话用到的条件都列为当时可见。')
    : (visible ? '当时可见的条件为「' + visible + '」。' : '当时没有可见条件。') + '记下初判后，再看各行的实际结果。';
  $('visibility').className = round && missing.length ? 'warning' : '';
  const headings = el('tr');
  for (const title of ['情形', ...columns.map(c => itemLabel(table.columns, c.id)), round ? outcome : '实际结果']) {
    headings.append(el('th', title));
  }
  $('evidence').replaceChildren(headings);
  for (const [i, row] of table.rows.entries()) {
    const tr = el('tr');
    const counter = round && report.counterexamples.includes(row.id);
    if (counter) tr.className = 'counter';
    tr.append(el('td', round ? (counter ? '反例 · ' : '') + itemLabel(table.rows, row.id) : '第 ' + (i + 1) + ' 行'));
    for (const c of columns) tr.append(el('td', valueOf(row.values[c.id])));
    tr.append(el('td', round ? valueOf(rule.action === null ? row.answer : row.ok[rule.action]) : '待复核'));
    $('evidence').append(tr);
  }
  $('result').hidden = !round;
  if (!round) return;
  const words = explainClaim(table, rule, outcome, report);
  $('result').className = report.kind === 'holds' ? '' : 'warning';
  $('result').replaceChildren(el('strong', words.verdict), el('div', words.reading));
  if (words.details.length) $('result').append(el('div', words.details[0].text));
}

function showHints({record, rule, report}) {
  const hinted = round.versions.at(-1).hinted;
  $('suggestions').hidden = !hinted;
  $('hint').disabled = hinted;
  if (!hinted) return;
  const table = record.bundle.current;
  const options = repairs(table, rule);
  const text = options.length ? '试着补条件，核对它在表外是否也有根据。'
    : '换个方向会怎样？改写后说的是另一个判断。';
  $('suggestions').replaceChildren(el('p', text));
  const choices = [];
  for (const ids of options) {
    const draft = verifiedRepair(record, rule, ids);
    if (draft) choices.push(draft.sentence);
    if (choices.length === 3) break;
  }
  if (options.length && !choices.length) {
    $('suggestions').replaceChildren(el('p', '请先区分同名的条件，或检查条件名是否可写入句子。'));
    return;
  }
  if (!choices.length) choices.push(suggest(record, rule.mode === 'if' ? 'onlyIf' : 'if').sentence);
  for (const sentence of choices) {
    const b = button(sentence, () => { $('revision').value = sentence; syncDraft(); $('revision').focus(); });
    b.className = 'link';
    $('suggestions').append(b);
  }
  if (report.kind === 'pending') $('suggestions').append(el('p', '也可以先回到原件核实未知处。'));
}

function showPauses({paused, active, quorum}, list) {
  const panel = $('pause-panel');
  panel.hidden = !!list;
  panel.className = paused.length ? 'active' : '';
  if (paused.length) panel.open = true;
  $('pauses').replaceChildren();
  $('pause-note').textContent = '';
  if (list) return;
  for (const actor of ['甲', '乙', '丙']) {
    const held = paused.includes(actor);
    const b = button(actor + (held ? '解除' : '暂缓'), () => update({type: held ? 'resume' : 'pause', actor}));
    if (held) b.className = 'resume';
    $('pauses').append(b);
  }
  $('pause-note').textContent = paused.length
    ? '还在等' + paused.join('、') + '解除。解除不改票数。' +
      (active.length >= quorum ? '现有同意已足票，仍需另点生成。' : '还需足票。')
    : '目前无人暂缓。试读文件不会替任何一席提出暂缓。';
}

function showConsent({current, consent, list}) {
  showPauses(consent, list);
  $('seat-rule').textContent = list
    ? '清单已生成，不能追改。再次下载仍保留原名单。换人可另起一轮。'
    : '同意只针对本稿原句。生成前撤回，只把自己从本稿同意名单中移除，历史表态仍保留。其余席位足票时仍可生成，除非有人暂缓。';
  $('single').textContent = consent.paused.length ? '仅下载此稿（不含暂缓）' : '下载此稿';
  const n = consent.active.length;
  const enough = current.report.kind === 'holds';
  const recent = round.events.at(-1);
  const ignored = consent.ignored.has(round.events.length - 1);
  $('reason').textContent = (ignored ? recent.actor + '的旧票未计入。' : '') + '门槛 ' + consent.quorum + ' 席，已有 ' + n + ' 席同意。' +
    (!enough ? '须在现表内成立，且至少有一行条件与结果同真。' : '本表支持此稿，仍需独立复查。');
  $('seats').replaceChildren();
  for (const actor of ['甲', '乙', '丙']) {
    const yes = consent.active.includes(actor);
    const row = el('div');
    row.className = 'line';
    const state = el('span', yes ? '已同意' : consent.latest[actor] ? '已撤回' : '未表态');
    if (yes) state.className = 'yes';
    row.append(el('strong', actor), state);
    if (!list) {
      const label = yes ? '撤回' : consent.latest[actor] ? '重新同意' : '同意';
      const b = button(label, () => update({type: yes ? 'withdraw' : 'endorse', actor}));
      b.setAttribute('aria-label', actor + label);
      b.dataset.positive = String(!yes);
      row.append(b);
      if (!yes && round.events.some(e => e.type === 'endorse' && e.actor === actor)) {
        const retry = button('重送旧票', () => update({type: 'redeliver', actor}));
        retry.setAttribute('aria-label', actor + '重送旧票');
        retry.dataset.positive = 'true';
        row.append(retry);
      }
    }
    $('seats').append(row);
  }
}

const topics = {reason: '判断的根据', kept: '要保住的事', next: '下一步', reopen: '什么会让判断改变'};
const keys = Object.keys(topics);
const field = key => $('reflection-form').elements.namedItem(key);

function reflectionNote(note, version) {
  const details = el('details');
  details.className = 'reflection';
  details.append(el('summary', '稿 ' + version + ' · 本轮读者的自述'));
  const list = el('dl');
  for (const key of keys) list.append(el('dt', topics[key]), el('dd', note[key]));
  details.append(list);
  return details;
}

function showTrail() {
  $('trail').replaceChildren();
  $('count').textContent = '共 ' + (history.length + 1) + ' 轮';
  [...history, round].forEach((r, i) => {
    const {claims, list, consent} = review(r);
    const details = el('details');
    details.open = i === history.length;
    details.append(el('summary', '第 ' + (i + 1) + ' 轮 · ' + claims.length + ' 稿 · ' +
      (list ? '已生成清单' : '未执行')));
    details.append(el('p', '初判为「' + r.first.decision + '」。原定行动为「' + r.first.action + '」。'));
    if (r.first.inquiry) {
      const note = inquiryNote(r.first, claims[0].record.bundle.current);
      if (i !== history.length || claims.length > 1) {
        const view = el('details');
        view.append(el('summary', '只用这次自查的读数再算'));
        view.ontoggle = () => {
          if (view.open && view.children.length === 1) view.append(inquirySummary(r.first, claims[0]));
        };
        note.append(view);
      }
      details.append(note);
    }
    const last = r.versions.at(-1).reflection;
    details.append(el('p', last ? '末稿写下的下一步是「' + last.next + '」。' : '末稿未写下一步。'));
    claims.forEach(({record, report}, j) => {
      const {claim, hinted, reflection} = r.versions[j];
      const text = serializeJson(claim);
      const line = el('p', '稿 ' + (j + 1) + ' · ' + kind[report.kind]
        + (hinted ? ' · 已请求提示' : '') + (reflection ? '' : ' · 未留自述') + '　' + record.sentence);
      const b = button('另存单句', () => download(text, 'claim-' + (i + 1) + '-' + (j + 1)));
      b.className = 'link';
      line.append(b);
      details.append(line);
      if (j) {
        const diff = compareClaims(serializeJson(r.versions[j - 1].claim), text);
        const changes = [diff.sentenceChanged && '原话', diff.contextChanged && '语境',
          diff.factsChanged && '表中材料', diff.visibilityChanged && '可见条件'].filter(Boolean);
        const old = diff.beforeOnCurrent ? '前句在新表中' + kind[diff.beforeOnCurrent.kind] + '。'
          : '语境或用词改变，不能沿用前一句的解释。';
        details.append(el('p', (changes.length ? changes.join('、') + '有变化。' : '未见实质变化。') + old));
      }
      if (reflection) details.append(reflectionNote(reflection, j + 1));
    });
    const inherited = r.events[0].paused;
    if (inherited) details.append(el('p', '接手时仍在暂缓的席位为' + inherited.join('、') + '。'));
    const steps = r.events.slice(1).map((e, index) => {
      if (e.type === 'pause' || e.type === 'resume') {
        return '稿 ' + e.version + ' ' + e.actor + (e.type === 'pause' ? '暂缓生成' : '解除暂缓');
      }
      if (e.type === 'execute') return '生成清单';
      if (e.type === 'reconsider') return '改至稿 ' + e.version;
      const late = consent.ignored.has(index + 1);
      return '稿 ' + e.version + ' ' + e.actor + (e.type === 'withdraw' ? '撤回' : '同意')
        + ' #' + e.seq + (late ? '（旧消息未计）' : '');
    });
    if (steps.length) details.append(el('p', steps.join(' → ')));
    if (consent.paused.length) details.append(el('p', '交出时仍在等' + consent.paused.join('、') + '解除暂缓。'));
    details.append(el('p', '末稿计入的同意为' + (consent.active.join('、') || '零席') + '。'));
    $('trail').prepend(details);
  });
}

function render(resetEditor = false) {
  const state = savedState = round && review(round);
  const current = state ? state.current : inspectClaim(source);
  $('limits').hidden = true;
  $('limits').replaceChildren();
  if (round?.first.inquiry && round.versions.length === 1) {
    $('limits').append(inquirySummary(round.first, state.claims[0]));
    $('limits').hidden = false;
  }
  $('desk').hidden = false;
  $('save').disabled = !round;
  $('single').hidden = !round;
  $('start').hidden = !!round;
  $('editing').hidden = !round || !!state.list;
  $('approval').hidden = $('past').hidden = !round;
  $('prior').hidden = !round || !priorRecord;
  $('version').textContent = '第 ' + (history.length + 1) + ' 轮　/　'
    + (round ? '第 ' + round.versions.length + ' 稿' : history.length ? '接手的末稿' : '待核原话');
  $('sentence').textContent = current.record.sentence;
  $('note').textContent = example === 'vote' && round && current.record.bundle.current.question === '能解除刹车并重新授权吗？' ? '表内的旧票不可撤回。页面上的三席只决定是否生成练习清单。' : '';
  if (example === 'brake' && round && current.record.bundle.current.question === '在给定初态，规则允许下一步按表决撤销刹车吗？') {
    $('note').textContent = '这里问任选的初态。按原制动规则实际启用后会清零票数，正门槛下没有再投票的步骤。本页三席只能生成练习清单。';
  }
  showTable(current);
  if (!state) {
    // On handover, remove the last reader's words even from collapsed panels.
    $('result').className = '';
    $('suggestions').hidden = true;
    $('hint').disabled = false;
    $('pause-panel').hidden = true;
    $('pause-panel').open = false;
    $('pause-panel').className = '';
    $('single').textContent = '下载此稿';
    $('execute').disabled = true;
    $('execute').textContent = '生成并下载复核清单';
    for (const id of ['trail', 'count', 'status', 'reason', 'seat-rule', 'seats', 'pauses', 'pause-note', 'result', 'suggestions', 'reflection-state']) {
      $(id).replaceChildren();
    }
    $('revision').value = '';
    $('reflection-form').reset();
    $('reflection').open = false;
    return;
  }
  if (resetEditor) {
    $('revision').value = current.record.sentence;
    $('reflection').open = false;
    restoreReflection();
  }
  showHints(current);
  showConsent(state);
  showTrail();
  syncDraft();
}

function dirty() {
  return round && !$('editing').hidden &&
    $('revision').value.trim() !== round.versions.at(-1).claim.sentence.trim();
}
function restoreReflection() {
  const note = round.versions.at(-1).reflection;
  for (const key of keys) field(key).value = note?.[key] ?? '';
}
function reflectionDirty() {
  if (!round || savedState.list) return false;
  const note = round.versions.at(-1).reflection;
  return keys.some(key => field(key).value !== (note?.[key] ?? ''));
}
function syncDraft() {
  const pending = dirty(), reading = loading?.id === 'replacement';
  const {consent, current, ready, list} = savedState;
  const unavailable = {refuted: '原话有反例', pending: '仍有未决情形', vacuous: '没有同真行'};
  const waiting = consent.paused.length > 0;
  const progress = waiting ? consent.paused.join('、') + '已暂缓生成' : unavailable[current.report.kind];
  $('status').textContent = list ? '已生成清单' : reading ? (waiting ? '已暂缓，正在读取新材料' : '正在读取新材料，仍可撤回')
    : progress ?? (ready ? '可以生成清单' : '还需 ' + (consent.quorum - consent.active.length) + ' 席同意');
  $('open').disabled = reading;
  const writing = reflectionDirty();
  const unsaved = pending || writing;
  // A reflection belongs to the saved sentence, never to its unsaved replacement.
  const note = round.versions.at(-1).reflection;
  const status = '· 稿 ' + round.versions.length + ' · ' +
    (writing ? '尚未保存' : pending ? '请先保存新稿或放弃修改' : note ? '已保存' : '可选');
  if ($('reflection-state').textContent !== status) $('reflection-state').textContent = status;
  $('reflection-state').className = unsaved ? 'draft' : '';
  $('reflection-fields').disabled = reading || pending || !!list;
  $('reflection-save').disabled = $('reflection-undo').disabled = !writing;
  $('revision').disabled = writing;
  for (const b of $('suggestions').querySelectorAll('button')) b.disabled = writing;
  $('unsaved').hidden = !pending;
  $('revise').disabled = !pending;
  for (const id of ['save', 'single', 'replace', 'next']) $(id).disabled = unsaved;
  for (const button of $('seats').querySelectorAll('[data-positive=true]')) button.disabled = pending;
  $('execute').disabled = reading || unsaved || !(ready || list);
  $('execute').textContent = writing ? '先保存自述或放弃修改' : pending ? '先保存新稿或放弃修改'
    : list ? '再次下载复核清单' : waiting ? '等待解除暂缓' : '生成并下载复核清单';
}
$('reflection-form').oninput = syncDraft;
$('reflection-undo').onclick = () => {
  restoreReflection();
  syncDraft();
};
$('reflection-form').onsubmit = guard(event => {
  event.preventDefault();
  const reflection = Object.fromEntries(keys.map(key => [key, field(key).value.trim()]));
  update({type: 'reflect', reflection});
});
window.addEventListener('beforeunload', event => {
  if (dirty() || reflectionDirty()) {
    event.preventDefault();
    event.returnValue = true;
  }
});
$('revision').oninput = syncDraft;
$('undo').onclick = () => {
  $('revision').value = round.versions.at(-1).claim.sentence;
  syncDraft();
};

function setExample(id) {
  example = id;
  for (const b of examples) b.setAttribute('aria-pressed', String(b.dataset.example === id));
}

function update(command, replaced = false) {
  if (loading?.id === 'replacement' && command.type === 'execute') {
    throw new Error('正在读取新材料，暂不能生成清单。');
  }
  if (reflectionDirty() && ['reconsider', 'execute'].includes(command.type)) {
    throw new Error('请先保存本稿自述或放弃这次修改。');
  }
  if (dirty() && !['withdraw', 'pause', 'resume', 'reconsider', 'hint'].includes(command.type)) {
    throw new Error('请先保存新稿或放弃修改。');
  }
  const next = change(round, command);
  // Keep the complete artifact exportable before committing any new step.
  let text;
  try { text = handoff([...history, next], {reserveWithdrawals: true}); }
  catch (error) {
    if (!error.message.includes('1 MiB')) throw error;
    throw new Error('这一步连同预留的撤回和解除空间会超过 1 MiB。操作未生效，请导出记录或精简自述。');
  }
  // The same question can now have different rules. Drop the old caption
  // only after a replacement has passed validation and fits in the archive.
  if (replaced) setExample(undefined);
  round = next;
  // A new draft supersedes the read. A withdrawal stays in this draft's history.
  if (command.type === 'reconsider') loading = null;
  if (command.type === 'reflect') restoreReflection();
  render(command.type === 'reconsider');
  return text;
}
function startLoad(id) {
  loading = {id};
  if (round) syncDraft();
  return loading;
}
function load(input, id, passing = false) {
  if (reflectionDirty()) throw new Error('请先保存本稿自述或放弃这次修改。');
  const next = receive(input);
  // A new round copies the entire last claim. Probe the smallest legal entry
  // before replacing the only page from which the previous reader can export.
  const full = next.history.length > 0 && !fits([...next.history, begin(next.text, decisions[0], '-', 1, next.paused)]);
  if (passing && full) {
    throw new Error('再加一轮会超过 1 MiB。本轮已保留。请用「导出记录」交给下一人，重新打开后可从末稿接续，保留未解除的暂缓。');
  }
  if (passing && priorRecord && !window.confirm('另起一轮前的记录没有并入本轮。换人后本页将无法再取回那份副本。要继续吗？取消后可先另存前轮记录。')) return;
  clearInquiry();
  $('inspect').disabled = $('commit').disabled = full;
  $('capacity').hidden = !full;
  priorRecord = null;
  loading = null;
  history = next.history;
  inheritedPauses = next.paused;
  setExample(id);
  source = next.text;
  round = null;
  $('open').disabled = false;
  $('start').reset();
  render();
  window.scrollTo(0, 0);
}
async function choose(id) {
  const ticket = startLoad(id), previous = round;
  const url = id === 'pickup' ? 'reading-pickup.json' : 'revision-' + id + '.json';
  const response = await fetch(url);
  if (!response.ok) throw new Error('例子未能载入。请从本地服务打开此页。');
  const input = id === 'pickup' ? serializeClaim(recordOf(await response.json(), sampleClaim('pickup')))
    : await response.text();
  if (ticket === loading && previous === round) load(input, id);
}
function canLeave() {
  if (checking) return window.confirm('换材料会放弃本次自查和初判。仍要切换吗？');
  if (reflectionDirty()) throw new Error('请先保存本稿自述或放弃这次修改。');
  if (priorRecord) return window.confirm('切换会清空本轮和未并入的前轮记录。要继续吗？取消后可分别导出两份记录。');
  return !(round || history.length || $('action').value)
    || window.confirm('切换会清空本页进度。需要保留时，请先取消并导出记录。');
}
for (const b of examples) b.onclick = guard(() => {
  if (canLeave()) return choose(b.dataset.example);
});
for (const group of ['choices', 'secondChoices']) {
  for (const decision of decisions) {
    const label = el('label'), radio = el('input');
    radio.type = 'radio';
    radio.required = true;
    radio.name = 'decision';
    radio.value = decision;
    label.append(radio, el('span', decision));
    $(group).append(label);
  }
}

function clearInquiry() {
  checking = null;
  $('inquiry').hidden = true;
  $('inquiry').reset();
  $('firstWords').textContent = $('openedCount').textContent = '';
}

function startInquiry(first, quorum, fresh) {
  // Do not start a round or expose a verdict until the reader explicitly ends
  // this stage. In particular, no hints, imported trail, optional votes or
  // old row labels are rendered. Another in-flight import can no longer win.
  const {record, rule} = inspectClaim(source);
  const table = record.bundle.current;
  const session = checking = {first, quorum, fresh, opened: []};
  loading = null;
  $('start').hidden = true;
  $('inquiry').hidden = false;
  $('table-title').textContent = '选择要查看的行';
  $('visibility').textContent = '按需展开一行，查看这件事的其余读数和结果。行名暂不显示。';
  $('firstWords').textContent = '初判「' + first.decision + '」，原拟行动「' + first.action + '」。';
  const count = () => {
    $('openedCount').textContent = '已展开 ' + session.opened.length + ' / ' + table.rows.length + ' 行';
  };
  count();
  showInquiry($('evidence'), table, rule, parseClaim(record.sentence).outcome, session.opened, id => {
    if (checking !== session || session.opened.includes(id)) return false;
    session.opened.push(id);
    count();
    return true;
  });
  window.scrollTo(0, 0);
}

function enterRound(next, fresh) {
  if (fresh) {
    priorRecord = archive();
    history = [];
  }
  loading = null;
  clearInquiry();
  round = next;
  render(true);
}

$('start').onsubmit = guard(event => {
  event.preventDefault();
  if (round || checking) return;
  const first = {decision: new FormData($('start')).get('decision'), action: $('action').value.trim()};
  const quorum = Number($('quorum').value);
  const fresh = event.submitter === $('fresh') || event.submitter === $('fresh-inspect');
  const own = event.submitter === $('inspect') || event.submitter === $('fresh-inspect');
  // Reserve enough space for opening every row even if no response is given.
  const next = own ? beginInquiry(source, first.decision, first.action, quorum,
    {opened: inspectClaim(source).record.bundle.current.rows.map(r => r.id), response: null}, inheritedPauses)
    : begin(source, first.decision, first.action, quorum, inheritedPauses);
  if (!fits(fresh ? [next] : [...history, next])) {
    if (!history.length || fresh) throw new Error('本轮记录会超过 1 MiB。请缩短行动说明或先精简原材料。');
    $('capacity').hidden = false;
    throw new Error('本次初判加入记录后超过 1 MiB。请缩短行动说明，或从末稿另起一轮。');
  }
  if (own) startInquiry(first, quorum, fresh);
  else enterRound(next, fresh);
});

function finishInquiry(response) {
  if (!checking) return;
  const {first, quorum, fresh, opened} = checking;
  const next = beginInquiry(source, first.decision, first.action, quorum, {opened, response}, inheritedPauses);
  if (!fits(fresh ? [next] : [...history, next])) {
    throw new Error('加入说明后记录超过 1 MiB。已保留展开的材料，请缩短说明，或只记录展开的行。');
  }
  enterRound(next, fresh);
  $('result').scrollIntoView({block: 'nearest'});
}
$('inquiry').onsubmit = guard(event => {
  event.preventDefault();
  finishInquiry({decision: new FormData($('inquiry')).get('decision'),
    reason: $('basis').value.trim(), action: $('intention').value.trim()});
});
$('skip').onclick = guard(() => {
  if (($('basis').value || $('intention').value || new FormData($('inquiry')).get('decision'))
      && !window.confirm('本次补写的判断和打算不会保存。仍要只记展开的行吗？')) return;
  finishInquiry(null);
});
$('hint').onclick = guard(() => update({type: 'hint'}));
$('revise').onclick = guard(() => {
  const sentence = $('revision').value.trim();
  if (!dirty()) throw new Error('原话尚未改变。');
  update({type: 'reconsider', text: reviseClaim(currentText(), sentence)});
});
$('single').onclick = guard(() => download(currentText(), 'claim'));
$('save').onclick = guard(() => download(archive(), 'review-history'));
$('prior').onclick = guard(() => download(priorRecord, 'prior-history'));
$('execute').onclick = guard(() => {
  const text = review(round).list ? archive() : update({type: 'execute'});
  download(text, 'review-list');
});
$('next').onclick = guard(() => load(archive(), example, true));
$('open').onclick = () => $('file').click();
$('replace').onclick = () => $('replacement').click();
for (const id of ['file', 'replacement']) $(id).onchange = guard(async () => {
  const file = $(id).files[0];
  $(id).value = '';
  if (!file) return;
  if (id === 'file' && loading?.id === 'replacement') {
    throw new Error('正在读取新材料，请稍后再打开其他文件。');
  }
  const ticket = startLoad(id), previous = round;
  let text;
  try {
    if (file.size > maxBytes) throw new Error('交接文件不能超过 1 MiB。');
    text = await file.text();
    if (ticket !== loading) return;
  } catch (error) {
    if (ticket !== loading) return;
    throw error;
  } finally {
    if (ticket === loading) {
      loading = null;
      if (round) syncDraft();
    }
  }
  if (id === 'file') {
    if (previous !== round) throw new Error('页面已变动，请重新打开文件。');
    if (canLeave()) load(text);
  } else {
    if (dirty()) throw new Error('请先保存新稿或放弃修改。');
    update({type: 'reconsider', text}, true);
  }
});
const initial = new URLSearchParams(location.search).get('example');
guard(() => choose(['prw', 'vote', 'brake'].includes(initial) ? initial : 'pickup'))();
