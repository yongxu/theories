import {el, save} from './page_elements.mjs';
import {verifiedRepair} from './claim_repair.mjs';
import {recordOf, sampleClaim, reviseClaim as suggest} from './claim_draft.mjs';
import {repairs} from './claim_logic.mjs';
import {parseClaim} from './claim_parse.mjs';
import {serializeClaim} from './claim_record.mjs';
import {explainClaim} from './claim_words.mjs';
import {inspectClaim, reviewScope, reviseClaim} from './revision_claims.mjs';
import {ruleAlternatives, seats} from './revision_consent.mjs';
import {keys, showTrail} from './revision_trail.mjs';
import {inquirySummary, showInquiry} from './inquiry_view.mjs';
import {begin, beginInquiry, change, decisions, fits, handoff, issueReview, issueWindow, receive, review} from './revision_session.mjs';
import {reviewWenz} from './review_wenz.mjs';
import {maxBytes, serializeJson} from './reading.mjs';
import {itemLabel} from './reading_edits.mjs';

const $ = id => document.getElementById(id);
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
let history = [], inheritedPauses = [], round = null, source, example, loading, savedState;
let priorRecord, priorHistory, importedRecord, checking, issuance;
const examples = document.querySelectorAll('[data-example]');
const valueOf = v => v === null ? '未知' : v ? '是' : '否';
const currentText = () => round ? serializeJson(round.versions.at(-1).claim) : source;
const archive = () => handoff(round ? [...history, round] : history);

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

function showPauses({paused}, list) {
  const panel = $('pause-panel');
  panel.hidden = !!list;
  panel.className = paused.length ? 'active' : '';
  if (paused.length) panel.open = true;
  $('pauses').replaceChildren();
  $('pause-note').textContent = '';
  if (list) return;
  for (const actor of seats) {
    const held = paused.includes(actor);
    const b = button(actor + (held ? '解除' : '暂缓'), () => update({type: held ? 'resume' : 'pause', actor}));
    if (held) b.className = 'resume';
    $('pauses').append(b);
  }
  let note = '目前无人暂缓。试读文件不会替任何一席提出暂缓。';
  if (paused.length) note = '还在等' + paused.join('、') + '解除。解除不改票数。';
  if (paused.length === 1) {
    // Recording the release consumes space even when it restores readiness.
    const after = change(round, {type: 'resume', actor: paused[0]});
    const forecast = issueWindow([...history, after]);
    note += forecast.status === 'ready' ? '解除后仍需另点生成。' : '按已保存的记录，解除后仍不能生成。' + forecast.reason;
  }
  $('pause-note').textContent = note;
}

function showProjection({current, consent}) {
  const supported = current.report.kind === 'holds';
  const short = consent.quorum - consent.active.length;
  const lines = ruleAlternatives(consent, supported).map(({lift, waiting, allowed}) => {
    const label = lift ? '只由' + lift + '解除后' : '现在';
    const reasons = [];
    if (!supported) reasons.push('现表未支持');
    if (short > 0) reasons.push('还差 ' + short + ' 票');
    if (waiting.length) reasons.push('等' + waiting.join('、') + '解除');
    if (consent.executed) reasons.push('已生成，不能重复执行');
    return label + '　' + (allowed ? '规则许可' : reasons.join('，')) + '。';
  });
  $('rule-projection').textContent = lines.join('\n');
}

function showConsent({current, consent, list}) {
  showPauses(consent, list);
  $('seat-rule').textContent = list
    ? '清单已生成，不能追改。再次下载仍保留原名单。换人可另起一轮。'
    : '同意只针对本稿原句。撤票只移除自己的同意，历史表态仍保留。是否能生成还要看其余各席、原句与记录余量。';
  $('single').textContent = consent.paused.length ? '仅下载此稿（不含暂缓或历稿）' : '仅下载此稿（不含历稿）';
  const n = consent.active.length;
  const enough = current.report.kind === 'holds';
  const recent = round.events.at(-1);
  const ignored = consent.ignored.has(round.events.length - 1);
  $('reason').textContent = (ignored ? recent.actor + '的旧票未计入。' : '') + '门槛 ' + consent.quorum + ' 席，已有 ' + n + ' 席同意。' +
    (!enough ? '须在现表内成立，且至少有一行条件与结果同真。' : '本表支持此稿，仍需独立复查。');
  $('seats').replaceChildren();
  for (const actor of seats) {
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

const field = key => $('reflection-form').elements.namedItem(key);

function comparison(separate) {
  const saved = round;
  const offer = savedState.list ? null : guard(sentence => {
    if (round !== saved || loading) throw new Error('页面正在变化，请重新核对当前稿。');
    if (dirty() || reflectionDirty()) throw new Error('请先保存正在写的内容，或放弃修改。');
    $('revision').value = sentence;
    syncDraft();
    $('revision').focus();
  });
  return {separate, current: currentText(), offer};
}

// A separate matter may also have a backup, but only the same matter
// has a preceding history. Never mount either reader's words at intake.
function showSeparate() {
  const panel = $('separate');
  const target = $('separate-trail');
  target.replaceChildren();
  panel.hidden = !round || !priorHistory;
  if (panel.hidden) panel.open = false;
  else if (panel.open) showTrail(target, priorHistory, comparison(true));
}
$('separate').ontoggle = showSeparate;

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
  showSeparate();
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
    $('room').hidden = true;
    $('room').textContent = $('rule-projection').textContent = '';
    $('rules').open = false;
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
  issuance = issueWindow([...history, round]);
  const noSpace = issuance.status.startsWith('no-');
  $('room').hidden = !noSpace;
  $('room').textContent = noSpace ? issuance.reason + ' 请导出完整记录，留好原件后再续审。' : '';
  showHints(current);
  showConsent(state);
  showProjection(state);
  $('count').textContent = '共 ' + (history.length + 1) + ' 轮';
  showTrail($('trail'), [...history, round], comparison(false));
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
  const pending = dirty(), reading = loading?.id === 'replacement', deciding = loading?.id === 'matter';
  const {consent, current, ready, list} = savedState;
  const unavailable = {refuted: '原话有反例', pending: '仍有未决情形', vacuous: '没有同真行'};
  const waiting = consent.paused.length > 0;
  const progress = waiting ? consent.paused.join('、') + '已暂缓生成' : unavailable[current.report.kind];
  $('status').textContent = list ? '已生成清单' : reading ? (waiting ? '已暂缓，正在读取新材料' : '正在读取新材料，仍可撤回')
    : progress ?? (ready ? '可以生成清单' : '还需 ' + (consent.quorum - consent.active.length) + ' 席同意');
  if (issuance.status.startsWith('no-') && !reading) $('status').textContent = '暂时不能生成';
  if (deciding) $('status').textContent = '待确认新材料属于哪件事';
  $('open').disabled = reading || deciding;
  const writing = reflectionDirty();
  const unsaved = pending || writing;
  if (unsaved && !reading && !deciding && !waiting) $('status').textContent = '有未保存的修改，暂不能生成';
  // A reflection belongs to the saved sentence, never to its unsaved replacement.
  const note = round.versions.at(-1).reflection;
  const status = '· 稿 ' + round.versions.length + ' · ' +
    (writing ? '尚未保存' : pending ? '请先保存新稿或放弃修改' : note ? '已保存' : '可选');
  if ($('reflection-state').textContent !== status) $('reflection-state').textContent = status;
  $('reflection-state').className = unsaved ? 'draft' : '';
  $('reflection-fields').disabled = reading || deciding || pending || !!list;
  $('reflection-save').disabled = $('reflection-undo').disabled = !writing;
  $('revision').disabled = writing || deciding;
  for (const b of $('suggestions').querySelectorAll('button')) b.disabled = writing || deciding;
  $('unsaved').hidden = !pending;
  $('revise').disabled = !pending;
  $('save').disabled = $('single').disabled = $('proof').disabled = unsaved;
  $('replace').disabled = $('next').disabled = unsaved || deciding;
  for (const button of $('seats').querySelectorAll('[data-positive=true]')) button.disabled = pending;
  $('execute').disabled = reading || deciding || unsaved || !(issuance.status === 'ready' || list);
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
  if (loading?.id === 'matter' && !['withdraw', 'pause', 'resume', 'endorse', 'redeliver', 'hint'].includes(command.type)
      && !(command.type === 'reconsider' && command.sameMatter)) {
    throw new Error('请先确认新材料是否仍属同一件事。');
  }
  if (loading?.id === 'replacement' && command.type === 'execute') {
    throw new Error('正在读取新材料，暂不能生成清单。');
  }
  if (reflectionDirty() && ['reconsider', 'execute'].includes(command.type)) {
    throw new Error('请先保存本稿自述或放弃这次修改。');
  }
  if (dirty() && !['withdraw', 'pause', 'resume', 'reconsider', 'hint'].includes(command.type)) {
    throw new Error('请先保存新稿或放弃修改。');
  }
  const issuing = command.type === 'execute';
  const issued = issuing && issueReview([...history, round]);
  const next = issuing ? issued.round : change(round, command);
  if (!issuing && !fits([...history, next])) {
    throw new Error('这一步连同预留的撤回和解除空间会超过 1 MiB。操作未生效，请导出记录，留好原件。');
  }
  // The same question can now have different rules. Drop the old caption
  // only after a replacement has passed validation and fits in the archive.
  if (replaced) setExample(undefined);
  round = next;
  // A new draft supersedes the read. A withdrawal stays in this draft's history.
  if (command.type === 'reconsider') clearLoad();
  if (command.type === 'reflect') restoreReflection();
  render(command.type === 'reconsider');
  if (issued) return issued.text;
}
function clearLoad() {
  loading = null;
  $('matter').hidden = true;
  $('matter-new').textContent = $('matter-diff').textContent = '';
}
function startLoad(id) {
  if (loading?.id === 'matter') throw new Error('请先处理正在核对的新材料。');
  loading = {id};
  if (round) syncDraft();
  return loading;
}
function load(input, id, passing = false) {
  if (passing && loading?.id === 'matter') throw new Error('请先确认新材料是否仍属同一件事。');
  if (passing && dirty()) throw new Error('请先保存新稿或放弃修改。');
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
  priorHistory = null;
  clearLoad();
  history = next.history;
  importedRecord = history.length ? input : null;
  inheritedPauses = next.paused;
  setExample(id);
  source = next.text;
  round = null;
  $('open').disabled = false;
  $('start').reset();
  render();
  window.scrollTo(0, 0);
}
// Reproduce the two saved plans in the pickup exercise through the ordinary
// review and export path. The reader receives no cached result.
function pickupHandoff(text) {
  const kept = '只有「码有效」，才「现在能取件」。';
  let previous = begin(text, '接受', '有码就去取件', 2);
  previous = change(previous, {type: 'reconsider', text: reviseClaim(text, kept)});
  for (const actor of ['甲', '乙']) previous = change(previous, {type: 'endorse', actor});
  const note = (next, reason) => ({type: 'reflect', reflection: {
    reason, kept, next, reopen: '出现无码取件的情形。',
  }});
  previous = change(previous, note('只要「码有效」且「柜机可用」，就「现在能取件」。', '柜机停用也可能有码。'));
  previous = change(previous, {type: 'pause', actor: '丙'});
  previous = change(previous, note('只要「码有效」且「已到站」且「柜机可用」，就「现在能取件」。',
    '柜机停用或包裹未到都可能有码。'));
  return handoff([previous], {reserveWithdrawals: true});
}

async function choose(id) {
  const ticket = startLoad(id), previous = round;
  const pickup = id === 'pickup' || id === 'handoff';
  const url = pickup ? 'reading-pickup.json' : 'revision-' + id + '.json';
  const response = await fetch(url);
  if (!response.ok) throw new Error('例子未能载入。请从本地服务打开此页。');
  const input = pickup ? serializeClaim(recordOf(await response.json(), sampleClaim('pickup')))
    : await response.text();
  if (ticket === loading && previous === round) load(id === 'handoff' ? pickupHandoff(input) : input, id);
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
    // Preserve the original file, including a list from an older issuer.
    priorRecord = importedRecord;
    priorHistory = history;
    history = [];
  }
  importedRecord = null;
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
$('single').onclick = guard(() => save(currentText(), 'claim.json'));
$('save').onclick = guard(() => save(archive(), 'review-history.json'));
$('prior').onclick = guard(() => save(priorRecord, 'prior-history.json'));
$('execute').onclick = guard(() => {
  save(savedState.list ? archive() : update({type: 'execute'}), 'review-list.json');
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
    if (savedState.consent.paused.length) {
      const {changed, differences} = reviewScope(currentText(), text);
      if (changed) {
        const {record} = inspectClaim(text);
        const {question, observer, scope} = record.bundle.current;
        loading = {id: 'matter', text};
        $('matter-diff').textContent = differences.join('、') + '有变化。原稿仍保留，可继续撤票。';
        $('matter-new').textContent = [question, observer + ' · ' + scope, record.sentence].join('\n');
        $('matter').hidden = false;
        syncDraft();
        $('matter-title').focus();
        return;
      }
    }
    update({type: 'reconsider', text}, true);
  }
});
$('continue-matter').onclick = guard(() => {
  if (loading?.id !== 'matter') return;
  update({type: 'reconsider', text: loading.text, sameMatter: true}, true);
});
$('keep-matter').onclick = guard(() => {
  if (loading?.id !== 'matter') return;
  clearLoad();
  syncDraft();
});
$('separate-matter').onclick = guard(() => {
  if (loading?.id !== 'matter') return;
  if (priorRecord && !window.confirm('另开后，本页无法再取回先前未并入的记录。已另存那一份吗？')) return;
  const backup = archive();
  const {text} = loading;
  save(backup, 'original-review.json');
  load(text);
  priorRecord = backup;
});
$('proof').onclick = guard(() => {
  if (!round || dirty() || reflectionDirty()) throw new Error('请先确认本稿。');
  const {consent, current} = savedState;
  save(reviewWenz(consent, current.report.kind === 'holds'), 'review.wenz');
});
const initial = new URLSearchParams(location.search).get('example');
guard(() => choose(['prw', 'vote', 'brake', 'handoff'].includes(initial) ? initial : 'pickup'))();
