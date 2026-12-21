import {nextStep, prepareUse} from './use_review.mjs';
import {examples, examplePair} from './use_examples.mjs';
import {choiceKind, orderViews} from './choice_order.mjs';
import {itemLabel} from './reading_edits.mjs';
import {maxBytes, serializeJson} from './reading.mjs';
import {receive} from './revision_session.mjs';

const $ = id => document.getElementById(id);
const tabs = document.querySelectorAll('[data-case]');
const sourceInfo = {
  citations: ['源码快照 · 44091d2067 → b208cd78fa',
    '两处引用来自本仓库的固定版本。wellStratified 迁到了 Carrier.lean 第 55 行，原第 129 行不可再引。另一条仍在原位。实时检查须另读本地源码。'],
  brake: ['原问审计 · Q10 表决撤销',
    '四行从 Lean 的制动规则算出。固定门槛与倒计时均为一，从安全初态放宽到任意钥匙状态。这里没有说这些状态在启用后都能到达。'],
  pickup: ['取件演示 · 增加两种情形',
    '旧清单只列了到站可取的一行。试试上方的筛选框。新材料的作者把“只要”改成了“只有”，两句话要分别核对。'],
  deleted: ['删行演示 · 两轮交接',
    '第二人保留了原话和范围，却在交出前把五行缩成三行。最后两张表完全一致。取回早一稿，看看哪些情形没有传到这里。'],
  adapter: ['转接线演示 · 改变消息时机',
    '电脑、投影仪和线都没换，只把投影仪接口的消息挪到选线之后。即使一句话始终成立，当时也可能选不对。'],
};
const verdict = {holds: '表内成立', refuted: '有反例', pending: '仍待核对', vacuous: '没有同真行'};
const choice = {rule: '能保证选对', blocked: '不能保证选对', pending: '尚无法判断'};
let generation = 0, current = null;

function node(tag, text, cls) {
  const el = document.createElement(tag);
  if (text !== undefined) el.textContent = text;
  if (cls) el.className = cls;
  return el;
}
function download(text, name) {
  const url = URL.createObjectURL(new Blob([text], {type: 'application/json'}));
  const link = node('a');
  link.download = name + '.json';
  link.href = url;
  link.click();
  setTimeout(() => URL.revokeObjectURL(url), 30000);
}
function judgment(report, id) {
  if (!report.rows.some(row => row.id === id)) return node('td', '未列');
  if (report.counterexamples.includes(id)) return node('td', '反例', 'bad');
  if (report.unresolved.includes(id)) return node('td', '待核', 'bad');
  if (report.support.includes(id)) return node('td', '同真', 'good');
  return node('td', '未反驳');
}
function readings(claim, row) {
  if (!row) return '未列';
  const flag = value => value === null ? '未知' : value ? '是' : '否';
  const {record, rule} = claim;
  const {columns, actions} = record.bundle.current;
  const terms = rule.columns.map(id => itemLabel(columns, id) + '＝' + flag(row.values[id]));
  terms.push(rule.action === null ? record.meaning + '＝' + flag(row.answer)
    : '能选' + itemLabel(actions, rule.action) + '＝' + flag(row.ok[rule.action]));
  return terms.join('，');
}
function showRows() {
  if (!current?.replay) return;
  const {oldList, original, replay, omitted, added, lost} = current;
  const before = original.record.bundle.current, after = replay.record.bundle.current;
  const selected = $('filter').checked;
  const all = [...after.rows.map(row => row.id), ...lost];
  const ids = selected ? oldList.checkRows : all;
  const rows = $('rows');
  rows.replaceChildren();
  for (const id of ids) {
    const a = before.rows.find(r => r.id === id), b = after.rows.find(r => r.id === id);
    const name = itemLabel(b ? after.rows : before.rows, id);
    const first = node('td');
    if (current.example === 'citations') {
      const [file, label] = name.split(' · ');
      first.append(node('strong', label), node('small', file));
    } else first.textContent = name;
    if (!a || !b) first.append(node('small', a ? '本次删去' : '本次新增'));
    if (a && b && a.label !== b.label) first.append(node('small', '原名为「' + a.label + '」'));
    const details = node('details');
    details.append(node('summary', '查看读数'), node('p', '旧表　' + readings(original, a)),
      node('p', '新表　' + readings(replay, b)));
    first.append(details);
    const tr = node('tr');
    tr.append(first, judgment(original.report, id), judgment(replay.report, id),
      node('td', oldList.checkRows.includes(id) ? '是' : '否'));
    rows.append(tr);
  }
  $('coverage').textContent = selected
    ? '只显示旧清单列出的 ' + ids.length + ' 行。全表判定不变。' +
      (omitted.length ? '当前筛选藏住了 ' + omitted.length + ' 行反例或待核情形。' : '')
    : '新表共 ' + after.rows.length + ' 行，新增 ' + added.length + ' 行，删去 ' + lost.length + ' 行。';
  $('coverage').className = selected && omitted.length ? 'warning' : '';
}
function showResult(r) {
  const why = $('why');
  why.replaceChildren();
  const tell = text => why.append(node('p', text));
  $('verdict').className = r.blockers.length ? 'blocked' : '';
  $('signal').hidden = true;
  if (!r.replay) {
    $('verdict').textContent = '先重新确认原意';
    tell('问题、范围、观察者、释义或原句的用词绑定已经变化。不能按同一行号直接比较。');
    const tab = r.candidate.record.bundle.current;
    tell('新材料　' + tab.question + ' · ' + tab.observer + ' · ' + tab.scope);
    return;
  }
  const {record, report} = r.replay;
  const table = record.bundle.current;
  const count = report.counterexamples.length;
  $('verdict').textContent = count ? '发现 ' + count + ' 行反例'
    : r.disposition === 'holds' && r.blockers.length ? '表内成立，仍需核对' : verdict[r.disposition];
  if (count) tell('原话不能直接沿用。请展开反例的读数，核对条件和结果。');
  if (report.unresolved.length) tell('有 ' + report.unresolved.length + ' 行尚无法判断，请补查原件。');
  if (r.disposition === 'vacuous') tell('没有一行确认条件与结果同时成立。请查原来支持这句话的情形去了哪里。');
  if (r.omitted.length) tell('只核对旧清单会漏掉 ' + r.omitted.length + ' 行反例或待核情形。');
  if (r.pastGaps.length) tell('两版对照都没列出早先的 ' + r.pastGaps.length + ' 行。要先核实删行的理由，不能把它们当作已解决。');
  if (r.leads.length) tell('另有 ' + r.leads.length + ' 行仅见于旧表自述，需取回原件核对。');
  if (r.lost.length) tell('新表少了 ' + r.lost.length + ' 行。先核对是否仍需覆盖这些情形。');
  if (r.hidden.length) {
    tell('做决定时看不到' + r.hidden.map(id => '「' + itemLabel(table.columns, id) + '」').join('、') + '。');
    if (table.actions && r.hidden.length === 1) {
      const {early, late} = orderViews(table, r.hidden[0]);
      $('signal').replaceChildren(node('strong', '所有可选行动一起看'),
        node('div', '先选再收到消息　' + choice[choiceKind(late)]),
        node('div', '先收到消息再选　' + choice[choiceKind(early)]));
      $('signal').hidden = false;
    }
  }
  if (report.support.length) tell('仍有 ' + report.support.length + ' 行条件与结果同真。');
  if (!r.blockers.length) {
    tell('所列情形里未见反例或待核行。采用前请再确认材料来源和行动权限。');
    if (report.support.length < table.rows.length) tell('其余行没有反驳原话。要在具体一行采取行动，还需核对该行条件和结果。');
  }
}
function showGaps(r) {
  $('leads').hidden = !r.leads.length;
  $('clues').replaceChildren();
  for (const {round, version, id, label} of r.leads) {
    const origin = round ? '清单第 ' + round + ' 轮第 ' + version + ' 稿' : '新材料';
    $('clues').append(node('p', label + '（' + id + '） · ' + origin + '的旧表'));
  }
  $('gaps').hidden = !r.pastGaps.length;
  $('gone').replaceChildren();
  if (!r.pastGaps.length) return;
  const {history} = receive(r.reviewText);
  const kinds = {refuted: '当时构成反例', pending: '当时待核', support: '当时同真', other: '当时未反驳'};
  const groups = new Map();
  for (const {round, version, id, label, kind} of r.pastGaps) {
    const key = round + '-' + version;
    if (!groups.has(key)) {
      const line = node('div', undefined, 'line');
      const b = node('button', '取回这份原稿');
      b.onclick = () => {
        if (current === r) download(serializeJson(history[round - 1].versions[version - 1].claim), 'prior-' + key);
      };
      line.append(node('strong', '第 ' + round + ' 轮 · 第 ' + version + ' 稿'), b);
      const block = node('div');
      block.append(line);
      groups.set(key, block);
      $('gone').append(block);
    }
    groups.get(key).append(node('p', label + '（' + id + '） · ' + kinds[kind]));
  }
}
function show(id, r) {
  $('source').textContent = sourceInfo[id]?.[0] ?? '本机文件 · 以所选顺序为准';
  $('sentence').textContent = r.original.record.sentence;
  const old = r.original.record.bundle.current;
  $('question').textContent = old.question;
  $('scope').textContent = old.observer + ' · ' + old.scope;
  $('count').textContent = '旧清单列出 ' + r.oldList.checkRows.length + ' 行';
  $('candidate').hidden = !r.sentenceChanged && !r.contextChanged;
  $('candidate').querySelector('h3').textContent = r.sentenceChanged ? '新材料另写了一句' : '新材料的用词或语境有变化';
  $('other').textContent = r.candidate.record.sentence + '　单独核对新句，' + verdict[r.candidate.report.kind]
    + '。它的结果不能代替原话的判定。';
  $('prior').hidden = !r.reflection;
  $('prior').open = false;
  $('note').replaceChildren();
  if (r.earlierReflections.length) {
    $('note').append(node('p', '以下是最新自述。同稿还保存了 ' + r.earlierReflections.length
      + ' 份旧自述。请在「复核与交接」打开原清单，记下初判后查看「改判经过」。'));
  }
  if (r.reflection) {
    for (const [key, label] of Object.entries({reason: '当时的理由', kept: '仍要保留', next: '打算做的事', reopen: '何时再查'})) {
      const line = node('p');
      line.append(node('strong', label + '　'), document.createTextNode(r.reflection[key]));
      $('note').append(line);
    }
  }
  $('filter').checked = false;
  $('evidence').hidden = !r.replay;
  $('direction').textContent = '“同真”指条件和结果都成立。旧清单记录这些行，原话则须逐行核对。';
  $('export').disabled = !r.replayText;
  $('nextStep').textContent = nextStep(r);
  $('readBrake').hidden = id !== 'brake';
  $('readAudit').hidden = id !== 'citations';
  $('reproduce').hidden = id === 'mine';
  $('provenance').textContent = sourceInfo[id]?.[1] ?? '';
  showResult(r);
  showGaps(r);
  current = r;
  showRows();
  $('pending').hidden = true;
  $('desk').hidden = false;
}

async function read(file) {
  if (file.size > maxBytes) throw new Error('文件大于 1 MiB。');
  return new TextDecoder('utf-8', {fatal: true}).decode(await file.arrayBuffer());
}
async function load(id) {
  // Invalidate the previous export immediately, even if the next read
  // fails or a slower, earlier request finishes after this one.
  const turn = ++generation;
  current = null;
  $('desk').hidden = $('error').hidden = true;
  $('export').disabled = true;
  $('pending').textContent = '正在读取材料…';
  $('pending').hidden = false;
  $('files').hidden = id !== 'mine';
  for (const t of tabs) t.setAttribute('aria-pressed', String(id === t.dataset.case));
  try {
    let pair;
    if (id === 'mine') {
      const [a, b] = [$('issued').files[0], $('evidenceFile').files[0]];
      if (!a || !b) {
        $('pending').textContent = '选好两份文件后会自动复核。';
        return;
      }
      const [reviewText, evidenceText] = await Promise.all([read(a), read(b)]);
      pair = {reviewText, evidenceText};
    } else {
      const response = await fetch(examples.get(id));
      if (!response.ok) throw new Error('材料暂时不可用，请从本地服务打开页面。');
      pair = examplePair(id, await response.text());
    }
    if (turn !== generation) return;
    show(id, {example: id, ...pair, ...prepareUse(pair.reviewText, pair.evidenceText)});
  } catch (e) {
    if (turn !== generation) return;
    current = null;
    $('pending').hidden = true;
    $('error').textContent = '未采用这组材料。' + e.message;
    $('error').hidden = false;
  }
}
for (const tab of tabs) tab.onclick = () => load(tab.dataset.case);
for (const field of ['issued', 'evidenceFile']) $(field).onchange = () => load('mine');
$('filter').onchange = showRows;
$('export').onclick = () => current?.replayText && download(current.replayText, 'recheck');
$('old').onclick = () => current && download(current.reviewText, 'review-list');
$('fresh').onclick = () => current && download(current.evidenceText, 'evidence');
const requested = new URLSearchParams(location.search).get('example');
load(examples.has(requested) || requested === 'mine' ? requested : 'citations');
