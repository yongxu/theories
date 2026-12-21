import {el, grid, save} from './page_elements.mjs';
import {parseClaimRecord, serializeClaim} from './claim_record.mjs';
import {schema, maxBytes} from './reading.mjs';
import {itemLabel} from './reading_edits.mjs';
import {quote} from './inquiry_note.mjs';
import {libraryClaim} from './inquiry_plan.mjs';
import {audioClaim} from './method_example.mjs';
import {discover, suppose} from './reason_discovery.mjs';
import {support} from './reason_evidence.mjs';
import {sayInput} from './reason_words.mjs';
import {truth, labels, finding, skipped, examples, compare, rewrites, note} from './reason_note.mjs';

const $ = id => document.getElementById(id);
let source, target, sampleSource, stage, generation = 0;
const budget = () => Number($('budget').value);
const stages = [...$('stages').children];
const descriptions = [
  '前四次，两轨要么都有声，要么都无声。只看一轨就能解释这四次。',
  '再试四次，让两轨的读数不同。三项读数的八种组合都见过了。',
  '第九次的结果变了。当时还没记总音量。',
  '给九次补上同一项读数。前八次总音量打开，第九次关闭。',
  '第十次，两轨有声，选备用轨，总音量关闭。例中约定没有听见采访声。这一例是看过前九次后特意构造的。',
];

function records(key, claim, sample) {
  const t = claim.bundle.current;
  $(key + '-caption').textContent = (key === 'source' ? '原表' : '新表') +
    (sample ? '示例' : '导入') + ' · ' + t.rows.length + ' 条　' + claim.sentence;
  const scroll = el('div', grid(['情形', ...labels(t), '结果'], t.rows.map(row =>
    [itemLabel(t.rows, row.id), ...t.columns.map(c => truth(row.values[c.id])), truth(row.answer)])));
  scroll.className = 'scroll';
  scroll.tabIndex = 0;
  $(key + '-table').replaceChildren(el('p', t.observer + '　' + t.scope), el('p', t.question), scroll);
}

// Only the built-in recording table has the convention that the other
// track is selected when “选中主轨” is false. Never impose it on a file.
function phrase(t, index, mask) {
  const read = j => Boolean(index & (1 << j));
  if (stage === null) return labels(t).flatMap((name,j) =>
    mask & (1 << j) ? [quote(name) + (read(j) ? '成立' : '不成立')] : []).join('，');
  const parts = [];
  if ((mask & 5) === 5 && read(0) === read(2)) parts.push(read(0) ? '两轨都有声' : '两轨都无声');
  else {
    if (mask & 1) parts.push(read(0) ? '主轨有声' : '主轨无声');
    if (mask & 4) parts.push(read(2) ? '备用轨有声' : '备用轨无声');
  }
  if (mask & 2) parts.push(read(1) ? '选主轨' : '选备用轨');
  if (mask & 8) parts.push(read(3) ? '总音量打开' : '总音量关闭');
  return parts.join('，');
}

function split(t, r) {
  const {probe} = r;
  $('trial').replaceChildren();
  $('fork').hidden = !probe;
  $('lead').replaceChildren(finding(t,r));
  if (!probe) return;
  $('lead').replaceChildren(el('small', '试这一件 · 完整记录还没给出答案'),
    phrase(t, probe.index, 2 ** r.n - 1) + (stage === null ? '。结果会怎样？' : '。能听见采访声吗？'));
  for (const key of ['yes', 'no']) {
    const answer = key === 'yes';
    const example = r.fits.find(f => f.bits === probe[key + 'Bits']);
    $(key + '-count').textContent = '答' + truth(answer) + '的有 ' + probe[key + 'Count'] + ' 种';
    const mask = support(r.n, example.bits, probe.index);
    const why = mask ? '只要' + phrase(t,probe.index,mask) + '，就答' : '始终答';
    $(key + '-reason').textContent = '第 ' + (r.fits.indexOf(example) + 1) + ' 种认为，' + why + truth(answer) + '。';
    $(key).setAttribute('aria-pressed', 'false');
    $(key).onclick = () => {
      const trial = suppose(r, answer);
      for (const k of ['yes','no']) $(k).setAttribute('aria-pressed', String(k === key));
      $('trial').replaceChildren(el('strong', '假如答' + truth(answer) + '，还剩 ' + trial.fits.length +
        ' 种，其中最短 ' + trial.shortest.length + ' 种。'), el('p', (trial.probe ? '再问一件。' : '') +
        finding(t,trial)), el('small', '这里只走一步。试答不会写进记录或下载的正文。'));
    };
  }
}

function challenge(t, r) {
  $('challenge').hidden = !r.unanimous.length;
  $('retract').replaceChildren();
  if (!r.unanimous.length) return;
  $('unison').textContent = '它们会不会一起错？还有 ' + r.unanimous.length + ' 处待核对，每处都没有分歧';
  const select = $('check');
  select.replaceChildren(...r.unanimous.map(({index}) => el('option', sayInput(r.ids, index, labels(t)))));
  select.onchange = () => {
    const {index,prediction} = r.unanimous[select.selectedIndex];
    $('prediction').textContent = '在这个组合上，限内的 ' + r.fits.length + ' 种解释都答' + truth(prediction) +
      '。' + sayInput(r.ids,index,labels(t)) + '。';
    $('opposite').textContent = '假如却答' + truth(!prediction);
    $('retract').replaceChildren();
    $('opposite').onclick = () => {
      const test = suppose(r, !prediction, index);
      $('retract').textContent = '只作试想。这一答会让限内解释剩下 ' + test.fits.length +
        ' 种。不限长度仍有 ' + test.unrestricted + ' 种答法。请查读数和结果，也要回头检查限定的写法是否太窄。';
    };
  };
  select.onchange();
}

function render() {
  generation++;
  $('error').replaceChildren();
  const t = target.bundle.current, s = source.bundle.current;
  const r = discover(t,budget());
  $('intro').textContent = stage === null ? '只看新表的真假记录。另把原表整套判断换到这里，逐格查一遍。' :
    '扬声器从两轨中选一路。只给几次试播的读数和结果，不给旧问法，看看下一次值得试什么。';
  $('stages').hidden = stage === null;
  stages.forEach((b,i) => b.setAttribute('aria-pressed', String(i === stage)));
  $('meaning').textContent = '要判明的事　' + target.meaning;
  const context = (stage === null ? '新表来自导入。' + quote(t.scope) : '试播示例。' + descriptions[stage]) +
    (r.ignored.length ? ' 以下统计只用完整行。' : '');
  $('context').textContent = context;
  $('omitted').textContent = skipped(t,r);
  $('totals').replaceChildren(...(r.kind === 'empty' ? [el('span','没有完整行，暂停计数')] :
    [el('span', el('strong',r.unrestricted),'种答法'),
     el('span', el('strong',r.fits.length),'种在限内'),
     el('span', el('strong',r.shortest.length),'种最短')]));
  const link = $('trace-link');
  link.hidden = !r.conflict || r.n > 3 || r.ignored.length > 0;
  link.querySelector('a').href = stage === 2 ? './trace.html#studio' : './trace.html';
  link.querySelector('small').textContent = stage === 2 ? '　先不补查总音量。' : '　请先下载新单句，再到新页打开它。';
  split(t,r);
  challenge(t,r);
  $('reveal').hidden = stage === null || stage === 4;
  $('advance').textContent = ['再看四次','看第九次','补查总音量','看第十次记录'][stage] || '';
  $('caveat').textContent = stage === 3 ? '第十次由人看过前九次后设计。' : '';
  $('list').hidden = !r.fits.length;
  $('list-label').textContent = '展开' + (r.fits.length > 12 ? '前 12' : '这 ' + r.fits.length) + ' 种解释，逐句核对';
  $('forms').replaceChildren(...examples(t,r).map(line => el('li',line)));
  $('comparison').textContent = (sampleSource ? '取书示例' : '导入原表') + '里问' + quote(source.meaning) +
    '，新表问' + quote(target.meaning) + '。只找每一列都对应到不同列、其余列固定的接法。词义是否相通，留给你核对。';
  const {lines,part} = compare(s,t,r);
  $('part').replaceChildren(...lines.map(line => el('div',line)));
  $('naming').hidden = !part && !$('name').value.trim();
  $('name').oninput = () => {
    const [intro,...other] = rewrites(t,r,part,$('name').value);
    $('rewrites').replaceChildren(...(intro ? [el('p',intro), ...other.map(line => el('div',line))] : []));
  };
  $('name').oninput();
  records('source', source, sampleSource);
  records('target', target, stage !== null);
  $('note').onclick = () => save(note(source,target,r.budget,$('name').value,
    context + (sampleSource ? ' 原表是取书示例。' : ' 原表来自导入。')), 'reason.txt');
}

function selectStage(i) {
  stage = i;
  target = audioClaim(stage);
  render();
}
function reset() {
  for (const field of document.querySelectorAll('details')) field.open = false;
  source = libraryClaim();
  sampleSource = true;
  $('name').value = '';
  $('budget').value = '6';
  selectStage(3);
}
const canReplace = () => !$('name').value.trim() || window.confirm('这会清空填写的名字。需要保留时请先下载正文。继续吗？');
$('reset').onclick = () => { if (canReplace()) reset(); };
$('budget').onchange = render;
$('advance').onclick = () => selectStage(stage + 1);
stages.forEach((b,i) => b.onclick = () => selectStage(i));
for (const key of ['source','target']) {
  const input = $(key + '-file');
  $('import-' + key).onclick = () => input.click();
  $('save-' + key).onclick = () => save(serializeClaim(key === 'source' ? source : target), key + '.json');
  input.onchange = async () => {
    const file = input.files[0];
    input.value = '';
    if (!file) return;
    const job = ++generation;
    try {
      if (file.size > maxBytes) throw new Error('文件不能超过 1 MiB。');
      const text = new TextDecoder('utf-8', {fatal:true}).decode(await file.arrayBuffer());
      if (generation !== job) return;
      const next = parseClaimRecord(text);
      if (next.bundle.schema !== schema) throw new Error('请用含真假表的单句。');
      if (next.bundle.current.columns.length > 4) throw new Error('现表超过四列。请自行决定能否另取较少的条件。');
      if (!canReplace()) return;
      if (key === 'source') { source = next; sampleSource = false; }
      else { target = next; stage = null; }
      $('name').value = '';
      render();
    } catch (error) {
      if (job === generation) $('error').textContent = error.message;
    }
  };
}
reset();
