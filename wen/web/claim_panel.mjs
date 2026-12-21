import {verifiedRepair} from './claim_repair.mjs';
import {mountBuilder} from './claim_builder.mjs';
import {comparisonPanel} from './claim_compare.mjs';
import {parseClaim} from './claim_parse.mjs';
import {assessClaim, repairs} from './claim_logic.mjs';
import {bindClaim, meaningWarning} from './claim_trace.mjs';
import {explainClaim} from './claim_words.mjs';
import {resolveClaim, serializeClaim} from './claim_record.mjs';
import {fromQuestion, recordOf, reviseClaim} from './claim_draft.mjs';
import {actionName} from './reading_edits.mjs';

const $ = id => document.getElementById('claim-' + id);
const modes = {if: '只要…就…', onlyIf: '只有…才…', iff: '当且仅当'};
const label = (table, id) => table.columns.find(c => c.id === id).label;

function mapping(table, outcome) {
  return table.actions ? '这里的结果是能选「' + outcome + '」。'
    : '本句约定，答案“是”表示「' + outcome + '」。';
}

// The editor previews the binding, but only an explicit submission changes
// the working pair. A syntax error never leaves a verdict on the new words.
function edit({bundle, draft, apply, editing, button}, fresh = false) {
  editing();
  const table = bundle.current;
  const box = $('editor'), input = $('input'), option = $('action');
  const choosing = !fresh && !!table.actions;
  const warning = meaning => fresh || !draft ? '' :
    meaningWarning({bundle, meaning: draft.meaning}, {bundle, meaning});
  const review = $('review-meaning');
  const reviewed = $('reviewed');
  $('origin').hidden = !fresh;
  $('question').value = '';
  $('title').textContent = fresh ? '从一句话开始' : '写一句判断';
  $('submit').textContent = fresh ? '确认含义，建一张空表' : '确认含义并核对';
  $('about').textContent = fresh ? '将另起两版表。要保存眼前的记录，请先取消并导出。' : table.question + ' · ' + table.observer + ' · ' + table.scope;
  input.value = fresh ? '' : draft?.sentence ?? '';
  $('yes').hidden = fresh || choosing;
  $('option').hidden = !choosing;
  $('outcome').value = !choosing && !draft?.stale ? draft?.meaning ?? '' : '';
  $('tokens').replaceChildren();
  if (!fresh) {
    for (const {label} of table.columns) {
      $('tokens').append(button('「' + label + '」', () => {
        input.setRangeText('「' + label + '」', input.selectionStart, input.selectionEnd, 'end');
        input.focus();
        preview();
      }));
    }
  }
  if (choosing) {
    option.replaceChildren(new Option('请选择', ''));
    for (const a of table.actions) option.add(new Option(actionName(table, a.id), a.id));
    option.value = draft?.stale ? '' : draft?.meaning ?? '';
  }
  function read() {
    if (fresh) return fromQuestion($('question').value, input.value);
    const meaning = choosing ? option.value : $('outcome').value;
    if (choosing && !meaning) throw new Error('请先选定要核对的选项。');
    return {bundle, draft: {sentence: input.value, meaning}};
  }
  function preview() {
    review.hidden = true;
    reviewed.checked = false;
    $('error').textContent = '';
    try {
      const {outcome, conditions, choice} = parseClaim(input.value);
      if (choice && !choosing) {
        $('preview').textContent = '“能选”用于行动表。这里请直接写要核对的结果。';
        return;
      }
      const caution = warning(outcome);
      review.hidden = !caution;
      $('preview').textContent = fresh
        ? '将把 ' + conditions.join('、') + ' 各列一栏，答案“是”表示「' + outcome + '」。读数与答案都留空，先假定没有可见读数。'
        : mapping(table, outcome) + caution;
    } catch {
      $('preview').textContent = '';
    }
  }
  mountBuilder($('builder'), {
    table: fresh ? null : table,
    draft: fresh ? null : draft,
    use(next) {
      input.value = next.sentence;
      if (choosing) option.value = next.meaning;
      else if (!fresh) $('outcome').value = next.meaning;
      preview();
      input.focus();
    },
  });
  input.oninput = preview;
  $('outcome').oninput = preview;
  preview();
  $('cancel').onclick = () => box.close();
  box.querySelector('form').onsubmit = event => {
    event.preventDefault();
    try {
      const next = read();
      resolveClaim(recordOf(next.bundle, next.draft));
      if (warning(next.draft.meaning) && !reviewed.checked) {
        throw new Error('请先确认旧答案在新释义下仍然适用，或另起一张表。');
      }
      apply(next.bundle, next.draft);
      box.close();
    } catch (error) {
      $('error').textContent = error.message;
      if (Number.isInteger(error.start)) {
        input.focus();
        input.setSelectionRange(error.start, error.end);
      }
    }
  };
  box.showModal();
  (fresh ? $('question') : input).focus();
}

export function renderClaim(ui) {
  const {bundle, draft, apply, button, el, download} = ui;
  const table = bundle.current;
  const tools = $('tools'), result = $('result');
  $('start').onclick = () => edit(ui, true);
  $('save').hidden = true;
  $('save').onclick = null;
  $('line').textContent = draft?.sentence ?? '这句判断经得起哪一行？';
  $('meaning').textContent = '';
  $('contrast').textContent = '';
  $('compare').replaceChildren();
  tools.replaceChildren(button(draft?.stale ? '重新核对含义' : draft ? '改写这句' : '用现表写一句', () => edit(ui), 'primary'));
  result.replaceChildren();
  if (!draft) {
    result.append(el('p', '', '“只要”问条件够不够。“只有”问条件缺不缺得了。用现表的列名写一句，或带着自己的原问新建一张表。'));
    return;
  }
  let rule, record;
  try {
    record = recordOf(bundle, draft);
    rule = resolveClaim(record);
  } catch (error) {
    result.append(el('p', 'pending', error.message));
    return;
  }
  const report = assessClaim(table, rule);
  const {outcome} = parseClaim(draft.sentence);
  const words = explainClaim(table, rule, outcome, report);
  $('meaning').textContent = mapping(table, outcome) + words.reading;
  $('contrast').textContent = words.contrast;
  $('compare').append(comparisonPanel(ui, rule, modes));
  for (const [mode, name] of Object.entries(modes)) {
    if (mode !== rule.mode) tools.append(button('换成“' + name + '”', () => apply(bundle, reviseClaim(draft, mode))));
  }
  const status = report.kind === 'refuted' ? 'wrong' : report.kind === 'holds' ? 'correct' : 'pending';
  result.append(el('h3', status, words.verdict));
  function detail({id, text}) {
    const row = table.rows.find(r => r.id === id);
    const missing = rule.columns.find(k => row.values[k] === null);
    const focus = !report.unresolved.includes(id) ? 'row-' + id
      : missing && !rule.columns.some(k => row.values[k] === false) ? 'signal-' + id + '-' + missing
      : rule.action === null ? 'answer-' + id : 'ok-' + id + '-' + rule.action;
    return button(text, () => document.getElementById(focus).focus(), 'link');
  }
  for (const item of words.details.slice(0, 3)) result.append(detail(item));
  if (words.details.length > 3) {
    const more = el('details', '', el('summary', '', '再看 ' + (words.details.length - 3) + ' 行'));
    for (const item of words.details.slice(3)) more.append(detail(item));
    result.append(more);
  }
  const hidden = rule.columns.filter(id => !table.visible.includes(id));
  if (hidden.length) result.append(el('p', 'pending', '当时看不见 ' + hidden.map(id => label(table, id)).join('、') + '。做决定前，能从别的消息得知吗？'));
  const fixes = repairs(table, rule);
  if (fixes.length) {
    const options = el('div', 'choices');
    for (const ids of fixes) {
      const proposed = verifiedRepair(record, rule, ids);
      if (!proposed) continue;
      const unseen = ids.some(id => !table.visible.includes(id));
      options.append(button('加上 ' + ids.map(id => label(table, id)).join('、') + (unseen ? '（有不可见项）' : ''),
        () => apply(bundle, proposed)));
      if (options.childElementCount === 6) break;
    }
    if (options.childElementCount) {
      result.append(el('p', '', '加上条件能避开表里的反例。这样改还合你的原意吗？'), options);
      if (options.childElementCount < fixes.length) result.append(el('small', '', '这里只列出部分能用列名写清楚的改法。'));
    } else result.append(el('p', '', '有可补的条件，但列名无法唯一写入这句话。请先检查列名。'));
  }
  $('save').hidden = false;
  $('save').onclick = () => download(serializeClaim(record), 'claim.json');
  const how = el('details', '', el('summary', '', '怎样复算这句话？'));
  how.append(el('p', '', '导出后可在这里重新打开，或在仓库根目录运行。表格里的未知保留为未知。'),
    el('pre', '', 'node --no-maglev wen/bridges/replay_claim.mjs --input-json claim.json'));
  async function attachProof() {
    const generated = await bindClaim(record, rule);
    if (generated.counterexamples.join(',') !== report.counterexamples.join(',')) {
      throw new Error('《文》与表格给出的反例不同，已停止导出源码。');
    }
    how.append(button('下载逐行证明源码（尚未过核）', () => download(generated.source, 'claim.wenz', 'text/plain')));
    const {inputs, direction, result: target, statements, projection} = generated.trace;
    const path = el('details', '', el('summary', '', '原句的哪一处交给了哪一行？'));
    const arrow = {if: '条件推出结果', onlyIf: '结果推出条件', iff: '条件和结果互相推出'};
    path.append(el('p', '', `「${direction.text}」表示${arrow[projection.mode]}。`));
    for (const {text, id} of inputs) path.append(el('p', '', `「${text}」取自 ${id} 列`));
    path.append(el('p', '', `「${target.text}」取自 ${target.action ? '行动 ' + target.action : '答案栏'}。`));
    for (const [i, item] of statements.entries()) {
      const {conditions, outcome} = projection.rows[i];
      const flag = value => value ? '是' : '否';
      path.append(el('p', '', `${table.rows[i].label}（${item.id}） · 条件 ${conditions.map(flag).join('、')}，结果 ${flag(outcome)}。`
        + `${item.item} 在第 ${item.statementLine} 行写下${item.refuted ? '原命题的否定' : '原命题'}，证明在第 ${item.proofLine} 行。`));
    }
    how.append(path, el('p', '', '请一并保存单句和证明。原稿摘要用于配对，两个核复查表内的布尔关系。中文含义和表外事实仍由人核对。编好 wen_m0 后可运行'),
      el('pre', '', 'node --no-maglev wen/bridges/replay_claim.mjs --input-json claim.json --check-wenz claim.wenz --lean --wen'));
  }
  attachProof().catch(error => {
    how.append(el('p', 'pending', '暂不能生成逐行证明。' + error.message));
  });
  result.append(how);
}
