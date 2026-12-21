import {el, save} from './page_elements.mjs';
import {compareClaims, reviseClaim} from './revision_claims.mjs';
import {explainClaim} from './claim_words.mjs';
import {review} from './revision_session.mjs';
import {inquiryNote, inquirySummary} from './inquiry_view.mjs';
import {serializeJson} from './reading.mjs';

const kind = {holds: '表内成立', pending: '待核', refuted: '有反例', vacuous: '没有同真行'};
const topics = {reason: '判断的根据', kept: '要保住的事', next: '下一步', reopen: '什么会让判断改变'};
export const keys = Object.keys(topics);

function readingOf(title, table, rule, outcome, report) {
  const words = explainClaim(table, rule, outcome, report);
  const block = el('div', el('strong', title + ' · ' + kind[report.kind]));
  if (report.kind !== 'holds') block.className = 'concern';
  if (!report.counterexamples.length) block.append(el('p', words.verdict));
  // If there is a counterexample, show it before any earlier unknown row.
  const first = report.counterexamples[0] ?? report.unresolved[0];
  if (first) block.append(el('p', words.details.find(d => d.id === first).text + ' [' + first + ']'));
  const hidden = table.columns.filter(c => rule.columns.includes(c.id) && !table.visible.includes(c.id));
  if (hidden.length) block.append(el('p', '当时看不见' + hidden.map(c => '「' + c.label + '」').join('、') + '。'));
  return block;
}

// Only try the literal text the reader selected, under that draft's binding.
// The original votes and the list are never evidence for this new sentence.
function checkNext(sentence, original, {current, offer}) {
  const result = el('div');
  result.className = 'recheck';
  let text;
  try {
    text = reviseClaim(original, sentence);
  } catch (error) {
    result.append(el('p', '保留原文，未作判定。请用原稿的条件和结果写一句可核对的话。' + error.message));
    return result;
  }
  const {before, after, beforeOnCurrent, factsChanged, visibilityChanged} = compareClaims(text, current);
  const {rule, record, report} = before;
  result.append(readingOf('写下时', record.bundle.current, rule, record.meaning, report));
  if (beforeOnCurrent) {
    const table = after.record.bundle.current;
    if (factsChanged || visibilityChanged) {
      result.append(readingOf('当前已保存稿', table, rule, record.meaning, beforeOnCurrent));
    } else {
      result.append(el('p', '当前已保存稿 · ' + kind[beforeOnCurrent.kind] + '。两稿的材料和可见条件相同。'));
    }
    const ids = new Set(table.rows.map(r => r.id));
    for (const [label, rows] of [['旧反例', report.counterexamples], ['旧待核项', report.unresolved]]) {
      const absent = rows.filter(id => !ids.has(id));
      if (!absent.length) continue;
      const warning = el('p', '现表缺少' + label + '的行号 ' + absent.join('、') + '。请查明是改名、漏记，还是情形已有变化。');
      warning.className = 'warning';
      result.append(warning);
    }
    if (offer && sentence.trim() !== after.record.sentence.trim()) {
      const draft = el('button', '放入编辑框，暂不保存');
      draft.className = 'own';
      draft.onclick = () => offer(sentence);
      result.append(draft);
    }
  } else {
    result.append(el('p', '语境、条件或结果有变，未把旧句套到当前稿。'));
  }
  const download = el('button', '另存这句话和当时的材料');
  download.className = 'link';
  download.onclick = () => save(text, 'review-next.json');
  result.append(el('p', '试算不改稿、不表态。单句文件不含暂缓、表态和历稿。同一事项交接请用「导出记录」。'), download);
  return result;
}

function reflectionNote(note, version, edition, original, comparison) {
  const details = el('details');
  details.className = 'reflection';
  details.append(el('summary', '稿 ' + version + ' · ' + edition));
  const list = el('dl');
  for (const key of keys) list.append(el('dt', topics[key]), el('dd', note[key]));
  const check = el('button', '复核「下一步」这句话');
  check.className = 'link';
  const output = el('div');
  output.setAttribute('aria-live', 'polite');
  check.onclick = () => output.replaceChildren(checkNext(note.next, original, comparison));
  details.append(list, check, output);
  return details;
}

export function showTrail(target, rounds, comparison) {
  target.replaceChildren();
  const current = rounds.length - 1;
  rounds.forEach((r, i) => {
    const {claims, list, consent} = review(r);
    const details = el('details');
    details.open = i === current;
    const notes = r.versions.reduce((count, v) =>
      count + (v.reflection ? 1 + (v.earlierReflections?.length ?? 0) : 0), 0);
    details.append(el('summary', '第 ' + (i + 1) + ' 轮 · ' + claims.length + ' 稿 · ' +
      (list ? '已生成清单' : '未执行') + (notes ? ' · ' + notes + ' 份自述' : '')));
    details.append(el('p', '初判为「' + r.first.decision + '」。原定行动为「' + r.first.action + '」。'));
    if (r.first.inquiry) {
      const note = inquiryNote(r.first, claims[0].record.bundle.current);
      if (comparison.separate || i !== current || claims.length > 1) {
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
      const b = el('button', '另存单句');
      b.onclick = () => save(text, 'claim-' + (i + 1) + '-' + (j + 1) + '.json');
      b.className = 'link';
      line.append(b);
      details.append(line);
      if (j) {
        const diff = compareClaims(serializeJson(r.versions[j - 1].claim), text);
        const changes = [diff.sentenceChanged && '原话', diff.contextChanged && '语境',
          diff.factsChanged && '现表材料', diff.visibilityChanged && '可见条件', diff.priorChanged && '所附旧表'].filter(Boolean);
        const old = diff.beforeOnCurrent ? '前句在新表中' + kind[diff.beforeOnCurrent.kind] + '。'
          : '语境或用词改变，不能沿用前一句的解释。';
        details.append(el('p', (changes.length ? changes.join('、') + '有变化。' : '原话、语境与两表未变。') + old));
      }
      if (reflection) {
        const earlier = r.versions[j].earlierReflections ?? [];
        earlier.forEach((note, k) => details.append(reflectionNote(note, j + 1, '本稿留存自述第 ' + (k + 1) + ' 份', text, comparison)));
        const latest = earlier.length ? '最新自述（本稿留存第 ' + (earlier.length + 1) + ' 份）' : '本轮读者的自述（本稿仅留这一份）';
        details.append(reflectionNote(reflection, j + 1, latest, text, comparison));
      }
    });
    const inherited = r.events[0].paused;
    if (inherited) details.append(el('p', '接手时仍在暂缓的席位为' + inherited.join('、') + '。'
      + (i === 0 ? '本包未记原暂缓时的自述次数。' : '')));
    const steps = r.events.slice(1).map((e, index) => {
      if (e.type === 'pause') {
        const note = !Object.hasOwn(e, 'reflectionCount') ? '当时自述次数未知'
          : e.reflectionCount === 0 ? '当时本稿尚无已保存自述' : '当时最新为本稿留存自述第 ' + e.reflectionCount + ' 份';
        return '稿 ' + e.version + ' ' + e.actor + '暂缓生成（' + note + '）';
      }
      if (e.type === 'resume') return '稿 ' + e.version + ' ' + e.actor + '解除暂缓';
      if (e.type === 'execute') return '生成清单';
      if (e.type === 'reconsider') return '改至稿 ' + e.version;
      const late = consent.ignored.has(index + 1);
      return '稿 ' + e.version + ' ' + e.actor + (e.type === 'withdraw' ? '撤回' : '同意')
        + ' #' + e.seq + (late ? '（旧消息未计）' : '');
    });
    if (steps.length) details.append(el('p', steps.join(' → ')));
    if (consent.paused.length) details.append(el('p', '交出时仍在等' + consent.paused.join('、') + '解除暂缓。'));
    details.append(el('p', '末稿计入的同意为' + (consent.active.join('、') || '零席') + '。'));
    target.prepend(details);
  });
}
