import {compareClaims} from './revision_claims.mjs';
import {review} from './revision_session.mjs';
import {inquiryNote, inquirySummary} from './inquiry_view.mjs';
import {serializeJson} from './reading.mjs';

const kind = {holds: '表内成立', pending: '待核', refuted: '有反例', vacuous: '没有同真行'};
const topics = {reason: '判断的根据', kept: '要保住的事', next: '下一步', reopen: '什么会让判断改变'};
export const keys = Object.keys(topics);

function el(tag, value) {
  const node = document.createElement(tag);
  if (value !== undefined) node.textContent = value;
  return node;
}

function reflectionNote(note, version, edition) {
  const details = el('details');
  details.className = 'reflection';
  details.append(el('summary', '稿 ' + version + ' · ' + edition));
  const list = el('dl');
  for (const key of keys) list.append(el('dt', topics[key]), el('dd', note[key]));
  details.append(list);
  return details;
}

export function showTrail(target, rounds, saveClaim) {
  target.replaceChildren();
  const current = rounds.length - 1;
  rounds.forEach((r, i) => {
    const {claims, list, consent} = review(r);
    const details = el('details');
    details.open = i === current;
    details.append(el('summary', '第 ' + (i + 1) + ' 轮 · ' + claims.length + ' 稿 · ' +
      (list ? '已生成清单' : '未执行')));
    details.append(el('p', '初判为「' + r.first.decision + '」。原定行动为「' + r.first.action + '」。'));
    if (r.first.inquiry) {
      const note = inquiryNote(r.first, claims[0].record.bundle.current);
      if (i !== current || claims.length > 1) {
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
      b.onclick = () => saveClaim(text, 'claim-' + (i + 1) + '-' + (j + 1));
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
        earlier.forEach((note, k) => details.append(reflectionNote(note, j + 1, '自述第 ' + (k + 1) + ' 次保存')));
        details.append(reflectionNote(reflection, j + 1, earlier.length ? '最新自述' : '本轮读者的自述'));
      }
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
    target.prepend(details);
  });
}
