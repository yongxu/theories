import {parseClaim, formatClaim} from './claim_parse.mjs';
import {resolveClaim} from './claim_record.mjs';
import {schema} from './reading.mjs';

// A sentence supplies the vocabulary, never the observations or the answers.
export function fromQuestion(question, sentence) {
  if (typeof question !== 'string' || !question.trim() || [...question].length > 500) {
    throw new Error('请用 1 到 500 字写下原问。');
  }
  const {conditions, outcome} = parseClaim(sentence);
  const columns = conditions.map((label, i) => ({id: 'c' + (i + 1), label}));
  const current = {
    question, observer: '谁来判断尚未说明', scope: '时刻和前提待补',
    columns, visible: [], rows: [{
      id: 'r1', label: '第一种情形', values: Object.fromEntries(columns.map(c => [c.id, null])), answer: null,
    }],
  };
  return {bundle: {schema, before: structuredClone(current), current}, draft: {sentence, meaning: outcome}};
}

export function recordOf(bundle, draft) {
  if (!draft || draft.stale) throw new Error('问句、范围或用词已变。请重新核对结果指什么。');
  const {sentence, meaning} = draft;
  return {schema: 'wen-claim-v1', bundle, sentence, meaning};
}

// A renamed signal can later acquire its old label under a new ID. After
// losing a binding, always ask the writer before using the sentence again.
export function carryDraft(bundle, next, draft) {
  if (!draft || draft.stale) return draft;
  const stale = {...draft, stale: true};
  if (['question', 'observer', 'scope'].some(k => bundle.current[k] !== next.current[k])) return stale;
  try {
    const a = resolveClaim(recordOf(bundle, draft)), b = resolveClaim(recordOf(next, draft));
    if (a.action !== b.action || a.columns.some((c, i) => b.columns[i] !== c)) return stale;
    return draft;
  } catch {
    return stale;
  }
}

export function sampleClaim(id) {
  switch (id) {
    case 'access': return {sentence: '只要「西门开」，就「推车能进店」。', meaning: '推车能进店'};
    case 'pickup': return {sentence: '只要「码有效」，就「现在能取件」。', meaning: '现在能取件'};
    case 'rehearsal': return {sentence: '只要「早上能排练」，就能选「中午」。', meaning: 'noon'};
    default: return null;
  }
}

export function reviseClaim(draft, mode, add = []) {
  const original = parseClaim(draft.sentence);
  const conditions = [...original.conditions, ...add];
  return {sentence: formatClaim({...original, mode, conditions}), meaning: draft.meaning};
}
