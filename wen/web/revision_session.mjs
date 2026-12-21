// A round is one reader's local exercise. Imported rounds stay as history.
// No votes, hints or answers are carried into the next reader's decision.
import {inspectClaim} from './revision_claims.mjs';
import {replayConsent} from './revision_consent.mjs';
import {parseJson, serializeJson} from './reading.mjs';

export const decisions = ['接受', '怀疑', '还不确定'];

function fields(obj, names) {
  if (!obj || typeof obj !== 'object' || Array.isArray(obj)
    || Object.keys(obj).length !== names.length || names.some(k => !Object.hasOwn(obj, k))) {
    throw new TypeError('请核对交接记录的字段。');
  }
}

function version(text) {
  inspectClaim(text);
  return {claim: parseJson(text), hinted: false};
}

export function begin(text, decision, action, quorum) {
  const round = {first: {decision, action}, versions: [version(text)],
    events: [{type: 'propose', version: 1, quorum}]};
  review(round);
  return round;
}

export function review(round) {
  fields(round, ['first', 'versions', 'events']);
  const {first, versions, events} = round;
  fields(first, ['decision', 'action']);
  if (!decisions.includes(first.decision) || typeof first.action !== 'string'
      || !first.action.trim() || first.action.length > 500) throw new TypeError('请记下初判和原本打算做的事。');
  const consent = replayConsent(events);
  if (!Array.isArray(versions) || versions.length !== consent.version) {
    throw new TypeError('原话与表态的版本数不符。');
  }
  const claims = versions.map(entry => {
    fields(entry, ['claim', 'hinted']);
    if (typeof entry.hinted !== 'boolean') throw new TypeError('请核对提示记录。');
    return inspectClaim(serializeJson(entry.claim));
  });
  const current = claims.at(-1);
  const {record, report} = current;
  // This is a rule of this exercise only. Never issue a list on vacuity,
  // an unresolved implication, or a counterexample, even with all votes.
  const supported = report.kind === 'holds';
  if (consent.executed && !supported) throw new Error('现表不足以支持清单中的原话。');
  const list = consent.executed ? {
    version: consent.version, actors: consent.executed.actors,
    question: record.bundle.current.question, scope: record.bundle.current.scope,
    sentence: record.sentence, checkRows: report.support,
  } : null;
  return {claims, current, consent, list, ready: supported && consent.ready};
}

export function change(round, command) {
  const {consent} = review(round);
  if (consent.executed) throw new Error('清单已经生成。请另开一轮复查。');
  const {type, actor, text} = command;
  const versions = round.versions.slice(), events = round.events.slice();
  const v = consent.version;
  if (type === 'hint') versions[v - 1] = {...versions[v - 1], hinted: true};
  else if (type === 'reconsider') {
    versions.push(version(text));
    events.push({type, version: v + 1});
  } else if (type === 'redeliver') {
    const old = events.findLast(e => e.type === 'endorse' && e.actor === actor);
    if (!old || (old.version === v && old.seq === consent.latest[actor])) {
      throw new Error('没有已失效的同意可以重送。');
    }
    events.push({...old}); // Redelivery keeps both the original version and sequence.
  } else if (type === 'execute') events.push({type, version: v});
  else if (type === 'endorse' || type === 'withdraw') {
    events.push({type, actor, version: v, seq: consent.latest[actor] + 1});
  } else throw new TypeError('没有这项操作。');
  const next = {...round, versions, events};
  review(next);
  return next;
}

// This file remains editable. Consistency checks do not authenticate a reader.
// Recompute the list independently, including on import of an executed round.
export function handoff(rounds) {
  if (!Array.isArray(rounds) || !rounds.length) throw new TypeError('交接记录为空。');
  let previous, list;
  for (const round of rounds) {
    const result = review(round);
    const first = serializeJson(round.versions[0].claim);
    if (previous && first !== previous) throw new Error('接手的原话或材料与上一轮末稿不符。');
    previous = serializeJson(round.versions.at(-1).claim);
    list = result.list;
  }
  return serializeJson({schema: 'wen-review-v1', list, rounds});
}

export function receive(text) {
  const data = parseJson(text);
  if (data?.schema === 'wen-claim-v1') {
    inspectClaim(text);
    return {text: serializeJson(data), history: []};
  }
  fields(data, ['schema', 'list', 'rounds']);
  if (data.schema !== 'wen-review-v1') throw new TypeError('请打开单句文件或交接记录。');
  const expected = parseJson(handoff(data.rounds)).list;
  if (expected && data.list) fields(data.list, Object.keys(expected));
  if (expected === null ? data.list !== null : !data.list
    || Object.keys(expected).some(k => JSON.stringify(data.list[k]) !== JSON.stringify(expected[k]))) {
    throw new Error('复核清单与重算结果不符。');
  }
  return {text: serializeJson(data.rounds.at(-1).versions.at(-1).claim), history: data.rounds};
}
