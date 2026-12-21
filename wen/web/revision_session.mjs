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

// These are the writer's words about a particular draft. They carry no
// votes and are never used to check the claim or generate the list.
function checkReflection(note) {
  const keys = ['reason', 'kept', 'next', 'reopen'];
  fields(note, keys);
  for (const key of keys) {
    const value = note[key];
    if (typeof value !== 'string' || !/[^\s\p{White_Space}]/u.test(value)
        || /[\uD800-\uDFFF]/u.test(value) || [...value].length > 500) {
      throw new TypeError('自述四项各写 1 至 500 个字。还没想清的地方可以写「未定」。');
    }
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
    const recorded = Object.hasOwn(entry ?? {}, 'reflection');
    fields(entry, recorded ? ['claim', 'hinted', 'reflection'] : ['claim', 'hinted']);
    if (recorded) checkReflection(entry.reflection);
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

function ballot(consent, type, actor) {
  return {type, actor, version: consent.version, seq: consent.latest[actor] + 1};
}

export function change(round, command) {
  const {consent} = review(round);
  if (consent.executed) throw new Error('清单已经生成。请另开一轮复查。');
  const {type, actor, text} = command;
  const versions = round.versions.slice(), events = round.events.slice();
  const v = consent.version;
  if (type === 'hint') versions[v - 1] = {...versions[v - 1], hinted: true};
  else if (type === 'reflect') {
    fields(command, ['type', 'reflection']);
    checkReflection(command.reflection);
    versions[v - 1] = {...versions[v - 1], reflection: {...command.reflection}};
  } else if (type === 'reconsider') {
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
    events.push(ballot(consent, type, actor));
  } else throw new TypeError('没有这项操作。');
  const next = {...round, versions, events};
  review(next);
  return next;
}

// This file remains editable. Consistency checks do not authenticate a reader.
// Recompute the list independently, including on import of an executed round.
export function handoff(rounds, {reserveWithdrawals = false} = {}) {
  if (!Array.isArray(rounds) || !rounds.length) throw new TypeError('交接记录为空。');
  let previous, list, consent;
  let schema = 'wen-review-v1';
  for (const round of rounds) {
    const result = review(round);
    if (round.versions.some(v => Object.hasOwn(v, 'reflection'))) schema = 'wen-review-v2';
    const first = serializeJson(round.versions[0].claim);
    if (previous && first !== previous) throw new Error('接手的原话或材料与上一轮末稿不符。');
    previous = serializeJson(round.versions.at(-1).claim);
    list = result.list;
    consent = result.consent;
  }
  // Check capacity before accepting an edit. The only live seats are in the
  // last unfinished round. These possible withdrawals never enter the file.
  if (reserveWithdrawals && !list && consent.active.length) {
    const last = rounds.at(-1);
    const events = last.events.concat(consent.active.map(actor => ballot(consent, 'withdraw', actor)));
    serializeJson({schema, list, rounds: [...rounds.slice(0, -1), {...last, events}]});
  }
  return serializeJson({schema, list, rounds});
}

export function receive(text) {
  const data = parseJson(text);
  if (data?.schema === 'wen-claim-v1') {
    inspectClaim(text);
    return {text: serializeJson(data), history: []};
  }
  fields(data, ['schema', 'list', 'rounds']);
  if (!['wen-review-v1', 'wen-review-v2'].includes(data.schema)) throw new TypeError('请打开单句文件或交接记录。');
  const {schema, list: expected} = parseJson(handoff(data.rounds));
  if (schema !== data.schema) throw new TypeError('交接文件版本与各稿的自述记录不符。');
  if (expected && data.list) fields(data.list, Object.keys(expected));
  if (expected === null ? data.list !== null : !data.list
    || Object.keys(expected).some(k => JSON.stringify(data.list[k]) !== JSON.stringify(expected[k]))) {
    throw new Error('复核清单与重算结果不符。');
  }
  return {text: serializeJson(data.rounds.at(-1).versions.at(-1).claim), history: data.rounds};
}
