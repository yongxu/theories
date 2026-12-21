// A round is one reader's local exercise. Imported rounds stay as history.
// Open pauses carry over. Votes, hints and answers do not.
import {inspectClaim, reviewScope} from './revision_claims.mjs';
import {replayConsent, seats} from './revision_consent.mjs';
import {parseJson, serializeJson} from './reading.mjs';

export const decisions = ['接受', '怀疑', '还不确定'];

function fields(obj, names) {
  if (!obj || typeof obj !== 'object' || Array.isArray(obj)
    || Object.keys(obj).length !== names.length || names.some(k => !Object.hasOwn(obj, k))) {
    throw new TypeError('请核对交接记录的字段。');
  }
}

function validNote(value) {
  return typeof value === 'string' && /[^\s\p{White_Space}]/u.test(value)
    && !/[\uD800-\uDFFF]/u.test(value) && [...value].length <= 500;
}

// These are the writer's words about a particular draft. They carry no
// votes and are never used to check the claim or generate the list.
const reflectionKeys = ['reason', 'kept', 'next', 'reopen'];

function sameReflection(a, b) {
  return reflectionKeys.every(key => a[key] === b[key]);
}

function reflectionCount(draft) {
  return draft.reflection ? 1 + (draft.earlierReflections?.length ?? 0) : 0;
}

function checkReflection(note) {
  fields(note, reflectionKeys);
  if (!reflectionKeys.every(key => validNote(note[key]))) {
    throw new TypeError('自述四项各写 1 至 500 个字。还没想清的地方可以写「未定」。');
  }
}

function checkDraft(entry) {
  const recorded = Object.hasOwn(entry ?? {}, 'reflection');
  const revised = Object.hasOwn(entry ?? {}, 'earlierReflections');
  fields(entry, revised ? ['claim', 'hinted', 'reflection', 'earlierReflections']
    : recorded ? ['claim', 'hinted', 'reflection'] : ['claim', 'hinted']);
  if (recorded) checkReflection(entry.reflection);
  if (revised) {
    const earlier = entry.earlierReflections;
    if (!Array.isArray(earlier) || !earlier.length) throw new TypeError('请核对本稿的旧自述。');
    // A return to an earlier answer is a change. Resaving the same one isn't.
    let next = entry.reflection;
    for (let i = earlier.length - 1; i >= 0; i--) {
      checkReflection(earlier[i]);
      if (sameReflection(earlier[i], next)) throw new TypeError('同稿相邻的自述应有改动。');
      next = earlier[i];
    }
  }
  if (typeof entry.hinted !== 'boolean') throw new TypeError('请核对提示记录。');
  return inspectClaim(serializeJson(entry.claim));
}

// Opening a row refers to the first draft's current table, even when
// later revisions drop the row. A null response leaves the judgment unknown.
function checkInquiry(inquiry, table) {
  fields(inquiry, ['opened', 'response']);
  const {opened, response} = inquiry;
  if (!Array.isArray(opened)) throw new TypeError('请核对自查打开的行号列表。');
  const remaining = new Set(table.rows.map(row => row.id));
  for (const id of opened) {
    if (!remaining.delete(id)) throw new TypeError('自查只记录本轮首稿现表中打开过的行，每行只记一次。');
  }
  if (response === null) return;
  fields(response, ['decision', 'reason', 'action']);
  if (!decisions.includes(response.decision) || !validNote(response.reason) || !validNote(response.action)) {
    throw new TypeError('请选择自查后的判断，理由和行动各写 1 至 500 个字。');
  }
}

function version(text) {
  inspectClaim(text);
  return {claim: parseJson(text), hinted: false};
}

export function begin(text, decision, action, quorum, paused = []) {
  if (!Array.isArray(paused)) throw new TypeError('请核对暂缓席位。');
  const proposal = {type: 'propose', version: 1, quorum};
  if (paused.length) proposal.paused = [...paused];
  const round = {first: {decision, action}, versions: [version(text)], events: [proposal]};
  review(round);
  return round;
}

export function beginInquiry(text, decision, action, quorum, inquiry, paused = []) {
  const round = begin(text, decision, action, quorum, paused);
  checkInquiry(inquiry, round.versions[0].claim.bundle.current);
  const {opened, response} = inquiry;
  round.first.inquiry = {opened: [...opened], response: response === null ? null : {...response}};
  return round;
}

export function review(round) {
  fields(round, ['first', 'versions', 'events']);
  const {first, versions, events} = round;
  const hasInquiry = Object.hasOwn(first ?? {}, 'inquiry');
  fields(first, hasInquiry ? ['decision', 'action', 'inquiry'] : ['decision', 'action']);
  if (!decisions.includes(first.decision) || typeof first.action !== 'string'
      || !first.action.trim() || first.action.length > 500) throw new TypeError('请记下初判和原本打算做的事。');
  const consent = replayConsent(events);
  if (!Array.isArray(versions) || versions.length !== consent.version) {
    throw new TypeError('原话与表态的版本数不符。');
  }
  const claims = versions.map(checkDraft);
  for (const e of events) {
    if (e.type === 'pause' && Object.hasOwn(e, 'reflectionCount')
        && e.reflectionCount > reflectionCount(versions[e.version - 1])) {
      throw new TypeError('暂缓时的自述次数超过了该稿保存的份数。');
    }
  }
  if (hasInquiry) checkInquiry(first.inquiry, claims[0].record.bundle.current);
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

function exhaustedSeat({active, latest}) {
  return active.find(actor => !Number.isSafeInteger(latest[actor] + 1));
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
    const draft = versions[v - 1];
    if (!draft.reflection || !sameReflection(draft.reflection, command.reflection)) {
      const updated = {...draft, reflection: {...command.reflection}};
      if (draft.reflection) {
        updated.earlierReflections = [...(draft.earlierReflections ?? []), {...draft.reflection}];
      }
      versions[v - 1] = updated;
    }
  } else if (type === 'reconsider') {
    if (consent.paused.length && command.sameMatter !== true
        && reviewScope(serializeJson(versions.at(-1).claim), text).changed) {
      throw new Error('仍有暂缓，请先确认新材料是否仍属同一件事。');
    }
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
  } else if (type === 'pause' || type === 'resume') {
    fields(command, ['type', 'actor']);
    const event = {type, actor, version: v};
    if (type === 'pause') event.reflectionCount = reflectionCount(versions[v - 1]);
    events.push(event);
  } else throw new TypeError('没有这项操作。');
  const next = {...round, versions, events};
  review(next);
  return next;
}

// This file remains editable. Consistency checks do not authenticate a reader.
// Recompute the list independently, including on import of an executed round.
function encodeArchive(rounds, reserveWithdrawals = false) {
  if (!Array.isArray(rounds) || !rounds.length) throw new TypeError('交接记录为空。');
  let previous, list, consent;
  let hasEarlier = false, hasPause = false, hasInquiry = false, hasReflection = false;
  let hasCount = false;
  const packed = [];
  for (const round of rounds) {
    const result = review(round);
    // A new file can start from the last draft of a full archive. Within
    // one file, every inherited pause must match the previous round exactly.
    const inherited = round.events[0].paused ?? [];
    if (consent && (inherited.length !== consent.paused.length
      || inherited.some((actor, i) => actor !== consent.paused[i]))) {
      throw new Error('接手的暂缓席位与上一轮末记录不符。');
    }
    hasPause ||= inherited.length > 0 || round.events.some(e => e.type === 'pause' || e.type === 'resume');
    hasInquiry ||= Object.hasOwn(round.first, 'inquiry');
    hasReflection ||= round.versions.some(v => Object.hasOwn(v, 'reflection'));
    hasEarlier ||= round.versions.some(v => Object.hasOwn(v, 'earlierReflections'));
    // A v6 pause with a one-digit count saves five bytes over the old
    // event. Even the largest count in 1 MiB fits without displacing a
    // pause, withdrawal or release. Legacy events remain an unmarked prefix.
    const events = round.events.map(e => {
      if (e.type !== 'pause') return e;
      if (!Object.hasOwn(e, 'reflectionCount')) {
        if (hasCount) throw new TypeError('后续暂缓缺少本稿自述次数。');
        return e;
      }
      hasCount = true;
      return {pause: e.actor, version: e.version, count: e.reflectionCount};
    });
    packed.push({...round, events});
    const first = serializeJson(round.versions[0].claim);
    if (previous && first !== previous) throw new Error('接手的原话或材料与上一轮末稿不符。');
    previous = serializeJson(round.versions.at(-1).claim);
    list = result.list;
    consent = result.consent;
  }
  const schema = hasCount ? 'wen-review-v6' : hasEarlier ? 'wen-review-v5' : hasPause ? 'wen-review-v4'
    : hasInquiry ? 'wen-review-v3' : hasReflection ? 'wen-review-v2' : 'wen-review-v1';
  // Withdrawals and releases do not change each other's size or sequence.
  // Reserve space for both, in any order, without writing either to the file.
  const {active, paused, version} = consent;
  if (reserveWithdrawals && !list && (active.length || paused.length)) {
    if (exhaustedSeat(consent)) throw new Error('表态序号已用尽，无法预留撤回。');
    const last = packed.at(-1);
    const events = last.events.concat(
      active.map(actor => ballot(consent, 'withdraw', actor)),
      paused.map(actor => ({type: 'resume', actor, version})));
    serializeJson({schema, list, rounds: [...packed.slice(0, -1), {...last, events}]});
  }
  return {schema, list, paused, text: serializeJson({schema, list, rounds: packed})};
}

export function handoff(rounds, {reserveWithdrawals = false} = {}) {
  // All new lists, including ones made by directly appending execute,
  // must pass the same check. Only receive replays historical lists.
  const last = Array.isArray(rounds) && rounds.at(-1);
  if (Array.isArray(last?.events) && last.events.at(-1)?.type === 'execute') {
    review(last);
    const previous = {...last, events: last.events.slice(0, -1)};
    return issueReview([...rounds.slice(0, -1), previous]).text;
  }
  return encodeArchive(rounds, reserveWithdrawals).text;
}

// A new list needs two alternatives from the same saved state. Replaying
// an old list does not retroactively claim this opportunity existed.
function tryArchive(rounds, reserve = false) {
  try {
    return encodeArchive(rounds, reserve).text;
  } catch (error) {
    if (error instanceof TypeError && error.message === 'Invalid file size (1 MiB)') return null;
    throw error;
  }
}

// Preview only unissued edits. Issuance must also check the alternative.
export function fits(rounds) {
  if (rounds.at(-1)?.events.at(-1)?.type === 'execute') throw new Error('请用生成入口核对清单。');
  return tryArchive(rounds, true) !== null;
}

function checkIssue(rounds) {
  if (!Array.isArray(rounds) || !rounds.length) throw new TypeError('交接记录为空。');
  const last = rounds.at(-1);
  const {ready, consent, list} = review(last);
  if (list) return {status: 'issued', reason: '清单已经生成。请另开一轮复查。'};
  if (!ready) {
    const reason = consent.paused.length ? '仍有席位要求暂缓生成复核清单。'
      : consent.active.length < consent.quorum ? '当前版同意的席位还不够。'
      : '现表不足以支持清单中的原话。';
    return {status: 'blocked', reason};
  }
  // A hand-edited ballot may leave no valid next sequence number even
  // when a reservation would fit in bytes.
  const exhausted = exhaustedSeat(consent);
  if (exhausted) return {status: 'no-withdrawal', reason: exhausted + '的序号已用尽，无法撤回同意，不能生成清单。'};

  const history = rounds.slice(0, -1);
  const round = change(last, {type: 'execute'});
  const text = tryArchive([...history, round]);
  if (text === null) return {status: 'no-room-to-issue', reason: '生成清单后交接记录会超过 1 MiB。'};

  // With no pauses open, every seat can pause. The only size difference
  // is its name in pause and resume. Try the longest encoded name once,
  // keeping every ballot (including that seat's own vote) withdrawable.
  const encoder = new TextEncoder();
  const size = actor => encoder.encode(JSON.stringify(actor)).length;
  const actor = seats.reduce((a, b) => size(a) >= size(b) ? a : b);
  const paused = change(last, {type: 'pause', actor});
  if (tryArchive([...history, paused], true) === null) {
    return {status: 'no-room-to-pause', reason: '交接记录余量不足以再记一次暂缓并预留撤回和解除的空间，不能生成清单。'};
  }
  return {status: 'ready', reason: '', round, text};
}

export function issueWindow(rounds) {
  const {status, reason} = checkIssue(rounds);
  return {status, reason};
}

export function issueReview(rounds) {
  const {status, reason, round, text} = checkIssue(rounds);
  if (status !== 'ready') throw new Error(reason);
  return {round, text};
}

function unpackEvent(event) {
  if (Object.hasOwn(event ?? {}, 'pause')) {
    fields(event, ['pause', 'version', 'count']);
    return {type: 'pause', actor: event.pause, version: event.version, reflectionCount: event.count};
  }
  // The expanded shape is internal only. An old pause remains unknown.
  if (Object.hasOwn(event ?? {}, 'reflectionCount')) throw new TypeError('请核对暂缓时的自述记录格式。');
  return event;
}

export function receive(text) {
  const data = parseJson(text);
  if (data?.schema === 'wen-claim-v1') {
    inspectClaim(text);
    return {text: serializeJson(data), history: [], paused: []};
  }
  fields(data, ['schema', 'list', 'rounds']);
  if (!['wen-review-v1', 'wen-review-v2', 'wen-review-v3', 'wen-review-v4', 'wen-review-v5', 'wen-review-v6'].includes(data.schema)) {
    throw new TypeError('请打开单句文件或交接记录。');
  }
  if (Array.isArray(data.rounds)) {
    for (const round of data.rounds) {
      if (Array.isArray(round?.events)) round.events = round.events.map(unpackEvent);
    }
  }
  const {schema, list: expected, paused} = encodeArchive(data.rounds);
  if (schema !== data.schema) throw new TypeError('交接文件版本与暂缓、自查或自述记录不符。');
  if (expected && data.list) fields(data.list, Object.keys(expected));
  if (expected === null ? data.list !== null : !data.list
    || Object.keys(expected).some(k => JSON.stringify(data.list[k]) !== JSON.stringify(expected[k]))) {
    throw new Error('复核清单与重算结果不符。');
  }
  return {text: serializeJson(data.rounds.at(-1).versions.at(-1).claim), history: data.rounds, paused};
}
