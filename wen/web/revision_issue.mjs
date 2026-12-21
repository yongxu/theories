// A new list needs two alternatives from the same saved state. Replaying
// an old list does not retroactively claim this opportunity existed.
import {change, handoff, review} from './revision_session.mjs';

function encode(rounds) {
  try {
    return handoff(rounds, {reserveWithdrawals: true});
  } catch (error) {
    if (error instanceof TypeError && error.message === 'Invalid file size (1 MiB)') return null;
    throw error;
  }
}

function check(rounds) {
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
  const exhausted = consent.active.find(actor => !Number.isSafeInteger(consent.latest[actor] + 1));
  if (exhausted) return {status: 'no-withdrawal', reason: exhausted + '的序号已用尽，无法撤回同意，不能生成清单。'};

  const history = rounds.slice(0, -1);
  const round = change(last, {type: 'execute'});
  const text = encode([...history, round]);
  if (text === null) return {status: 'no-room-to-issue', reason: '生成清单后交接记录会超过 1 MiB。'};

  // With no pauses open, every seat can pause. The only size difference
  // is its name in pause and resume. Try the longest encoded name once,
  // keeping every ballot (including that seat's own vote) withdrawable.
  const encoder = new TextEncoder();
  const size = actor => encoder.encode(JSON.stringify(actor)).length;
  const actor = Object.keys(consent.latest).reduce((a, b) => size(a) >= size(b) ? a : b);
  const paused = change(last, {type: 'pause', actor});
  if (encode([...history, paused]) === null) {
    return {status: 'no-room-to-pause', reason: '交接记录余量不足以再记一次暂缓并预留撤回和解除的空间，不能生成清单。'};
  }
  return {status: 'ready', reason: '', round, text};
}

export function issueWindow(rounds) {
  const {status, reason} = check(rounds);
  return {status, reason};
}

export function issueReview(rounds) {
  const {status, reason, round, text} = check(rounds);
  if (status !== 'ready') throw new Error(reason);
  return {round, text};
}
