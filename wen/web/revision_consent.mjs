// One proposal, in delivery order. The caller binds each version to its
// evidence. This local exercise trusts seat labels and sender-assigned
// sequence numbers. It cannot verify identities or the actual send order.
const seats = ['甲', '乙', '丙'];
const positive = n => Number.isSafeInteger(n) && n > 0;

function fields(event, ...extra) {
  const keys = ['type', 'version', ...extra];
  if (!event || typeof event !== 'object' || Array.isArray(event)
      || Reflect.ownKeys(event).length !== keys.length
      || keys.some(key => !Object.hasOwn(event, key)) || !positive(event.version)) {
    throw new TypeError('请核对提案事件的字段和版本号。');
  }
}

export function replayConsent(events) {
  if (!Array.isArray(events) || events[0]?.type !== 'propose' || events[0].version !== 1) {
    throw new TypeError('第一步须提出第 1 版。');
  }
  fields(events[0], 'quorum');
  const {quorum} = events[0];
  if (!positive(quorum) || quorum > seats.length) throw new TypeError('门槛须为一到三席。');

  let version = 1, executed = null;
  const latest = {甲: 0, 乙: 0, 丙: 0};
  const endorsements = new Set(), seen = new Map(), ignored = new Set();
  const activeSeats = () => seats.filter(actor => endorsements.has(actor));

  for (let i = 1; i < events.length; i++) {
    if (executed) throw new Error('已生成复核清单，不能追改本次执行。');
    const event = events[i];
    const {type, actor, seq} = event ?? {};
    if (type === 'endorse' || type === 'withdraw') {
      fields(event, 'actor', 'seq');
      if (!seats.includes(actor) || !positive(seq)) throw new TypeError('请核对席位和发出序号。');
      if (event.version > version) throw new Error('尚未提出这一版。');

      // Keep superseded messages too. Two actions for one sender sequence
      // make the recorded order ambiguous even if a newer message arrived.
      const key = [event.version, actor, seq].join('/');
      if (seen.has(key) && seen.get(key) !== type) throw new Error('同席同版同序号的表态冲突。');
      seen.set(key, type);
      if (event.version < version || seq <= latest[actor]) {
        ignored.add(i);
        continue;
      }
      latest[actor] = seq;
      if (type === 'endorse') endorsements.add(actor);
      else endorsements.delete(actor);
    } else if (type === 'reconsider') {
      fields(event);
      if (event.version !== version + 1) throw new Error('改判须另起紧接的下一版。');
      version = event.version;
      endorsements.clear();
      for (const seat of seats) latest[seat] = 0;
    } else if (type === 'execute') {
      fields(event);
      if (event.version !== version) throw new Error('只能执行当前版。');
      if (endorsements.size < quorum) throw new Error('当前版同意的席位还不够。');
      executed = {version, actors: activeSeats()};
    } else {
      throw new TypeError('提案之后只接受同意、撤回、改判或执行。');
    }
  }
  const ready = executed === null && endorsements.size >= quorum;
  return {version, quorum, active: activeSeats(), ready, executed, latest, ignored};
}
