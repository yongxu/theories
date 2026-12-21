// One proposal, in delivery order. The caller binds each version to its
// evidence. This local exercise trusts seat labels and sender-assigned
// ballot sequence numbers. Pause and resume are direct local actions in
// recorded order. We cannot verify identities or the actual send order.
export const seats = Object.freeze(['甲', '乙', '丙']);
const positive = n => Number.isSafeInteger(n) && n > 0;
const ordered = group => seats.filter(actor => group.has(actor));

function fields(event, ...extra) {
  const keys = ['type', 'version', ...extra];
  if (!event || typeof event !== 'object' || Array.isArray(event)
      || Reflect.ownKeys(event).length !== keys.length
      || keys.some(key => !Object.hasOwn(event, key)) || !positive(event.version)) {
    throw new TypeError('请核对提案事件的字段和版本号。');
  }
}

function inheritedPauses(actors) {
  if (!Array.isArray(actors) || !actors.length || actors.length > seats.length
      || Reflect.ownKeys(actors).length !== actors.length + 1) {
    throw new TypeError('请核对继承的暂缓席位。');
  }
  const pauses = new Set(actors);
  const canonical = ordered(pauses);
  if (canonical.length !== actors.length || canonical.some((actor, i) => actor !== actors[i])) {
    throw new TypeError('暂缓席位须按甲乙丙的顺序列出，每席只列一次。');
  }
  return pauses;
}

function checkSeats(group) {
  if (!Array.isArray(group) || seats.filter(s => group.includes(s)).length !== group.length) {
    throw new TypeError('请核对甲、乙、丙的席位，每组内每席只列一次。');
  }
}

function checkQuorum(quorum) {
  if (!positive(quorum) || quorum > seats.length) throw new TypeError('门槛须为一到三席。');
}

function permitted(count, quorum, waiting, executed) {
  return executed === null && !waiting && count >= quorum;
}

// Only the given rule, before checking storage, imports or unfinished edits.
// Each alternative starts afresh from the same snapshot. None sends an event.
export function ruleAlternatives({active, paused, quorum, executed}, supported) {
  checkSeats(active);
  checkSeats(paused);
  checkQuorum(quorum);
  if (typeof supported !== 'boolean' || typeof executed !== 'object' || Array.isArray(executed)) {
    throw new TypeError('请核对原句是否得到现表支持、清单是否已生成。');
  }
  return [null, ...paused].map(lift => {
    const waiting = paused.filter(actor => actor !== lift);
    return {lift, waiting, allowed: supported && permitted(active.length, quorum, waiting.length, executed)};
  });
}

export function replayConsent(events) {
  if (!Array.isArray(events) || events[0]?.type !== 'propose' || events[0].version !== 1) {
    throw new TypeError('第一步须提出第 1 版。');
  }
  const inherited = Object.hasOwn(events[0], 'paused');
  fields(events[0], ...(inherited ? ['quorum', 'paused'] : ['quorum']));
  const {quorum} = events[0];
  checkQuorum(quorum);

  let version = 1, executed = null;
  // Old pauses have no count. Once recorded, counts cannot go backwards
  // within a draft, even when another seat is the next one to pause.
  let lastCount = null;
  const latest = Object.fromEntries(seats.map(actor => [actor, 0]));
  const endorsements = new Set(), seen = new Map(), ignored = new Set();
  const pauses = inherited ? inheritedPauses(events[0].paused) : new Set();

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
    } else if (type === 'pause' || type === 'resume') {
      const counted = type === 'pause' && Object.hasOwn(event, 'reflectionCount');
      fields(event, 'actor', ...(counted ? ['reflectionCount'] : []));
      if (!seats.includes(actor)) throw new TypeError('请核对暂缓席位。');
      if (event.version !== version) throw new Error('只能在当前版提出或解除暂缓。');
      if (type === 'pause') {
        if (counted) {
          const count = event.reflectionCount;
          if (!Number.isSafeInteger(count) || count < (lastCount ?? 0)) {
            throw new TypeError('暂缓时的本稿自述次数须为非负整数，且不能倒退。');
          }
          lastCount = count;
        } else if (lastCount !== null) {
          throw new TypeError('后续暂缓缺少本稿自述次数。');
        }
        if (pauses.has(actor)) throw new Error('该席已提出暂缓。');
        pauses.add(actor);
      } else if (!pauses.delete(actor)) {
        throw new Error('该席没有待解除的暂缓请求。');
      }
    } else if (type === 'reconsider') {
      fields(event);
      if (event.version !== version + 1) throw new Error('改判须另起紧接的下一版。');
      version = event.version;
      if (lastCount !== null) lastCount = 0;
      // Votes apply to one draft. A pause lasts until its seat lifts it.
      endorsements.clear();
      for (const seat of seats) latest[seat] = 0;
    } else if (type === 'execute') {
      fields(event);
      if (pauses.size) throw new Error('仍有席位要求暂缓生成复核清单。');
      if (event.version !== version) throw new Error('只能执行当前版。');
      if (endorsements.size < quorum) throw new Error('当前版同意的席位还不够。');
      executed = {version, actors: ordered(endorsements)};
    } else {
      throw new TypeError('提案之后只接受同意、撤回、暂缓、解除暂缓、改判或执行。');
    }
  }
  const ready = permitted(endorsements.size, quorum, pauses.size, executed);
  return {version, quorum, active: ordered(endorsements), paused: ordered(pauses), ready, executed, latest, ignored};
}
