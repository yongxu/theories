import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {sampleClaim} from '../web/claim_draft.mjs';
import {parseClaimRecord, serializeClaim} from '../web/claim_record.mjs';
import {maxBytes} from '../web/reading.mjs';
import {reviseClaim} from '../web/revision_claims.mjs';
import {begin, change, handoff, receive, review} from '../web/revision_session.mjs';

const bundle = JSON.parse(readFileSync(new URL('../web/reading-pickup.json', import.meta.url), 'utf8'));
const initial = serializeClaim({schema: 'wen-claim-v1', bundle, ...sampleClaim('pickup')});
const arrived = reviseClaim(initial, '只要「码有效」且「已到站」，就「现在能取件」。');
const usable = reviseClaim(arrived, '只要「码有效」且「已到站」且「柜机可用」，就「现在能取件」。');
const endorse = (round, actor) => change(round, {type: 'endorse', actor});
const execute = round => change(round, {type: 'execute'});
const note = {
  reason: '柜机停用时码仍有效，不能据此通知取件。',
  kept: '表中能取件的情形下，码都有效。',
  next: '先问站点柜机是否可用。',
  reopen: '若能凭证件取件，再查是否一定需要取件码。',
};
const reflect = (round, reflection = note) => change(round, {type: 'reflect', reflection});

test('交接须为每席留足撤回空间，预留不写入模拟票', () => {
  const withdraw = (r, actor) => change(r, {type: 'withdraw', actor});
  const previous = withdraw(endorse(begin(usable, '接受', '通知取件', 2), '丙'), '丙');
  const pair = endorse(endorse(previous, '甲'), '乙');
  const once = withdraw(pair, '甲');
  const twice = withdraw(once, '乙');
  const reserve = r => handoff([r], {reserveWithdrawals: true});
  // Fill the record with ignored deliveries. Use the actual withdrawal
  // history to size the gap and ASCII text for the last few bytes.
  function nearLimit(target, base = pair) {
    const spare = maxBytes - Buffer.byteLength(handoff([target]));
    const old = change(pair, {type: 'redeliver', actor: '丙'}).events.at(-1);
    const step = Buffer.byteLength(',' + JSON.stringify(old));
    const large = structuredClone(base);
    large.events.push(...Array(Math.floor(spare / step)).fill(old));
    large.first.action += 'x'.repeat(spare % step);
    return large;
  }
  const tight = nearLimit(once);
  assert.equal(Buffer.byteLength(handoff([withdraw(tight, '甲')])), maxBytes);
  assert.deepEqual(review(receive(handoff([tight])).history[0]).consent.active, ['甲', '乙']);
  assert.throws(() => reserve(tight), {name: 'TypeError', message: 'Invalid file size (1 MiB)'});

  let current = nearLimit(twice);
  for (const actor of ['甲', '乙']) {
    const expected = handoff([current]);
    assert.equal(reserve(current), expected);
    current = withdraw(current, actor);
  }
  assert.equal(Buffer.byteLength(reserve(current)), maxBytes);
  assert.deepEqual(review(current).consent.active, []);

  // The old self-report must fit alongside every withdrawal and release.
  const waiting = reflect(change(pair, {type: 'pause', actor: '丙'}));
  const rewrite = r => reflect(r, {...note, kept: '待核'});
  const release = r => change(withdraw(withdraw(r, '甲'), '乙'), {type: 'resume', actor: '丙'});
  const fits = nearLimit(release(rewrite(waiting)), waiting);
  assert.equal(reserve(rewrite(fits)), handoff([rewrite(fits)]));
  assert.equal(Buffer.byteLength(reserve(release(rewrite(fits)))), maxBytes);
  const extra = {...fits, first: {...fits.first, action: fits.first.action + 'x'}};
  const before = reserve(extra);
  assert.doesNotThrow(() => handoff([rewrite(extra)]));
  assert.throws(() => reserve(rewrite(extra)), /file size/);
  assert.equal(reserve(extra), before);
});

test('同一改判可以留下两种后续行动，自述不产生证据、表态或执行授权', () => {
  const first = begin(initial, '接受', '立即出门', 1);
  const pending = endorse(reflect(first), '甲');
  assert.throws(() => execute(pending), /不足以支持/);
  const text = reviseClaim(initial, '只有「码有效」，才「现在能取件」。');
  const revision = change(first, {type: 'reconsider', text});
  const agreed = endorse(revision, '乙');
  const a = reflect(agreed);
  const other = {...note, next: '仍按原计划出门。'};
  const b = reflect(a, other);
  other.next = '未定';
  assert.equal(Object.hasOwn(agreed.versions[1], 'reflection'), false);
  assert.deepEqual(a.versions[1].reflection, note);
  assert.deepEqual(review(a), review(agreed));
  assert.deepEqual(review(b), review(agreed));
  assert.deepEqual(review(execute(a)).list, review(execute(b)).list);
  assert.throws(() => reflect(execute(a)), /已经生成/);
  const actions = [a, b].map(r => {
    const file = handoff([execute(r)]);
    const reopened = receive(file);
    assert.equal(reopened.text, text);
    assert.equal(handoff(reopened.history), file);
    return reopened.history[0].versions[1].reflection.next;
  });
  assert.deepEqual(actions, [note.next, '仍按原计划出门。']);
});

test('同稿只按保存顺序保留改动，重存不添项，改回旧说仍留痕', () => {
  const first = reflect(begin(initial, '怀疑', '先问', 1));
  const reordered = Object.fromEntries(Object.entries(note).reverse());
  assert.equal(handoff([reflect(first, reordered)]), handoff([first]));
  assert.equal(JSON.parse(handoff([first])).schema, 'wen-review-v2');
  const past = [note];
  let round = first;
  for (const key of Object.keys(note)) {
    const updated = {...past.at(-1), [key]: '未定'};
    const saved = reflect(round, updated);
    assert.equal(handoff([reflect(saved, updated)]), handoff([saved]));
    assert.deepEqual(saved.versions[0].earlierReflections, past);
    past.push(updated);
    round = saved;
  }
  const restored = reflect(round);
  const revised = change(restored, {type: 'reconsider', text: usable});
  const next = begin(usable, '接受', '问站点', 1);
  const wire = handoff([revised, next]);
  assert.equal(JSON.parse(wire).schema, 'wen-review-v5');
  const {history} = receive(wire);
  assert.equal(handoff(history), wire);
  assert.deepEqual(history[0].versions[0], {...first.versions[0], earlierReflections: past});
  assert.deepEqual(history[0].versions[1], next.versions[0]);
  assert.deepEqual(history[1], next);
});

test('旧自述须逐条合法、相邻有别且有末次自述，格式核对不能证实内容', () => {
  const first = reflect(endorse(begin(usable, '接受', '取件', 1), '甲'));
  const latest = {...note, next: '改去站点'};
  const wire = handoff([execute(reflect(first, latest))]);
  const edit = fn => {
    const data = JSON.parse(wire);
    fn(data.rounds[0].versions[0], data);
    return JSON.stringify(data);
  };
  for (const bad of [null, [], note, [null], [{...note, kept: ''}], [{...note, approved: true}],
    [note, {next: '未定'}], [note, latest], [note, Object.fromEntries(Object.entries(note).reverse())]]) {
    assert.throws(() => receive(edit(v => { v.earlierReflections = bad; })), TypeError);
  }
  assert.throws(() => receive(edit(v => { delete v.reflection; })), TypeError);
  assert.throws(() => receive(edit(v => { delete v.earlierReflections; })), /版本/);
  assert.throws(() => receive(edit((v, d) => { d.schema = 'wen-review-v4'; })), /版本/);
  const plausible = edit(v => { v.earlierReflections[0].reason = '未定'; });
  const [edited] = receive(plausible).history;
  assert.deepEqual(review(edited), review(execute(first)));
});

test('暂缓只数本稿已经保存的自述，跨席不倒退，换稿从零开始', () => {
  const pause = (r, actor) => change(r, {type: 'pause', actor});
  const start = endorse(begin(usable, '接受', '查件', 1), '甲');
  assert.throws(() => change(start, {type: 'pause', actor: '丙', reflectionCount: 1}));
  const none = pause(start, '丙');
  const once = pause(reflect(reflect(none)), '乙');
  const twice = pause(reflect(once, {...note, next: '查到站记录'}), '甲');
  const released = change(twice, {type: 'resume', actor: '丙'});
  const next = pause(change(released, {type: 'reconsider', text: arrived}), '丙');
  const wire = handoff([next], {reserveWithdrawals: true});
  const [round] = receive(wire).history;
  const pauses = round.events.filter(e => e.type === 'pause');
  assert.deepEqual(pauses.map(e => [e.version, e.reflectionCount]), [[1, 0], [1, 1], [1, 2], [2, 0]]);
  assert.equal(handoff([round]), wire);

  const edit = f => {
    const data = JSON.parse(wire);
    const [r] = data.rounds;
    f(r.events.filter(e => Object.hasOwn(e, 'pause')), r.events, data);
    return JSON.stringify(data);
  };
  const rejected = alter => {
    const malformed = edit(alter);
    assert.throws(() => receive(malformed));
  };
  for (const value of [null, '1', false, -1, 0.5, 3]) rejected(p => { p[1].count = value; });
  for (const alter of [
    p => { p[0].count = 2; }, // Both counts exist but their order is impossible.
    p => { p[3].count = 1; }, // Only the earlier draft has a first note.
    p => { delete p[1].count; },
    p => { p[1].actor = '丙'; },
    (p, events) => { events[events.indexOf(p[1])] = {type: 'pause', actor: '乙', version: 1}; },
    (p, events) => { events[events.indexOf(p[1])] = pauses[1]; }, // Expanded shape is internal only.
    (_, events) => { events.find(e => e.type === 'resume').reflectionCount = 2; },
    (_, events) => { events.find(e => e.type === 'endorse').reflectionCount = 0; },
    (_, events, data) => { data.schema = 'wen-review-v5'; },
  ]) rejected(alter);

  // A consistent alternative chronology is possible. The file cannot authenticate it.
  const [other] = receive(edit(p => { p[1].count = 2; })).history;
  assert.deepEqual(review(other).consent, review(round).consent);
});

test('双轮往返保留同一稿的两种行动，接手人独立初判且不继承票', () => {
  const text = reviseClaim(initial, '只有「码有效」，才「现在能取件」。');
  const first = execute(endorse(reflect(begin(text, '接受', '立即出门', 1)), '甲'));
  const incoming = receive(handoff([first]));
  const second = begin(incoming.text, '怀疑', '另查取件方式', 1);
  assert.deepEqual(review(second).consent.active, []);
  assert.throws(() => execute(second), /席位/);
  const alternative = {...note, next: '改去站点，请工作人员查件。'};
  const done = execute(endorse(reflect(second, alternative), '乙'));
  const archive = handoff([...incoming.history, done]);
  const {history} = receive(archive);
  assert.equal(handoff(history), archive);
  assert.deepEqual(history.map(r => r.first), [first.first, second.first]);
  assert.deepEqual(history[0].versions[0].claim, history[1].versions[0].claim);
  assert.deepEqual(history.map(r => r.versions[0].reflection), [note, alternative]);
  assert.deepEqual(history.map(r => review(r).list.actors), [['甲'], ['乙']]);
});

test('旧记录接续后只给写过自述的稿子存自述，下一稿及下一轮不继承', () => {
  const first = begin(initial, '接受', '出门', 1);
  const legacy = JSON.stringify({schema: 'wen-review-v1', list: null, rounds: [first]});
  const old = receive(legacy);
  assert.equal(handoff(old.history), legacy);
  const second = begin(old.text, '怀疑', '先核实', 1);
  const hinted = change(reflect(second, {...note, kept: '未定', reason: '𠀀'.repeat(500)}), {type: 'hint'});
  const revised = change(hinted, {type: 'reconsider', text: usable});
  const third = begin(usable, '还不确定', '再查一次', 1);
  const archive = handoff([...old.history, revised, third]);
  assert.equal(JSON.parse(archive).schema, 'wen-review-v2');
  const {history} = receive(archive);
  assert.deepEqual(history[0], first);
  assert.equal(history[1].versions[0].hinted, true);
  assert.equal(history[1].versions[0].reflection.kept, '未定');
  assert.deepEqual(history[1].versions[1], history[2].versions[0]);
  assert.equal(Object.hasOwn(history[2].versions[0], 'reflection'), false);
});

test('重放历次自述，拒绝缺项、额外字段、错版及与重算不符的清单', () => {
  const first = begin(usable, '接受', '通知取件', 1);
  const saved = handoff([execute(endorse(reflect(first), '甲'))]);
  const firstDraft = data => data.rounds[0].versions[0];
  for (const edit of [
    d => { d.schema = 'wen-review-v1'; },
    d => { d.schema = 'wen-review-v3'; },
    d => { delete firstDraft(d).reflection; },
    d => { firstDraft(d).approved = true; },
    d => { d.list.actors.push('乙'); },
    d => { d.list.reflection = note; },
  ]) {
    const data = JSON.parse(saved);
    edit(data);
    assert.throws(() => receive(JSON.stringify(data)));
  }
  const {reason, ...missing} = note;
  for (const bad of [
    null, [], missing, {...note, approved: true}, {...note, kept: 1},
    {...note, next: ''}, {...note, reopen: '　\n '}, {...note, reason: '𠀀'.repeat(501)},
    {...note, next: '\uD800'},
  ]) {
    assert.throws(() => reflect(first, bad));
    const data = JSON.parse(saved);
    firstDraft(data).reflection = bad;
    assert.throws(() => receive(JSON.stringify(data)));
  }
  assert.throws(() => change(first, {type: 'reflect', reflection: note, version: 2}));
});

test('两席门槛下撤回影响清单，但不取消独立同意。保存后照原件重算', () => {
  const round = begin(usable, '接受', '通知取件', 2);
  const pair = endorse(endorse(round, '甲'), '乙');
  const withdraw = r => change(r, {type: 'withdraw', actor: '乙'});
  assert.equal(review(pair).ready, true);
  assert.throws(() => execute(withdraw(pair)), /席位/);
  const done = execute(withdraw(endorse(pair, '丙')));
  const {text, history} = receive(handoff([done]));
  assert.equal(text, usable);
  assert.deepEqual(history, [done]);
  const {question, scope} = bundle.current;
  assert.deepEqual(review(history[0]).list, {
    version: 1, actors: ['甲', '丙'], question, scope,
    sentence: parseClaimRecord(usable).sentence, checkRows: ['pickup'],
  });
  assert.throws(() => withdraw(history[0]), /已经生成/);
});

test('三席全同意仍不能凭反例、未决或空真生成清单', () => {
  for (const [kind, answer] of [['refuted', false], ['pending', null], ['vacuous', true]]) {
    const claim = parseClaimRecord(usable);
    const row = claim.bundle.current.rows.find(r => r.id === 'pickup');
    row.answer = answer;
    if (kind === 'vacuous') row.values.ready = false;
    const start = begin(serializeClaim(claim), '接受', '通知取件', 3);
    const round = ['甲', '乙', '丙'].reduce(endorse, start);
    const result = review(round);
    assert.equal(result.current.report.kind, kind);
    assert.equal(result.consent.ready, true);
    assert.equal(result.ready, false);
    assert.throws(() => execute(round), /不足以支持/);
    assert.equal(JSON.parse(handoff([round])).list, null);
  }
});

test('原话不变，改表后须重新取得同意', () => {
  const prior = endorse(begin(usable, '接受', '通知取件', 1), '甲');
  const claim = parseClaimRecord(usable);
  const row = claim.bundle.current.rows.find(r => r.id === 'down');
  row.values.ready = row.answer = true;
  row.label = '柜机恢复';
  const next = change(prior, {type: 'reconsider', text: serializeClaim(claim)});
  assert.deepEqual(review(next).consent.active, []);
  assert.throws(() => execute(next), /席位/);
  assert.deepEqual(review(execute(endorse(next, '乙'))).list.checkRows, ['pickup', 'down']);
});

test('第三人推翻第二人的修订，保留历次初判，拒收断开的交接与不一致的清单', () => {
  const first = change(begin(receive(initial).text, '接受', '通知取件', 1), {type: 'hint'});
  const one = receive(handoff([first]));
  const second = begin(one.text, '怀疑', '核实是否已到站', 1);
  assert.deepEqual(review(second).current.report.counterexamples, ['early', 'down']);
  const revised = change(second, {type: 'reconsider', text: arrived});
  const two = receive(handoff([...one.history, endorse(revised, '乙')]));
  const third = begin(two.text, '还不确定', '询问柜机状态', 1);
  assert.equal(third.versions[0].hinted, false);
  assert.deepEqual(review(third).consent.active, []);
  assert.deepEqual(review(third).current.report.counterexamples, ['down']);
  const corrected = change(third, {type: 'reconsider', text: usable});
  const done = execute(endorse(corrected, '丙'));
  const saved = handoff([...two.history, done]);
  const reopened = receive(saved);
  assert.equal(reopened.text, usable);
  assert.deepEqual(reopened.history.map(r => r.first), [first.first, second.first, third.first]);
  assert.throws(() => handoff([first, done]), /上一轮/);
  const wire = JSON.parse(saved);
  wire.list.checkRows.push('down');
  assert.throws(() => receive(JSON.stringify(wire)), /清单/);
});

test('重送旧同意保留原版和原序号，撤回与改稿后都不能复活', () => {
  const start = endorse(begin(usable, '接受', '核实柜机状态', 1), '乙');
  const retry = r => change(r, {type: 'redeliver', actor: '乙'});
  const withdrawn = retry(change(start, {type: 'withdraw', actor: '乙'}));
  const revised = retry(change(start, {type: 'reconsider', text: arrived}));
  for (const r of [withdrawn, revised]) {
    assert.deepEqual(r.events.at(-1), start.events[1]);
    const saved = receive(handoff([r]));
    assert.deepEqual(review(saved.history[0]).consent.active, []);
    assert.throws(() => execute(r), /席位/);
  }
  assert.deepEqual(review(execute(endorse(withdrawn, '乙'))).list.actors, ['乙']);
});

test('移位后只更换摘要的反事实，仍然推翻改过一次的原话', () => {
  const prw = readFileSync(new URL('../web/revision-prw.json', import.meta.url), 'utf8');
  const start = begin(prw, '怀疑', '查看原文件', 1);
  assert.deepEqual(review(start).current.report.counterexamples, ['old', 'digest_only']);
  const text = reviseClaim(prw, '只要「规格与回执吻合」且「文件摘要仍吻合」，就「能定位到声明开头」。');
  const next = change(start, {type: 'reconsider', text});
  assert.deepEqual(review(next).current.report.counterexamples, ['digest_only']);
  assert.throws(() => execute(endorse(next, '甲')), /不足以支持/);
});
