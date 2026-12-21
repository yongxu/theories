import assert from 'node:assert/strict';
import {mkdtempSync, readFileSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import test from 'node:test';
import {orderViews} from '../web/choice_order.mjs';
import {parseClaimRecord, serializeClaim} from '../web/claim_record.mjs';
import {reviseClaim} from '../web/revision_claims.mjs';
import {begin, change, handoff, receive, review} from '../web/revision_session.mjs';
import {examplePair} from '../web/use_examples.mjs';
import {prepareUse} from '../web/use_review.mjs';

const sample = file => JSON.parse(readFileSync(new URL('../web/' + file, import.meta.url), 'utf8'));
const amend = (round, text) => change(round, {type: 'reconsider', text});
const issue = (round, actor) => change(change(round, {type: 'endorse', actor}), {type: 'execute'});

test('接手时旧支持行和新句的判定都没变，重查旧句才发现柜机停用时仍有有效码', t => {
  const dir = mkdtempSync(join(tmpdir(), 'wen-handoff-'));
  t.after(() => rmSync(dir, {recursive: true, force: true}));
  function transfer(name, text) {
    const path = join(dir, name + '.json');
    writeFileSync(path, text, {flag: 'wx'});
    return readFileSync(path, 'utf8');
  }
  const {schema, before, current} = sample('reading-pickup.json');
  const old = structuredClone(current);
  old.rows.find(r => r.id === 'down').values.valid = false;
  const claim = (table, sentence) => serializeClaim({schema: 'wen-claim-v1', meaning: '现在能取件',
    bundle: {schema, before, current: table}, sentence});

  const first = begin(claim(before, '只要「码有效」，就「现在能取件」。'), '接受', '出发', 1);
  const packet = transfer('first', handoff([issue(first, '甲')]));
  const second = receive(packet);
  const arrived = claim(old, '只要「码有效」且「已到站」，就「现在能取件」。');
  const check = prepareUse(packet, arrived);
  assert.deepEqual(check.omitted, ['early']);
  const opened = amend(begin(second.text, '怀疑', '查到站记录', 1), check.replayText);
  const revised = issue(amend(opened, arrived), '乙');
  const list = transfer('second', handoff([...second.history, revised]));

  // Change just one reading in an existing row. The stronger candidate masks it.
  const stronger = '只要「码有效」且「已到站」且「柜机可用」，就「现在能取件」。';
  const control = prepareUse(list, claim(old, stronger));
  const changed = prepareUse(list, transfer('evidence', claim(current, stronger)));
  assert.deepEqual(control.candidate.report, changed.candidate.report);
  assert.equal(changed.candidate.report.kind, 'holds');
  assert.deepEqual(changed.oldList.checkRows, ['pickup']);
  for (const r of [control, changed]) {
    assert.deepEqual(r.replay.report.support, r.oldList.checkRows);
    assert.deepEqual(r.added, []);
  }
  assert.equal(control.disposition, 'holds');
  assert.equal(changed.disposition, 'refuted');
  assert.deepEqual(changed.omitted, ['down']);

  const third = receive(list);
  const next = begin(third.text, '怀疑', '查柜机状态', 1);
  assert.throws(() => change(next, {type: 'execute'}), /席位/);
  const retest = amend(next, changed.replayText);
  assert.throws(() => issue(retest, '丙'), /不足以支持/);
  const fixed = amend(retest, changed.freshText);
  const voted = change(fixed, {type: 'endorse', actor: '丙'});
  const withdrawn = change(voted, {type: 'withdraw', actor: '丙'});
  const late = change(withdrawn, {type: 'redeliver', actor: '丙'});
  assert.throws(() => change(late, {type: 'execute'}), /席位/);
  const final = receive(transfer('third', handoff([...third.history, issue(late, '丙')])));
  assert.deepEqual(final.history.map(r => review(r).list.actors), [['甲'], ['乙'], ['丙']]);
  assert.equal(final.text, changed.freshText);
});

test('同一份转接线清单，改到选线后才收到消息，原句仍成立却无法保证选对', () => {
  const bundle = sample('response-adapter.json');
  const claim = current => serializeClaim({schema: 'wen-claim-v1', bundle: {...bundle, current},
    meaning: 'c_hdmi', sentence: '只要「电脑用 USB-C 输出」且「投影仪用 HDMI 输入」，就能选「USB-C 转 HDMI」。'});
  const file = handoff([issue(begin(claim(bundle.current), '接受', '选线', 1), '甲')]);
  const delayed = prepareUse(file, claim(bundle.before));
  assert.equal(delayed.disposition, 'holds');
  assert.equal(delayed.factsChanged, false);
  assert.equal(delayed.visibilityChanged, true);
  assert.deepEqual(delayed.hidden, ['hdmi']);
  const {late, early} = orderViews(delayed.replay.record.bundle.current, delayed.hidden[0]);
  assert.equal(late.kind, 'blocked');
  assert.equal(early.kind, 'rule');
  assert.deepEqual(early.cells.find(c => c.rows.includes('a')).lower, [delayed.replay.rule.action]);
});

test('乙已删去反例，丙收到同一缩表，仍须追到每行最后出现的稿次', () => {
  const {schema, before: short, current: full} = sample('reading-pickup.json');
  const enough = '只要「码有效」，就「现在能取件」。';
  const needed = '只有「码有效」，才「现在能取件」。';
  const claim = (current, sentence = enough) => serializeClaim({schema: 'wen-claim-v1', sentence,
    meaning: '现在能取件', bundle: {schema, before: short, current}});
  const first = begin(claim(full), '怀疑', '交出全部情形', 1);
  const {text, history} = receive(handoff([first]));
  const second = begin(text, '怀疑', '逐条核对', 1);
  const partial = amend(second, claim({...full, rows: full.rows.filter(r => r.id !== 'early')}));
  const send = last => handoff([...history, issue(amend(partial, last), '乙')]);

  const file = send(claim(short));
  const third = prepareUse(file, claim(short));
  assert.deepEqual(third.lost, []);
  assert.equal(third.disposition, 'holds');
  assert.deepEqual(third.replay.report.counterexamples, []);
  assert.deepEqual(third.blockers, ['history']);
  assert.equal(third.replayText, null);
  assert.deepEqual([...third.pastGaps].sort((a, b) => a.version - b.version), [
    {round: 2, version: 1, id: 'early', label: '先发码，件未到', kind: 'refuted'},
    {round: 2, version: 2, id: 'down', label: '柜机停用', kind: 'refuted'},
  ]);

  const restored = prepareUse(file, claim(full));
  assert.deepEqual(restored.pastGaps, []);
  assert.deepEqual(restored.replay.report.counterexamples, ['early', 'down']);
  const narrowed = claim({...short, scope: '只核对最初三种情形。'});
  assert.deepEqual(prepareUse(send(narrowed), narrowed).blockers, []);

  // Re-evaluate historical rows using the issued sentence, not the new
  // evidence writer's sentence, and not the words on the historical row.
  const reversed = prepareUse(send(claim(short, needed)), claim(short));
  assert.deepEqual(reversed.pastGaps.map(g => g.kind), ['other', 'other']);
  assert.deepEqual(prepareUse(file, claim(short, needed)).pastGaps, third.pastGaps);
});

test('五行改三行再改「只要」：同一末稿，整包有前稿可查，旧单句只有线索', () => {
  const source = readFileSync(new URL('../web/reading-pickup.json', import.meta.url), 'utf8');
  const full = examplePair('pickup', source).evidenceText;
  const short = examplePair('deleted', source).evidenceText;
  const start = text => begin(text, '怀疑', '查', 2);
  const pair = r => issue(change(r, {type: 'endorse', actor: '甲'}), '丙');
  const file = handoff([pair(start(full))]);
  const first = prepareUse(file, short);
  assert.deepEqual(first.lost, ['early', 'down']);
  assert.deepEqual(first.blockers, ['lost']);
  assert.equal(first.replay.report.kind, 'holds');
  assert.equal(first.replayText, null);

  // Recreate a file already in circulation, before the export was disabled.
  const detached = serializeClaim(first.replay.record);
  const stronger = reviseClaim(detached, parseClaimRecord(short).sentence);
  const previous = receive(file);
  const tracked = handoff([...previous.history, pair(amend(amend(start(previous.text), detached), stronger))]);
  const loose = handoff([pair(amend(start(detached), stronger))]);
  assert.equal(receive(tracked).text, receive(loose).text);
  const complete = prepareUse(tracked, short), alone = prepareUse(loose, short);
  assert.deepEqual(complete.replay, alone.replay);
  assert.equal(alone.disposition, 'holds');
  assert.deepEqual(alone.replay.report.counterexamples, []);
  assert.deepEqual(complete.blockers, ['history']);
  assert.deepEqual(complete.pastGaps.map(g => [g.id, g.kind]), [['early', 'refuted'], ['down', 'refuted']]);
  assert.deepEqual(complete.leads, []);
  assert.deepEqual(alone.blockers, ['leads']);
  assert.deepEqual(alone.pastGaps, []);
  assert.deepEqual(alone.leads, [
    {source: 'review.before', round: 1, version: 2, id: 'early', label: '先发码，件未到'},
    {source: 'review.before', round: 1, version: 2, id: 'down', label: '柜机停用'},
  ]);
  assert.equal(alone.replayText, null);

  // Follow the revised advice directly: keep the packet, import the new material.
  const revised = handoff([...previous.history, pair(amend(start(previous.text), short))]);
  assert.deepEqual(prepareUse(revised, short).pastGaps, complete.pastGaps);
  const recovered = prepareUse(loose, full);
  assert.deepEqual(recovered.blockers, ['refuted']);
  assert.deepEqual(recovered.replay.report.counterexamples, first.lost);
  assert.ok(recovered.replayText);
});

test('只展示出清单那一稿的自述，不能用自述抵消反例或带到待核稿', () => {
  const data = parseClaimRecord(readFileSync(new URL('../web/use-citations.json', import.meta.url), 'utf8'));
  const {schema, before} = data.bundle;
  const old = serializeClaim({...data, bundle: {schema, before, current: before}});
  const note = {reason: '声明头没变', kept: '两条', next: '照原行摘录', reopen: '有人异议时'};
  const draft = change(begin(old, '接受', '沿用两条', 1), {type: 'reflect', reflection: note});
  const run = v => prepareUse(handoff([issue(v, '甲')]), serializeClaim(data));
  const first = run(draft);
  assert.deepEqual(first.reflection, note);
  assert.deepEqual(first.replay.report.counterexamples, ['quote']);
  assert.deepEqual(receive(first.replayText).history, []);
  assert.equal(run(amend(draft, old)).reflection, null);
  const next = {...note, next: '先看原文件'};
  const second = run(change(amend(draft, old), {type: 'reflect', reflection: next}));
  assert.deepEqual(second.reflection, next);
  assert.deepEqual(second.earlierReflections, []);
  const changed = run(change(draft, {type: 'reflect', reflection: next}));
  assert.deepEqual(changed.earlierReflections, [note]);
  assert.deepEqual(changed.reflection, next);
  assert.deepEqual(changed.replay.report.counterexamples, ['quote']);
  assert.equal(second.replayText, first.replayText);

  // Knowing which note was current at the pause does not change the issued
  // sentence, the independent replay or the evidence available in a detached claim.
  const waiting = change(draft, {type: 'pause', actor: '丙'});
  const revised = change(waiting, {type: 'reflect', reflection: next});
  assert.throws(() => run(revised), /暂缓/);
  assert.deepEqual(run(change(revised, {type: 'resume', actor: '丙'})), changed);
});

test('前稿选早上也记录了中午能否参加，换行动后仍要追到缺席的丙', () => {
  const {schema, before, current} = sample('response-rehearsal.json');
  const claim = (table, meaning, label, prior = before) => serializeClaim({schema: 'wen-claim-v1', meaning,
    sentence: '只要「早上能排练」，就能选「' + label + '」。',
    bundle: {schema, before: prior, current: {...table, visible: ['early']}}});
  const noon = claim(before, 'noon', '中午');
  const run = (table, prior) => {
    const original = begin(claim(table, 'morning', '早上', prior), '接受', '订早场', 1);
    const stated = change(original, {type: 'reflect',
      reflection: {reason: '早场可行', kept: '名单甲乙', next: '问中午', reopen: '再有人来'}});
    return prepareUse(handoff([issue(amend(stated, noon), '乙')]), noon);
  };
  const result = run(current);
  assert.equal(result.disposition, 'holds');
  assert.equal(result.reflection, null);
  assert.deepEqual(result.lost, []);
  assert.deepEqual(result.blockers, ['history']);
  assert.deepEqual(result.pastGaps, [{round: 1, version: 1, id: 'c', label: '名单丙', kind: 'refuted'}]);
  const changed = structuredClone(current);
  changed.actions.find(a => a.id === 'noon').label = '午后';
  assert.deepEqual(run(changed).pastGaps, []);
  const loose = run(before, current);
  assert.deepEqual(loose.blockers, ['leads']);
  assert.deepEqual(loose.pastGaps, []);
  assert.deepEqual(loose.leads, [{source: 'review.before', round: 1, version: 1, id: 'c', label: '名单丙'}]);
  assert.equal(loose.replayText, null);
  assert.deepEqual(run(before, changed).blockers, []);
});

test('声明头和原位置都失效，整句可成立，但本条引文没有获得支持', () => {
  const data = parseClaimRecord(readFileSync(new URL('../web/use-citations.json', import.meta.url), 'utf8'));
  const {schema, before, current} = data.bundle;
  const old = serializeClaim({...data, bundle: {schema, before, current: before}});
  const file = handoff([issue(begin(old, '接受', '沿用引文', 1), '甲')]);
  const row = current.rows.find(r => r.id === 'quote');
  row.values.header = false;
  assert.equal(row.answer, false);
  const result = prepareUse(file, serializeClaim(data));
  assert.deepEqual(result.blockers, []);
  assert.equal(result.disposition, 'holds');
  assert.deepEqual(result.replay.report.support, ['transfer']);
});
