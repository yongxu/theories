import assert from 'node:assert/strict';
import {mkdtempSync, readFileSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import test from 'node:test';
import {orderViews} from '../web/choice_order.mjs';
import {serializeClaim} from '../web/claim_record.mjs';
import {begin, change, handoff, receive, review} from '../web/revision_session.mjs';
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
