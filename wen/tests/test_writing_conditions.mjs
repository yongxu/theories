import assert from 'node:assert/strict';
import test from 'node:test';
import {fromQuestion, recordOf} from '../web/claim_draft.mjs';
import {resolveClaim} from '../web/claim_record.mjs';
import {assessClaim} from '../web/claim_logic.mjs';
import {tryOmissions} from '../web/writing_conditions.mjs';
import {story} from '../web/writing_story.mjs';

function trial(values) {
  const {bundle, draft} = fromQuestion('书能借到吗？', '只要「在馆」且「没人预约」且「有借书证」，就「能借到」。');
  const row = (id, label, [c1, c2, c3], answer) => ({id, label, values: {c1, c2, c3}, answer});
  bundle.current.rows = [
    row('a', '周一', [true, true, true], true),
    row('b', '周二', values, false),
  ];
  return recordOf(bundle, draft);
}
test('少一个要求会使哪一行变成反例，新句能重算', () => {
  const record = trial([true, false, true]);
  const copy = structuredClone(record);
  const trials = tryOmissions(record);
  assert.deepEqual(trials.map(t => t.kind), ['holds', 'refuted', 'holds']);
  assert.equal(trials[1].id, 'b');
  for (const t of trials) {
    const rule = resolveClaim({...record, sentence: t.sentence});
    assert.ok(!rule.columns.includes(t.column));
    assert.equal(assessClaim(record.bundle.current, rule).kind, t.kind);
  }
  assert.match(story(record), /去掉「没人预约」.*周二.*反例/);
  assert.deepEqual(record, copy);
});
test('分别能去掉，不保证一起去掉', () => {
  const record = trial([false, false, true]);
  const trials = tryOmissions(record);
  assert.deepEqual(trials.map(t => t.kind), ['holds', 'holds', 'holds']);
  assert.match(story(record), /不能据此一次去掉/);
  const shorter = {...record, sentence: trials[0].sentence};
  assert.equal(tryOmissions(shorter)[0].kind, 'refuted');
});
test('去掉后缺材料与当场反例分开，倒向原句不作此试算', () => {
  const record = trial([false, null, true]);
  const [first] = tryOmissions(record);
  assert.equal(first.kind, 'pending');
  assert.match(story(record), /周二.*还要核实/);
  assert.deepEqual(tryOmissions({...record, sentence:'只有「在馆」且「没人预约」，才「能借到」。'}), []);
});
