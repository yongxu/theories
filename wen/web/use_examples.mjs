// Only public examples get scripted votes. Never construct a historical
// decision for a user-supplied table or fill in a reader's response.
import {parseClaimRecord, serializeClaim} from './claim_record.mjs';
import {recordOf, sampleClaim} from './claim_draft.mjs';
import {begin, change, handoff} from './revision_session.mjs';
import {parseJson} from './reading.mjs';

export const examples = new Map([
  ['citations', 'use-citations.json'],
  ['brake', 'revision-brake.json'],
  ['pickup', 'reading-pickup.json'],
  ['deleted', 'reading-pickup.json'],
  ['adapter', 'response-adapter.json'],
]);

export function examplePair(id, source) {
  let record, later;
  if (id === 'citations' || id === 'brake') {
    record = parseClaimRecord(source);
    later = record;
  } else if (id === 'deleted') {
    const bundle = parseJson(source), {schema, before, current} = bundle;
    const text = table => serializeClaim(recordOf({schema, before, current: table}, sampleClaim('pickup')));
    const full = text(current), reduced = text(before);
    const first = begin(full, '怀疑', '演示第一轮，保留完整五行。', 1);
    let next = begin(full, '还不确定', '演示第二轮，删去两条记录再交接。', 1);
    next = change(next, {type: 'reconsider', text: reduced});
    next = change(next, {type: 'endorse', actor: '乙'});
    return {reviewText: handoff([first, change(next, {type: 'execute'})]), evidenceText: reduced};
  } else if (id === 'pickup') {
    record = recordOf(parseJson(source), sampleClaim('pickup'));
    later = {...record, sentence: '只有「码有效」，才「现在能取件」。'};
  } else if (id === 'adapter') {
    // The adapter example presents a signal arriving earlier. Reverse
    // the two tables to see what happens when the reply becomes late.
    const {schema, before, current} = parseJson(source);
    record = recordOf({schema, before: current, current: before}, {
      sentence: '只要「电脑用 USB-C 输出」且「投影仪用 HDMI 输入」，就能选「USB-C 转 HDMI」。',
      meaning: 'c_hdmi',
    });
    later = record;
  } else throw new TypeError('找不到这个例子。');
  const {schema, before} = record.bundle;
  const old = serializeClaim({...record, bundle: {schema, before, current: before}});
  let round = begin(old, '接受', '公开演示用的模拟清单，供下一人复查。', 2);
  for (const actor of ['甲', '乙']) round = change(round, {type: 'endorse', actor});
  return {reviewText: handoff([change(round, {type: 'execute'})]), evidenceText: serializeClaim(later)};
}
