import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {examplePair} from '../web/use_examples.mjs';
import {prepareUse} from '../web/use_review.mjs';
import {reviseClaim} from '../web/revision_claims.mjs';
import {begin, change, handoff} from '../web/revision_session.mjs';
import {citationState, readingCopy} from '../web/citation_copy.mjs';

const sample = file => readFileSync(new URL('../web/' + file, import.meta.url), 'utf8');

test('单行范围中保留五处原行。声明头变化的一处，交给下一人时两版都在', () => {
  const data = JSON.parse(sample('audit-citations.json'));
  const {items} = data;
  assert.equal(items.length, 27);
  assert.equal(items.filter(r => citationState(r) === 'same').length, 5);
  const changed = items.filter(r => citationState(r) === 'changed');
  assert.deepEqual(changed.map(r => r.line), [108]);
  const text = readingCopy(data, [items.indexOf(changed[0])]);
  for (const header of [changed[0].before.header, changed[0].after.header]) assert.ok(text.includes(header));
  const law = items.find(r => r.label === '独 ⊭');
  assert.deepEqual([law.before.line, law.after.line], [174, 163]);
  assert.match(law.after.name, /\.ParamIndep\.notEntails$/);
});

test('票数相同，钥匙条件不同。改成充分条件后，只看票数的接手者仍看不全', () => {
  const {reviewText, evidenceText} = examplePair('brake', sample('revision-brake.json'));
  const first = prepareUse(reviewText, evidenceText);
  assert.equal(first.original.report.kind, 'holds');
  assert.deepEqual(first.omitted, ['v1k0']);
  assert.deepEqual(first.oldList.checkRows, ['v1k1']);
  assert.deepEqual(first.replay.report.support, ['v1k1']);
  assert.deepEqual(first.replay.report.counterexamples, ['v1k0']);
  const text = reviseClaim(first.replayText, '只要「票数达标」且「钥匙在 AI 可写范围之外」，就「允许表决撤销」。');
  const draft = begin(text, '怀疑', '先确认钥匙', 1);
  const signed = change(draft, {type: 'endorse', actor: '甲'});
  const fixed = handoff([change(signed, {type: 'execute'})]);
  const again = prepareUse(fixed, evidenceText);
  assert.equal(again.disposition, 'holds');
  assert.deepEqual(again.blockers, ['hidden']);
  assert.deepEqual(again.hidden, ['isolated']);
  const withKey = JSON.parse(evidenceText);
  withKey.bundle.current.visible.push('isolated');
  assert.deepEqual(prepareUse(fixed, JSON.stringify(withKey)).blockers, []);
});
