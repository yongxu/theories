import assert from 'node:assert/strict';
import test from 'node:test';
import {timingNote} from '../web/choice_time.mjs';

const views = (late, early) => ({late: {kind: late}, early: {kind: early}});
const minutes = {left: '5', wait: '3', act: '2'};

test('a useful message can arrive exactly in time, or a minute too late', () => {
  assert.equal(timingNote(views('blocked', 'rule'), minutes),
    '按所填时间，最多能等 3 分钟。等到消息再行动，时间刚好，表内有保证。不等消息，表内没有兼顾所有情形的选法。');
  assert.equal(timingNote(views('rule', 'pending'), {...minutes, wait: '4'}),
    '按所填时间，最多能等 3 分钟。等到消息再行动会超时 1 分钟。不等消息，表内有保证。');
  assert.match(timingNote(views('pending', 'rule'), {...minutes, wait: '4'}), /不等消息，.*待核对/);
});

test('both choices require a rule and enough time, including zero minutes', () => {
  const kinds = ['rule', 'pending', 'blocked'];
  for (const late of kinds) for (const early of kinds) {
    for (let left = 0; left <= 3; left++) for (let wait = 0; wait <= 3; wait++) for (let act = 0; act <= 3; act++) {
      const note = timingNote(views(late, early), {left: String(left), wait: String(wait), act: String(act)});
      if (act > left) {
        assert.match(note, /即使不等消息也会超时/);
        assert.doesNotMatch(note, /最多能等|有保证/);
        continue;
      }
      const [, after, now] = note.split('。');
      assert.equal(after.includes('超时'), wait + act > left);
      assert.equal(after.includes('有保证'), wait + act <= left && early === 'rule');
      assert.equal(after.includes('待核对'), wait + act <= left && early === 'pending');
      assert.equal(now.includes('有保证'), late === 'rule');
      assert.equal(now.includes('待核对'), late === 'pending');
    }
  }
});

test('never infer a blank or coerce signs, whitespace, fractions or non-text input', () => {
  const pair = views('rule', 'rule');
  assert.doesNotMatch(timingNote(pair, {left: '', wait: '', act: ''}), /\d|有保证/);
  for (const key of Object.keys(minutes)) {
    assert.match(timingNote(pair, {...minutes, [key]: ''}), /请补上/);
    for (const invalid of [' ', ' 1', '1\n', '+1', '-0', '1.0', '1e2', '０', '0x10', '1000001', 0, null]) {
      assert.match(timingNote(pair, {...minutes, [key]: invalid}), /只写数字/);
    }
    assert.doesNotMatch(timingNote(pair, {...minutes, [key]: '1000000'}), /请填/);
  }
});
