import assert from 'node:assert/strict';
import test from 'node:test';
import {allLaws, bridge} from '../web/across_bridge.mjs';
import {slotLaw} from '../web/across_slot.mjs';
import {walk, worlds} from '../web/across_world.mjs';
import {buildForm} from '../web/word_form.mjs';

test('二格末读的全部旧律都译到三拍。若空位还能填进一拍，叠就不再等于做一次', () => {
  const {machine, learned} = buildForm(2, 0);
  const source = learned.classes.map(([s]) => machine.step[s].map(t => learned.of[t]));
  const clock = worlds.get('三拍');
  const mapping = [[2, 0], [2, 1], [2, 0], [2, 1], [2]];
  const translated = clock.step.map((_, s) => mapping.map(path => walk(clock, path, s)));
  assert.equal(bridge(source, translated).onto, true);
  assert.deepEqual(allLaws(source, translated), {ok: true, count: 4});
  for (const table of [source, translated]) {
    assert.deepEqual(slotLaw(table, 2), {ok: true, count: 4});
  }
  assert.deepEqual(slotLaw(clock.step, 2), {ok: false, path: [0], start: 0, once: 1, repeated: 2});
  // Three rotations and three resets. 64 is 1 modulo 3.
  assert.deepEqual(slotLaw(clock.step, 64), {ok: true, count: 6});
});

test('两个动作单独都满足，连起来才失效。不能漏掉从零走不到的起点', () => {
  const step = [[0, 0], [1, 2], [0, 2]];
  for (const a of [0, 1]) {
    assert.deepEqual(slotLaw(step.map(row => [row[a]]), 2), {ok: true, count: 2});
  }
  assert.deepEqual(slotLaw(step, 2), {ok: false, path: [0, 1], start: 1, once: 2, repeated: 0});
});

test('只有空词也有一种作用。次数越界和作用超预算都明确停下', () => {
  assert.deepEqual(slotLaw([[], []], 2), {ok: true, count: 1});
  assert.deepEqual(slotLaw([[1], [0]], 1), {ok: true, count: 2});
  for (const r of [0, 65, 1.5, '2', NaN]) assert.throws(() => slotLaw([[]], r), RangeError);
  // A cycle and an adjacent swap generate all 7! permutations.
  const step = Array.from({length: 7}, (_, s) => [(s + 1) % 7, s < 2 ? 1 - s : s]);
  assert.throws(() => slotLaw(step, 1), {name: 'RangeError', message: /1024/});
});
