import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {alternatives, parseJson} from '../web/reading.mjs';
import {
  appendCase, differentAnswers, editContext, engine, itemLabel, reconsider, setAction, workingSignals,
} from '../web/reading_edits.mjs';

function reopen(bundle) {
  const text = engine(bundle).serializeBundle(bundle);
  return engine(parseJson(text)).parseBundle(text);
}

const fixture = file => reopen(parseJson(readFileSync(new URL('../web/' + file + '.json', import.meta.url), 'utf8')));

test('an advance code and a broken locker both defeat the old pickup rule', () => {
  const b = fixture('reading-pickup');
  const report = engine(b).evaluate(b);
  assert.deepEqual(report.replay.filter(r => r.status === 'wrong').map(r => r.id), ['early', 'down']);
  assert.deepEqual(alternatives(b.current), [['here', 'valid', 'ready']]);
  b.current.visible = ['valid', 'ready', 'here'];
  assert.equal(engine(b).evaluate(b).current.kind, 'rule');
});

test('ask about today instead of now, then hand off a genuine difference in supplied answers', () => {
  const {current} = fixture('reading-pickup');
  const b = reconsider(current, '今天关门前能取吗？', '过期后今天会补发。');
  assert.ok(b.current.rows.every(r => r.answer === null));
  b.current.rows[2].answer = true;
  assert.deepEqual(differentAnswers(reopen(b)), [{id: 'expired', old: false, now: true, action: null}]);
  assert.equal(current.rows[2].answer, false);
  assert.ok(engine(b).evaluate(b).replay.every(r => r.status === 'changed'));
  for (const edit of [
    t => t.columns[0].label = '已发货', t => t.observer = '快递员',
    t => t.rows[2].values.here = false, t => t.rows[2].values.valid = null, t => t.rows[2].label = '另一次',
  ]) {
    const other = reopen(b);
    edit(other.current);
    assert.deepEqual(differentAnswers(other), []);
  }
});

test('a fourth lineup invalidates the installed pick without invalidating the signal', () => {
  const b = fixture('response-rehearsal');
  assert.deepEqual(workingSignals(b).map(c => c.id), ['early']);
  b.current.visible = ['early'];
  b.before = structuredClone(b.current);
  appendCase(b.current, 'd', '名单丁', b.current.rows[1]);
  const fourth = b.current.rows[3];
  assert.equal(fourth.values.early, false);
  assert.deepEqual(Object.values(fourth.ok), [null, null, null]);
  fourth.ok = {morning: false, noon: false, evening: true};
  const result = engine(b).evaluate(reopen(b));
  assert.equal(result.current.kind, 'rule');
  assert.deepEqual(result.replay[3], {id: 'd', output: 'noon', status: 'wrong'});
  assert.deepEqual(result.current.cells[1].lower, ['evening']);
});

test('compare changed actions even if the original decision was blocked', () => {
  const {current} = fixture('response-rehearsal');
  const b = reconsider(current, '至少两人能来就行吗？', current.scope);
  assert.ok(b.current.rows.every(r => Object.values(r.ok).every(x => x === null)));
  b.current.rows[2].ok.noon = true;
  assert.deepEqual(engine(b).evaluate(b).replay, []);
  assert.deepEqual(differentAnswers(reopen(b)), [{id: 'c', old: false, now: true, action: 'noon'}]);
  setAction(b.current, 'noon', '早上');
  assert.equal(b.current.rows[2].ok.noon, null);
  assert.notEqual(itemLabel(b.current.actions, 'morning'), itemLabel(b.current.actions, 'noon'));
  b.current.rows[2].ok.noon = true;
  assert.deepEqual(differentAnswers(b), []);
  setAction(b.current, 'noon', null);
  assert.ok(reopen(b).current.rows.every(r => !Object.hasOwn(r.ok, 'noon')));
  editContext(b.current, {...b.current, question: '谁能参加？'}, true);
  assert.ok(b.current.rows.every(r => Object.values(r.ok).every(x => x === null)));
});
