import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {fromQuestion, recordOf, sampleClaim} from '../web/claim_draft.mjs';
import {story} from '../web/writing_story.mjs';

const fixture = file => JSON.parse(readFileSync(new URL('../web/' + file + '.json', import.meta.url), 'utf8'));
function write(question, sentence) {
  const {bundle, draft} = fromQuestion(question, sentence);
  return recordOf(bundle, draft);
}

test('quote the actual words without granting the proposed reading the whole question', () => {
  const record = write('书还在，今天一定能借回家吗？', '只要「书在馆」，就「能借到书」。');
  const original = structuredClone(record);
  const text = story(record);
  assert.deepEqual(record, original);
  assert.ok(text.includes(record.bundle.current.question) && text.includes(record.sentence));
  assert.match(text, /范围仍未定/);
  assert.match(text, /谁来判断仍未定/);
  assert.match(text, /第一种情形.*待核.*书在馆.*能借到书/);
  assert.match(text, /不能说明因果.*没有检验真人/);
  assert.ok(text.split('\n\n').length >= 3);
});

test('a refutation takes priority over an earlier blank, and a split names both rows', () => {
  const bundle = fixture('reading-pickup');
  bundle.current.rows[0].values.valid = null;
  const text = story(recordOf(bundle, sampleClaim('pickup')));
  assert.match(text, /2 行反例.*1 行待核.*第 04 行「先发码，件未到」.*现在能取件.*不成立/);
  assert.match(text, /收到通知的人.*码有效.*到站，可取.*先发码，件未到.*记录相同.*分别为“是”和“否”/);
  assert.match(text, /共核对现表 5 行.*3 行未展开/);
});

test('a true statement can still fail to tell the customer what to do', () => {
  const bundle = fixture('reading-doors');
  const record = recordOf(bundle, {sentence: '「推车能进店」当且仅当「西门开」且「坡道可用」。', meaning: '推车能进店'});
  const text = story(record);
  assert.match(text, /查两头.*所列情形里成立.*两门都开.*满足全部条件/);
  assert.match(text, /门口的顾客.*两门都开.*双开，坡道封修.*至少会错一行.*坡道可用.*没有列为当时可见/);
  bundle.current.visible.push('ramp');
  const informed = story(record);
  assert.match(informed, /可以据此逐行判别/);
  assert.doesNotMatch(informed, /至少会错|没有列为当时可见/);
});

test('a different present question and a backward implication do not borrow old answers', () => {
  const bundle = fixture('reading-pickup');
  bundle.current.question = '今天能取件吗？';
  bundle.current.rows[2].answer = true;
  const text = story(recordOf(bundle, {sentence: '只有「码有效」，才「今天能取件」。', meaning: '今天能取件'}));
  assert.ok(text.includes(bundle.before.question) && text.includes(bundle.current.question));
  assert.match(text, /从结果倒查.*旧码过期.*今天能取件.*码有效.*否/);
});

test('no confirmed joint occurrence, a constant answer, and missing evidence stay distinct', () => {
  const record = write('下雨就关窗吗？', '只要「下雨」，就「关窗」。');
  const table = record.bundle.current;
  table.rows[0].answer = true;
  const text = story(record);
  assert.match(text, /没有一行能确认.*条件是否全满足还不清楚/);
  assert.match(text, /全是“是”/);
  table.visible = ['c1'];
  assert.match(story(record), /第一种情形.*下雨.*待核.*全是“是”/);
  table.rows.push({id: 'r2', label: '第二种情形', values: {c1: true}, answer: null});
  assert.doesNotMatch(story(record), /全是“是”/);
  assert.match(story(record), /分组核对尚不完整.*还未定/);
});

test('a necessary condition can be present or absent when the outcome is false', () => {
  const record = write('只有在馆才能借到吗？', '只有「书在馆」，才「能借到书」。');
  const table = record.bundle.current;
  table.visible = ['c1'];
  const row = table.rows[0];
  row.answer = false;
  row.values.c1 = true;
  assert.match(story(record), /没有反例.*条件全部满足，答案为“否”/);
  row.values.c1 = false;
  assert.match(story(record), /没有反例.*条件没有全满足，答案为“否”/);
  row.values.c1 = null;
  assert.match(story(record), /书在馆.*待核.*全是“否”/);
});

test('a complete visible subset can decide varying answers, but its failure proves no split', () => {
  const bundle = fixture('reading-doors');
  const table = bundle.current;
  table.visible.push('ramp');
  table.rows[0].values.east = null;
  const record = recordOf(bundle, sampleClaim('access'));
  assert.match(story(record), /东门开.*待核.*只看每行都填全的「西门开」、「坡道可用」.*逐行判别/);
  table.rows.at(-1).values.ramp = null;
  const open = story(record);
  assert.match(open, /分组核对尚不完整.*还未定/);
  assert.doesNotMatch(open, /至少会错|也能按表逐行判别/);
  assert.deepEqual(table.visible, ['east', 'west', 'ramp']);
});

test('an action table and an unresolved meaning are not silently reinterpreted', () => {
  assert.throws(() => story(recordOf(fixture('response-rehearsal'), sampleClaim('rehearsal'))), /行动表/);
  const record = recordOf(fixture('reading-pickup'), sampleClaim('pickup'));
  assert.throws(() => story({...record, meaning: '今天能取件'}), /逐字相同/);
});
