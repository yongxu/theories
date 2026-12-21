import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {parseClaimRecord, projectClaim, resolveClaim, serializeClaim} from '../web/claim_record.mjs';
import {maxBytes} from '../web/reading.mjs';

const sample = name => JSON.parse(readFileSync(new URL(`../web/${name}.json`, import.meta.url), 'utf8'));
const pickup = () => ({
  schema: 'wen-claim-v1', bundle: sample('reading-pickup'),
  sentence: '只要「码有效」且「已到站」，就「现在能取件」。', meaning: '现在能取件',
});
const rehearsal = () => ({
  schema: 'wen-claim-v1', bundle: sample('response-rehearsal'),
  sentence: '只有「早上能排练」，才「中午」。', meaning: 'noon',
});

test('原句逐字往返，导出只含输入，按现表与句中条件次序重建', () => {
  const record = pickup();
  record.sentence = '  只要 「码有效」 且「已到站」, 就「现在能取件」 \n';
  record.bundle.before.columns[0].label = '昨天已到站';
  record.bundle.current.rows[0].values.ready = null;
  const original = structuredClone(record);
  const text = serializeClaim(record);
  const {binding, ...inputs} = JSON.parse(text);
  assert.deepEqual(inputs, original);
  const {question, observer, scope} = record.bundle.current;
  assert.deepEqual(binding, {question, observer, scope, columns: ['valid', 'here'], action: null});
  const loaded = parseClaimRecord(text);
  const rule = resolveClaim(loaded);
  assert.deepEqual(rule, {mode: 'if', columns: ['valid', 'here'], action: null});
  assert.deepEqual(projectClaim(loaded.bundle.current, rule), {
    mode: 'if', rows: [
      {id: 'route', conditions: [false, false], outcome: false},
      {id: 'pickup', conditions: [true, true], outcome: true},
      {id: 'expired', conditions: [false, true], outcome: false},
      {id: 'early', conditions: [true, false], outcome: false},
      {id: 'down', conditions: [true, true], outcome: false},
    ],
  });
  assert.deepEqual(record, original);
  loaded.sentence = '「现在能取件」当且仅当「码有效」。';
  assert.deepEqual(resolveClaim(loaded), {mode: 'iff', columns: ['valid'], action: null});
});

test('行动逐字对应所选编号，未选行动的空格和不可见条件不妨碍核对', () => {
  const record = rehearsal();
  record.bundle.current.rows[0].ok.morning = null;
  const loaded = parseClaimRecord(serializeClaim(record));
  const rule = resolveClaim(loaded);
  assert.deepEqual(rule, {mode: 'onlyIf', columns: ['early'], action: 'noon'});
  assert.deepEqual(projectClaim(loaded.bundle.current, rule), {
    mode: 'onlyIf', rows: [
      {id: 'a', conditions: [true], outcome: true},
      {id: 'b', conditions: [false], outcome: true},
      {id: 'c', conditions: [true], outcome: false},
    ],
  });
  assert.throws(() => resolveClaim({...record, meaning: 'morning'}), /中午.*早上/);
  assert.throws(() => resolveClaim({...record, meaning: '中午'}), /行动编号/);
  record.bundle.current.actions[1].label = '正午';
  assert.throws(() => resolveClaim(record), /中午.*行动/);
  record.bundle.current.actions[1].label = record.bundle.current.actions[0].label = '中午';
  assert.throws(() => resolveClaim(record), /中午.*重名.*morning.*noon/);
});

test('不从问句猜肯定含义，不按旧表、近似词或第一个同名列代选', () => {
  const record = pickup();
  for (const meaning of ['现在能取件 ', '今天能取件', true, null]) {
    assert.throws(() => resolveClaim({...record, meaning}), /答案.*现在能取件/);
  }
  record.bundle.current.columns[0].label = '已到站 ';
  assert.throws(() => resolveClaim(record), /已到站.*条件列/);
  record.bundle.current.columns[0].label = record.bundle.current.columns[2].label = '已到站';
  assert.throws(() => resolveClaim(record), /已到站.*重名.*here.*ready/);
  assert.throws(() => resolveClaim({...record, sentence: '只有「码有效」，就「现在能取件」。'}),
    error => error instanceof SyntaxError && error.start === 8 && /只有.*才/.test(error.message));
});

test('原句允许带空格交接，布尔投影不能跳过未知行，即使另一个条件已为假', () => {
  for (const [record, clear, message] of [
    [pickup(), row => row.values.here = null, /途中.*route.*已到站.*here/],
    [pickup(), row => row.answer = null, /途中.*route.*答案/],
    [rehearsal(), row => row.ok.noon = null, /名单甲.*中午.*noon/],
  ]) {
    clear(record.bundle.current.rows[0]);
    const loaded = parseClaimRecord(serializeClaim(record));
    const rule = resolveClaim(loaded);
    assert.throws(() => projectClaim(loaded.bundle.current, rule), message);
  }
});

test('两版输入都须合格，拒绝夹带判定、无效版本与缺项', () => {
  for (const change of [
    r => r.schema = 'wen-claim-v2', r => delete r.meaning, r => r.mode = 'iff',
    r => r.rule = {action: null}, r => r.sentence = false, r => r.bundle = null,
    r => r.bundle.schema = 'unknown', r => r.bundle.before.rows[0].answer = 0,
    r => r.bundle.current.rows[0].values.ready = 'true',
    r => r.bundle.current.rows[0].outcome = false,
  ]) {
    const record = pickup();
    change(record);
    assert.throws(() => resolveClaim(record));
    assert.throws(() => serializeClaim(record));
    assert.throws(() => parseClaimRecord(JSON.stringify(record)));
  }
  const action = rehearsal();
  delete action.bundle.current.rows[0].ok.evening;
  assert.throws(() => resolveClaim(action), /current.rows\[0\].ok/);
});

test('嵌套键和转义后的重名键也拒收，大小按整份文件的 UTF-8 字节计', () => {
  const record = pickup();
  const text = serializeClaim(record);
  assert.throws(() => parseClaimRecord('{'), /JSON/);
  assert.throws(() => parseClaimRecord(text.replace('"answer":', '"\\u0061nswer":true,"answer":')), /重复/);
  assert.throws(() => parseClaimRecord(text.replace('"meaning":', '"meaning":"伪造","meaning":')), /重复/);
  const full = text + ' '.repeat(maxBytes - Buffer.byteLength(text));
  assert.deepEqual(parseClaimRecord(full), record);
  assert.throws(() => parseClaimRecord(full + ' '), /1 MiB/);
  record.sentence += ' '.repeat(maxBytes - Buffer.byteLength(text) + 1);
  assert.throws(() => serializeClaim(record), /1 MiB/);
});


test('单独换问、换观察者、改范围、调换列名和删除确认记录都会阻止重放', () => {
  const text = serializeClaim(pickup());
  for (const edit of [
    r => r.bundle.current.question = '今天关门前能取吗？',
    r => r.bundle.current.observer = '站点工作人员',
    r => r.bundle.current.scope = '下午还可以换发新码',
    r => r.binding.columns.reverse(),
    r => r.binding.extra = '旧判断',
    r => delete r.binding,
    r => {
      const [a, b] = r.bundle.current.columns;
      [a.label, b.label] = [b.label, a.label];
    },
  ]) {
    const wire = JSON.parse(text);
    edit(wire);
    assert.throws(() => parseClaimRecord(JSON.stringify(wire)), /确认/);
  }
  const wire = JSON.parse(text);
  wire.bundle.current.rows[0].answer = true;
  assert.equal(parseClaimRecord(JSON.stringify(wire)).bundle.current.rows[0].answer, true);
});
