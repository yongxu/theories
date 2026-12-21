import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {spawnSync} from 'node:child_process';
import {mkdtempSync, readFileSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import test from 'node:test';
import {fileURLToPath} from 'node:url';
import {recordOf, sampleClaim} from '../web/claim_draft.mjs';
import {resolveClaim, serializeClaim} from '../web/claim_record.mjs';
import {bindClaim} from '../web/claim_trace.mjs';
import {claimWenz, emitClaim} from '../web/claim_wenz.mjs';

const cli = fileURLToPath(new URL('../target/debug/wen_m0', import.meta.url));
const sample = name => JSON.parse(readFileSync(new URL(`../web/${name}.json`, import.meta.url))).current;
const pickup = {mode: 'if', columns: ['valid', 'here'], action: null};

test('进店五稿分别核对浏览器生成的证明、Lean 布尔重算和《文》核验', async t => {
  const dir = mkdtempSync(join(tmpdir(), 'claim-doors-'));
  t.after(() => rmSync(dir, {recursive: true, force: true}));
  const script = fileURLToPath(new URL('../bridges/replay_claim.mjs', import.meta.url));
  const bundle = JSON.parse(readFileSync(new URL('../web/reading-doors.json', import.meta.url)));
  const changed = structuredClone(bundle);
  changed.current.question = '推着婴儿车，现在不能进店吗？';
  for (const row of changed.current.rows) row.answer = !row.answer;
  const negative = '只要「西门开」，就「不能进店」。';
  const cases = [
    [bundle, '只要「西门开」，就「能进店」。', '能进店', ['repair']],
    [bundle, '只有「西门开」，才「能进店」。', '能进店', []],
    [bundle, '只要「西门开」且「坡道可用」，就「能进店」。', '能进店', []],
    [bundle, negative, '不能进店', ['repair']],
    [changed, negative, '不能进店', ['both', 'west_only']],
  ];
  const reports = [];
  for (const [i, [tables, sentence, meaning, counter]] of cases.entries()) {
    const record = {schema: 'wen-claim-v1', bundle: tables, meaning, sentence};
    const {source} = await bindClaim(record, resolveClaim(record));
    const input = i + '.json', file = i + '.wenz';
    writeFileSync(join(dir, input), serializeClaim(record));
    writeFileSync(join(dir, file), source);
    const run = spawnSync(process.execPath, ['--no-maglev', script, '--input-json', input,
      '--previous-json', '0.json', '--check-wenz', file, '--lean', '--wen'], {cwd: dir, encoding: 'utf8'});
    assert.equal(run.status, 0, run.stderr);
    const report = JSON.parse(run.stdout);
    assert.ok(report.leanChecked);
    assert.equal(report.matchedWenz, file);
    assert.equal(report.wenUnit.sourceSha256, createHash('sha256').update(source).digest('hex'));
    assert.deepEqual(report.result.counterexamples, counter);
    reports.push(report);
  }
  assert.match(reports[3].warning, /5 行/);
  assert.equal(reports[0].wenUnit.root, reports[3].wenUnit.root);
  assert.equal(new Set(reports.map(r => r.trace.recordSha256)).size, 5);
});

function check(text, item = '行1判定', reject = false) {
  const folder = mkdtempSync(join(tmpdir(), 'claim-wenz-'));
  try {
    const file = join(folder, 'check.wenz');
    writeFileSync(file, text);
    const run = spawnSync(cli, ['explain', '--wenz', file, '--item', item,
      '--split', '0', '--render', 'zh', '--json'], {encoding: 'utf8'});
    if (run.error) throw run.error;
    if (reject) {
      assert.equal(run.status, 1);
      assert.match(run.stderr, /TypeMismatch/);
      return;
    }
    assert.equal(run.status, 0, run.stderr);
    const result = JSON.parse(run.stdout);
    assert.equal(result.wall_bits, 0);
    assert.equal(result.telescope_len, 0);
    return result.wenz_zh;
  } finally {
    rmSync(folder, {recursive: true, force: true});
  }
}

function decisions(checked) {
  return [...checked.matchAll(/^\(出 律 藏 行(\d+)判定 \(理\) \(\) : (.+) :=/gmu)]
    .map(([, index, type]) => ({index: Number(index), refuted: type.startsWith('(非 ')}));
}

test('行动表的两个方向各有反例，双向逐行证明并保留正例', () => {
  const table = sample('response-rehearsal');
  for (const [mode, failures] of [['if', [3]], ['onlyIf', [2]], ['iff', [2, 3]]]) {
    const rule = {mode, columns: ['early'], action: 'noon'};
    const {source: text, counterexamples} = emitClaim(table, rule);
    assert.equal(claimWenz(table, rule), text);
    assert.deepEqual(counterexamples, failures.map(n => table.rows[n - 1].id));
    assert.match(text, /行2（b）  early=否  ok\[noon\]=是/u);
    const checked = check(text);
    assert.deepEqual(decisions(checked), [1, 2, 3].map(index => ({index, refuted: failures.includes(index)})));
    if (mode !== 'onlyIf') assert.match(checked, /\(箭 行1条件 行1结果\)/u);
    if (mode !== 'if') assert.match(checked, /\(箭 行1结果 行1条件\)/u);
  }
});

test('合取保留原值与次序，查第一行也会拒绝另一行的失效证明', () => {
  const table = sample('reading-pickup');
  const {source: text, counterexamples} = emitClaim(table, pickup);
  assert.deepEqual(counterexamples, ['down']);
  assert.match(text, /行4（early）  valid=是 here=否  answer=否/u);
  assert.match(text, /行4条件 .*\(然合 真然 假然\)/u);
  const checked = check(text);
  assert.deepEqual(decisions(checked).filter(d => d.refuted).map(d => d.index), [5]);
  const corrupt = text.replace('行5结果 (理) () : 理境 := (然真 假然)',
    '行5结果 (理) () : 理境 := (然真 真然)');
  assert.notEqual(corrupt, text);
  check(corrupt, '行1判定', true);
});

test('选中未知值或空合取即拒绝，未选列和未选行动不参与投影', () => {
  const table = sample('reading-pickup');
  assert.throws(() => claimWenz(table, {...pickup, columns: []}), TypeError);
  assert.throws(() => claimWenz(table, {...pickup, mode: 'unless'}), TypeError);
  table.rows[0].values.ready = null;
  const original = claimWenz(table, pickup);
  table.rows[0].values.here = null; // valid=false still cannot mask a missing input.
  assert.throws(() => claimWenz(table, pickup), /route.*here/u);
  table.rows[0].values.here = false;
  assert.equal(claimWenz(table, pickup), original);
  table.rows[0].answer = null;
  assert.throws(() => claimWenz(table, pickup), /route.*answer/u);
  const action = sample('response-rehearsal');
  const rule = {mode: 'onlyIf', columns: ['early'], action: 'noon'};
  action.rows[1].ok.morning = null;
  assert.doesNotThrow(() => claimWenz(action, rule));
  action.rows[1].ok.noon = null;
  assert.throws(() => claimWenz(action, rule), /noon/u);
});

test('任意文字不进入源码，连注释也只含校验过的编号', () => {
  const table = sample('reading-pickup');
  const text = claimWenz(table, pickup);
  const attack = '诱导\r\n)\n(子 偷加 (出 用 立 新据 (验) () : 空))\n;\0\u2028\u202e';
  table.question = table.rows[0].label = table.columns[0].label = attack;
  assert.equal(claimWenz(table, pickup), text);
  table.rows[0].id = 'r' + attack;
  assert.throws(() => claimWenz(table, pickup), TypeError);
});

test('现表上限 128 行、12 条件的双向命题可核至最后一行', () => {
  const columns = Array.from({length: 12}, (_, i) => 'v' + i);
  const table = sample('reading-pickup');
  table.columns = columns.map(id => ({id, label: id}));
  table.visible = [];
  table.rows = Array.from({length: 128}, (_, i) => ({
    id: 'r' + i, label: String(i),
    values: Object.fromEntries(columns.map((id, j) => [id, i % 3 !== 0 || j !== 11])),
    answer: i % 2 === 0,
  }));
  const text = claimWenz(table, {mode: 'iff', columns, action: null});
  const rows = decisions(check(text, '行128判定'));
  assert.equal(rows.length, 128);
  assert.equal(rows.at(-1).index, 128);
});


test('同一份交接在 Lean 与《文》逐行核对，核验摘要对应写出的源码', t => {
  const dir = mkdtempSync(join(tmpdir(), 'claim-join-'));
  t.after(() => rmSync(dir, {recursive: true, force: true}));
  const bundle = JSON.parse(readFileSync(new URL('../web/reading-pickup.json', import.meta.url)));
  const input = join(dir, 'in.json'), output = join(dir, 'out.wenz');
  writeFileSync(input, serializeClaim(recordOf(bundle, sampleClaim('pickup'))));
  const script = fileURLToPath(new URL('../bridges/replay_claim.mjs', import.meta.url));
  const checked = spawnSync(process.execPath, ['--no-maglev', script, '--input-json', input,
    '--lean', '--wen', '--wenz-out', output], {cwd: dir, encoding: 'utf8'});
  assert.equal(checked.status, 0, checked.stderr);
  const report = JSON.parse(checked.stdout);
  assert.equal(report.leanChecked, true);
  assert.deepEqual(report.result.counterexamples, ['early', 'down']);
  assert.equal(report.wenUnit.sourceSha256, createHash('sha256').update(readFileSync(output)).digest('hex'));
  const failures = decisions(check(readFileSync(output, 'utf8'))).filter(r => r.refuted);
  assert.deepEqual(failures.map(r => bundle.current.rows[r.index - 1].id), report.result.counterexamples);
});
