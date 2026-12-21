import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import test from 'node:test';
import {fileURLToPath} from 'node:url';
import {serializeClaim, parseClaimRecord} from '../web/claim_record.mjs';
import {begin, change, handoff} from '../web/revision_session.mjs';

const cli = fileURLToPath(new URL('../bridges/use_review.mjs', import.meta.url));
const {before, current} = JSON.parse(readFileSync(new URL('../web/reading-pickup.json', import.meta.url)));
const original = '只要「码有效」，就「现在能取件」。';
function claim(table, sentence = original) {
  return serializeClaim({schema: 'wen-claim-v1', sentence, meaning: '现在能取件',
    bundle: {schema: 'dao-reading-v1', before: table, current: table}});
}
const first = begin(claim(before), '接受', '准备取件', 1);
const signed = change(first, {type: 'endorse', actor: '乙'});
const reviewText = handoff([change(signed, {type: 'execute'})]);

function setup(t) {
  const dir = mkdtempSync(join(tmpdir(), 'use-review-'));
  t.after(() => rmSync(dir, {recursive: true, force: true}));
  writeFileSync(join(dir, 'review'), reviewText);
  function run(evidence, status, ...options) {
    writeFileSync(join(dir, 'today'), evidence);
    const result = spawnSync(process.execPath, ['--no-maglev', cli,
      '--review', 'review', '--evidence', 'today', ...options], {cwd: dir, encoding: 'utf8'});
    assert.equal(result.status, status, result.stderr || result.stdout);
    assert.equal(status === 2 ? result.stdout : result.stderr, '');
    return JSON.parse(status === 2 ? result.stderr : result.stdout);
  }
  return {dir, run};
}

test('旧支持行不变，新句也成立，仍旧逐行反驳原话。导出只含原句与两版材料', t => {
  const {dir, run} = setup(t);
  const evidence = claim(current, '只有「码有效」，才「现在能取件」。');
  const result = run(evidence, 1, '--out', 'again');
  assert.deepEqual(result.blockers, ['refuted']);
  assert.equal(result.candidate.kind, 'holds');
  assert.equal(result.original.source, 'review.current');
  assert.equal(result.replay.source, 'evidence.current');
  assert.deepEqual(result.replay.rule.columns, ['valid']);
  assert.equal(result.sentenceChanged, true);
  assert.equal(result.replay.sentence, original);
  assert.deepEqual(result.checkRows, ['pickup']);
  assert.deepEqual(result.replay.support, result.checkRows);
  assert.deepEqual(result.replay.counterexamples, ['early', 'down']);
  assert.deepEqual(result.omitted, result.added);
  assert.deepEqual(result.omitted, ['early', 'down']);
  assert.equal(result.out, 'again');
  const record = parseClaimRecord(readFileSync(join(dir, 'again'), 'utf8'));
  assert.equal(record.sentence, original);
  assert.deepEqual(record.bundle, {schema: 'dao-reading-v1', before, current});
});

test('不指定输出只读，保留表内成立与缺消息、删行、待核、空真的差别', t => {
  const {dir, run} = setup(t);
  assert.deepEqual(run(claim(before), 0).blockers, []);
  const hidden = run(claim({...before, visible: []}), 1);
  assert.equal(hidden.disposition, 'holds');
  assert.deepEqual(hidden.hidden, ['valid']);
  assert.deepEqual(hidden.blockers, ['hidden']);
  const lost = run(claim({...before, rows: before.rows.slice(1)}), 1);
  assert.equal(lost.disposition, 'holds');
  assert.deepEqual(lost.lost, ['route']);
  assert.deepEqual(lost.blockers, ['lost']);
  const changed = structuredClone(before);
  changed.rows[1].answer = null;
  assert.equal(run(claim(changed), 1).disposition, 'pending');
  changed.rows[1].values.valid = false;
  assert.equal(run(claim(changed), 1).disposition, 'vacuous');
  assert.deepEqual(readdirSync(dir).sort(), ['review', 'today']);
});

test('语境改变须重新确认，拒收伪改清单，绝不覆盖任何现有文件', t => {
  const {dir, run} = setup(t);
  const mismatch = run(claim({...before, observer: '另一人'}), 1, '--out', 'again');
  assert.equal(mismatch.disposition, 'rebind');
  assert.deepEqual(mismatch.blockers, ['rebind']);
  assert.equal(mismatch.replay, null);
  assert.equal(mismatch.out, null);
  const evidence = claim(before);
  for (const path of ['review', 'today']) {
    assert.match(run(evidence, 2, '--out', path).error, /已存在/);
    assert.equal(readFileSync(join(dir, path), 'utf8'), path === 'review' ? reviewText : evidence);
  }
  assert.match(run(evidence, 2, '--out', 'again', '--out', 'other').error, /用法/);
  const invalid = JSON.parse(reviewText);
  invalid.list.checkRows = [];
  writeFileSync(join(dir, 'review'), JSON.stringify(invalid));
  assert.match(run(evidence, 2, '--out', 'again').error, /清单/);
  assert.deepEqual(readdirSync(dir).sort(), ['review', 'today']);
});

test('首次缩表就保留原清单，旧单句自述的五行只供追查，两者均不另写待核稿', t => {
  const {dir, run} = setup(t);
  const needed = '只有「码有效」，才「现在能取件」。';
  const issue = text => {
    const draft = begin(text, '接受', '查', 1);
    const done = change(change(draft, {type: 'endorse', actor: '甲'}), {type: 'execute'});
    writeFileSync(join(dir, 'review'), handoff([done]));
  };
  issue(claim(current, needed));
  const result = run(claim(before), 1, '--out', 'again');
  assert.deepEqual(result.blockers, ['lost']);
  assert.deepEqual(result.lost, ['early', 'down']);
  assert.equal(result.replay.kind, 'holds');
  assert.equal(result.out, null);
  assert.match(result.nextStep, /打开原清单.*用新材料复核/);

  const old = parseClaimRecord(claim(before));
  old.bundle.before = current;
  issue(serializeClaim(old));
  const loose = run(claim(before), 1, '--out', 'loose');
  assert.deepEqual(loose.blockers, ['leads']);
  assert.deepEqual(loose.pastGaps, []);
  assert.deepEqual(loose.leads.map(g => g.id), result.lost);
  assert.deepEqual(loose.replay.counterexamples, []);
  assert.equal(loose.out, null);
  assert.match(loose.nextStep, /索取原件/);
  assert.deepEqual(readdirSync(dir).sort(), ['review', 'today']);
});

test('缩表重发时，退回旧稿核对，不能再导出看不见历史缺行的两表文件', t => {
  const {dir, run} = setup(t);
  const old = begin(claim(current), '怀疑', '查现场', 1);
  const latest = change(old, {type: 'reconsider', text: claim(before)});
  const executed = change(change(latest, {type: 'endorse', actor: '丙'}), {type: 'execute'});
  writeFileSync(join(dir, 'review'), handoff([executed]));
  const result = run(claim(before), 1, '--out', 'again');
  assert.equal(result.disposition, 'holds');
  assert.deepEqual(result.lost, []);
  assert.deepEqual(result.blockers, ['history']);
  assert.deepEqual(result.pastGaps.map(g => [g.version, g.id, g.kind]),
    [[1, 'early', 'refuted'], [1, 'down', 'refuted']]);
  assert.equal(result.out, null);
  assert.deepEqual(readdirSync(dir).sort(), ['review', 'today']);
});
