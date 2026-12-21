import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {existsSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import test from 'node:test';
import {fileURLToPath} from 'node:url';
import {serializeClaim} from '../web/claim_record.mjs';
import {bindClaim} from '../web/claim_trace.mjs';

const cli = fileURLToPath(new URL('../bridges/replay_claim.mjs', import.meta.url));
const example = name => JSON.parse(readFileSync(new URL('../web/' + name, import.meta.url), 'utf8'));
const doors = () => ({
  schema: 'wen-claim-v1', bundle: example('reading-doors.json'),
  sentence: '只要「西门开」，就「能进店」。', meaning: '能进店',
});

function setup(t, record, change) {
  const dir = mkdtempSync(join(tmpdir(), 'test-claim-'));
  t.after(() => rmSync(dir, {recursive: true, force: true}));
  const wire = JSON.parse(serializeClaim(record));
  change?.(wire);
  writeFileSync(join(dir, 'record.json'), JSON.stringify(wire));
  // Limit PATH to the scratch directory. These tests never run the real Lean compiler.
  const run = (...args) => spawnSync(process.execPath,
    ['--no-maglev', cli, '--input-json', 'record.json', ...args],
    {cwd: dir, env: {PATH: dir, TMPDIR: dir}, encoding: 'utf8'});
  return {dir, run, out: join(dir, 'claim.wenz')};
}

function readReport(run) {
  assert.equal(run.status, 0, run.stderr);
  return JSON.parse(run.stdout);
}

test('recompute the current claim and keep its context, with no implicit export or Lean run', t => {
  const record = doors();
  const {dir, run} = setup(t, record);
  const report = readReport(run());
  for (const key of ['question', 'observer', 'scope', 'columns']) {
    assert.deepEqual(report.current[key], record.bundle.current[key]);
  }
  assert.deepEqual(report.rule, {mode: 'if', columns: ['west'], action: null});
  assert.equal(report.sentence, record.sentence);
  assert.equal(report.result.kind, 'refuted');
  assert.deepEqual(report.result.counterexamples, ['repair']);
  assert.deepEqual(report.result.support, ['both', 'west_only']);
  assert.equal(report.leanChecked, false);
  assert.equal(report.wenzOut, null);
  assert.deepEqual(readdirSync(dir), ['record.json']);
});

test('resolve the chosen action in an action table', t => {
  const {run} = setup(t, {
    schema: 'wen-claim-v1', bundle: example('response-rehearsal.json'),
    sentence: '只有「早上能排练」，才「中午」。', meaning: 'noon',
  });
  const report = readReport(run());
  assert.equal(report.rule.action, 'noon');
  assert.deepEqual(report.result.counterexamples, ['b']);
});

test('write the shared generator output once and never overwrite files', async t => {
  const record = doors();
  record.sentence = '只要「西门开」且「坡道可用」，就「能进店」。';
  const {dir, run, out} = setup(t, record);
  const report = readReport(run('--wenz-out', 'claim.wenz'));
  assert.equal(report.result.kind, 'holds');
  assert.equal(readFileSync(out, 'utf8'), (await bindClaim(record, report.rule)).source);
  writeFileSync(out, '保留我的改动');
  const refused = run('--wenz-out', 'claim.wenz');
  assert.notEqual(refused.status, 0);
  assert.match(refused.stderr, /已存在/);
  assert.equal(readFileSync(out, 'utf8'), '保留我的改动');
  assert.deepEqual(readdirSync(dir).sort(), ['claim.wenz', 'record.json']);
});

test('changing the gloss without revisiting answers cannot reuse a paired proof', t => {
  const first = doors();
  const next = {...first, sentence: '只要「西门开」，就「不能进店」。', meaning: '不能进店'};
  const {dir, run, out} = setup(t, next);
  const original = setup(t, first);
  const initial = readReport(original.run('--wenz-out', original.out));
  assert.match(initial.warning, /未比较.*--previous-json/);
  assert.equal(initial.previousJson, null);
  const report = readReport(run('--previous-json', join(original.dir, 'record.json'), '--wenz-out', out));
  assert.equal(report.previousJson, join(original.dir, 'record.json'));
  assert.deepEqual(initial.trace.projection, report.trace.projection);
  assert.notEqual(initial.trace.recordSha256, report.trace.recordSha256);
  assert.match(report.warning, /能进店.*不能进店.*5 行/);
  assert.deepEqual(report.result.counterexamples, ['repair']);
  assert.equal(readReport(run('--check-wenz', out)).matchedWenz, out);
  const mismatch = run('--check-wenz', original.out, '--wenz-out', 'never.wenz');
  assert.notEqual(mismatch.status, 0);
  assert.match(mismatch.stderr, /不配套/);
  assert.equal(existsSync(join(dir, 'never.wenz')), false);
  writeFileSync(out, readFileSync(out, 'utf8').replace('行5结果', '行3结果'));
  assert.match(run('--check-wenz', out).stderr, /不配套/);
});

test('partial rows are useful in JS but cannot reach the Boolean replay or export', t => {
  const record = doors();
  record.bundle.current.rows.at(-1).answer = null;
  const {run, out} = setup(t, record);
  assert.deepEqual(readReport(run()).result.unresolved, ['repair']);
  for (const args of [['--lean'], ['--wenz-out', out]]) {
    const refused = run(...args);
    assert.notEqual(refused.status, 0);
    assert.equal(refused.stdout, '');
    assert.match(refused.stderr, /repair|坡道封修/);
    assert.equal(existsSync(out), false);
  }
});

test('a mismatched interpretation or duplicate CLI option cannot produce an export', t => {
  for (const [change, args] of [
    [r => r.meaning = '能步行进店', []],
    [r => r.bundle.current.question = '今天还会开门吗？', []],
    [null, ['--input-json', 'record.json']],
  ]) {
    const {run, out} = setup(t, doors(), change);
    const refused = run(...args, '--wenz-out', out);
    assert.notEqual(refused.status, 0);
    assert.equal(refused.stdout, '');
    assert.equal(existsSync(out), false);
  }
});

test('send only projected rows to Lean and reject even reordered support before export', t => {
  const record = doors();
  const {dir, run, out} = setup(t, record);
  const fakeLean = support => writeFileSync(join(dir, 'lean'), `#!/bin/sh
[ "$1" = --run ] && [ "$2" = ../wen/proofs/ClaimReplay.lean ] && [ -f "$2" ] || exit 1
/bin/cp "$3" "$TMPDIR/projected.json" || exit 2
echo "diagnostic on stdout"
echo '${JSON.stringify({kind: 'refuted', counterexamples: ['repair'], support})}' > "$4"
`, {mode: 0o700});
  fakeLean(['west_only', 'both']);
  const refused = run('--lean', '--wenz-out', out);
  assert.notEqual(refused.status, 0);
  assert.match(refused.stderr, /不一致/);
  assert.equal(existsSync(out), false);
  fakeLean(['both', 'west_only']);
  assert.equal(readReport(run('--lean')).leanChecked, true);
  assert.deepEqual(JSON.parse(readFileSync(join(dir, 'projected.json'), 'utf8')), {
    mode: 'if', rows: record.bundle.current.rows.map(row => ({
      id: row.id, conditions: [row.values.west], outcome: row.answer,
    })),
  });
  assert.deepEqual(readdirSync(dir).sort(), ['lean', 'projected.json', 'record.json']);
});
