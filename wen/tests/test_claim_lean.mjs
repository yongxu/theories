// Set WEN_LEAN to the installed Lean binary when it is outside PATH.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import test from 'node:test';
import {fileURLToPath} from 'node:url';
import {assessClaim} from '../web/claim_logic.mjs';

const source = fileURLToPath(new URL('../proofs/ClaimReplay.lean', import.meta.url));
const sample = file => JSON.parse(readFileSync(new URL('../web/' + file, import.meta.url), 'utf8')).current;

function replay(job, reject = false) {
  const root = mkdtempSync(join(tmpdir(), 'wen-claim-'));
  try {
    const src = join(root, 'job.json'), dest = join(root, 'result.json');
    writeFileSync(src, JSON.stringify(job));
    const run = spawnSync(process.env.WEN_LEAN || 'lean',
      ['-j1', '-DwarningAsError=true', '--run', source, src, dest], {cwd: new URL('../../formal/', import.meta.url), encoding: 'utf8'});
    if (run.error) throw run.error;
    const log = run.stdout + run.stderr;
    for (const fn of ['counterexamples', 'support']) {
      assert.ok(log.includes("'ClaimReplay." + fn + "' does not depend on any axioms"), log);
    }
    if (reject) {
      assert.ok(run.status > 0, log);
      assert.equal(existsSync(dest), false);
      return;
    }
    assert.equal(run.status, 0, log);
    return JSON.parse(readFileSync(dest, 'utf8'));
  } finally {
    rmSync(root, {recursive: true, force: true});
  }
}

function compare(table, rule, expected) {
  const {mode, columns, action} = rule;
  const rows = table.rows.map(row => ({
    id: row.id, conditions: columns.map(c => row.values[c]),
    outcome: action === null ? row.answer : row.ok[action],
  }));
  const {kind, counterexamples, support} = assessClaim(table, rule);
  assert.deepEqual(replay({mode, rows}), expected);
  assert.deepEqual({kind, counterexamples, support}, expected);
}

test('changing the implication direction changes which rehearsal lists refute the claim', () => {
  const table = sample('response-rehearsal.json');
  for (const [mode, counterexamples] of Object.entries({if: ['c'], onlyIf: ['b'], iff: ['b', 'c']})) {
    compare(table, {mode, columns: ['early'], action: 'noon'},
      {kind: 'refuted', counterexamples, support: ['a']});
  }
});

test('both conditions matter, and a true equivalence need not have positive support', () => {
  const table = sample('reading-doors.json');
  const rule = {mode: 'iff', columns: ['west', 'ramp'], action: null};
  compare(table, rule, {kind: 'holds', counterexamples: [], support: ['both', 'west_only']});
  compare({...table, rows: table.rows.slice(0, 2)}, rule, {kind: 'vacuous', counterexamples: [], support: []});
});

test('reject missing cells, empty or ragged projections, duplicate IDs and invented modes', () => {
  const row = {id: 'a', conditions: [true], outcome: true};
  for (const rows of [
    [], [row, row], [{...row, conditions: []}], [row, {...row, id: 'b', conditions: [true, true]}],
    [{...row, conditions: [null]}], [{...row, outcome: null}], [{...row, outcome: 1}],
  ]) replay({mode: 'if', rows}, true);
  replay({mode: 'unless', rows: [row]}, true);
  replay({mode: 'iff', rows: [row], kind: 'holds'}, true);
});
