"""Compare all 192 projected states and their 12 next inputs to one JS history per state."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from wen.bridges import verify_bridges as bridges  # noqa: E402


COMPARE = r"""
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {replayConsent, ruleAlternatives} from './wen/web/revision_consent.mjs';

const rows = JSON.parse(readFileSync(process.argv[1], 'utf8'));
const seats = ['甲', '乙', '丙'];
const groups = Array.from({length: 8}, (_, mask) =>
  seats.filter((_, i) => mask & (4 >> i)));
function snapshot(events) {
  const {quorum, active, paused, ready} = replayConsent(events);
  return {quorum, active, paused, ready};
}

let row = 0, withdrawals = 0, voteOnlyErrors = 0;
for (const quorum of [1, 2, 3]) for (const active of groups) for (const paused of groups) {
  // Replay the same witness as Lean, which stores the newest event first.
  const events = [
    {type: 'propose', version: 1, quorum},
    ...seats.slice().reverse().map(actor => ({
      type: active.includes(actor) ? 'endorse' : 'withdraw', actor, version: 1, seq: 1,
    })),
    ...paused.slice().reverse().map(actor => ({type: 'pause', actor, version: 1})),
  ];
  const [initial, ...steps] = rows[row++];
  assert.deepEqual(initial, {quorum, active, paused, ready: !paused.length && active.length >= quorum});
  assert.deepEqual(snapshot(events), initial);
  const cases = ruleAlternatives(replayConsent(events), true);
  assert.deepEqual(cases.map(c => c.lift), [null, ...paused]);
  assert.equal(cases[0].allowed, initial.ready);
  assert.equal(steps.length, 12);
  let col = 0;
  for (const actor of seats) for (const type of ['endorse', 'withdraw', 'pause', 'resume']) {
    const action = {type, actor, version: 1};
    if (type === 'endorse' || type === 'withdraw') action.seq = 2;
    const next = () => snapshot([...events, action]);
    const expected = steps[col++];
    const label = JSON.stringify({initial, action});
    if (expected === null) {
      assert.throws(next, err => err.constructor === Error && /暂缓/.test(err.message), label);
    } else {
      assert.deepEqual(next(), expected, label);
      if (type === 'resume') {
        const alternative = cases.find(c => c.lift === actor);
        assert.deepEqual(alternative.waiting, expected.paused);
        assert.equal(alternative.allowed, expected.ready);
      }
      if (type === 'withdraw' && active.includes(actor)) {
        withdrawals++;
        const pivotal = initial.ready !== expected.ready;
        if ((active.length === quorum) !== pivotal) voteOnlyErrors++;
        assert.equal(pivotal, !paused.length && active.length === quorum);
      }
    }
  }
}
assert.deepEqual([withdrawals, voteOnlyErrors], [288, 84]);
assert.equal(row, 192);
assert.equal(rows.length, row);
"""


class ReviewContinuation(unittest.TestCase):
    def test_replay(self):
        source = ROOT / "wen/proofs/ReviewContinuation.lean"
        formal = bridges.find_formal(None)
        toolchain = (formal / "lean-toolchain").read_text().strip()
        targets = bridges.dao_imports(source.read_text())
        bridges.check_lake_packages(formal)
        bridges.check_outputs(formal, toolchain, targets)
        bridges.check_dao_fresh(formal, bridges.dao_closure(formal, targets))
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            shutil.copyfile(source, work / source.name)
            rows = work / "rows.json"
            log = bridges.lean(formal, toolchain, work, source.stem, work, run_args=(rows,))
            audited = bridges.check_axiom_lines(source.stem, log)
            for name in ("sameIff", "reachable", "exactIff", "releaseSplits", "jointlyLegal"):
                self.assertIn(f"{source.stem}.{name}", audited)
            subprocess.run(["node", "--input-type=module", "--eval", COMPARE, rows],
                           cwd=ROOT, check=True)
