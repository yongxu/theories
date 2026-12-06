#!/usr/bin/env python3
"""Post-freeze integrity & honest 7/9 verdict verifier (non-frozen companion to `test_lab.py`).

Keeps every frozen artifact (`FREEZE-SPEC.json`, `PROTOCOL.md`, `sim.py`, `run_lab.py`,
`test_lab.py`, `results.json`, `RESULTS.md`) byte-for-byte untouched while verifying freeze SHA-256s,
deterministic recomputation, and the exact honest `7/9` held-out outcome (`C1`/`C2` `59/80 = 0.7375`
vs `0.75` point floor, `p <= 2.69e-14`, `WALL-HA3-1`/`WALL-HA3-2` confirmed).
Zero bare `assert` statements; `-O` safe.
"""
from __future__ import annotations

import json
import sys
import unittest

sys.dont_write_bytecode = True

import run_lab  # noqa: E402
import sim  # noqa: E402
import test_lab  # noqa: E402


class TestFrozenIntegrityHA3(unittest.TestCase):
    def test_frozen_spec_and_recompute_intact(self) -> None:
        spec = run_lab.load_spec()
        results = json.loads(run_lab.RESULTS_PATH.read_text(encoding="utf-8"))
        self.assertEqual(results["spec_sha256"], run_lab.spec_sha256())
        self.assertEqual(results["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        recomputed = run_lab._round(run_lab.analyze(spec, results["records"]))
        self.assertTrue(test_lab._close(recomputed, results["summary"]))
        self.assertEqual(len(recomputed["criteria"]), 9)
        sample = run_lab.run_records(spec, list(sim.HELD_OUT_SEEDS[:4]))
        for name in run_lab.ORDER:
            self.assertTrue(test_lab._close(sample[name], results["records"][name][:4]), name)

    def test_honest_verdict_and_walls_preserved(self) -> None:
        summary = json.loads(run_lab.RESULTS_PATH.read_text(encoding="utf-8"))["summary"]
        by_id = {c["id"]: c for c in summary["criteria"]}
        self.assertFalse(summary["all_criteria_pass"])
        passed_ids = [cid for cid, c in by_id.items() if c["passed"]]
        failed_ids = [cid for cid, c in by_id.items() if not c["passed"]]
        self.assertEqual(len(passed_ids), 7)
        self.assertEqual(
            sorted(failed_ids),
            ["C1_exp1_data_mixture_effect", "C2_exp1_schedule_effect_on_mixed"],
        )
        arm = summary["EXP1"]["arms"]["interleaved_mixed_ab"]
        self.assertEqual(arm["success_count"], 59)
        self.assertEqual(arm["success_frac"], 0.7375)
        self.assertEqual(
            summary["EXP2"]["wall_ha3_1_status"],
            ["ONLINE_REFUTED", "NEVER_CERTIFIED_BY_FINITE_LOGS"],
        )
        self.assertEqual(
            summary["EXP2"]["wall_ha3_2_status"],
            ["ONLINE_REFUTED", "CONE_UNREFUTABLE_BLIND_SPOT", "NEVER_CERTIFIED_BY_FINITE_LOGS"],
        )


if __name__ == "__main__":
    unittest.main()
