#!/usr/bin/env python3
"""Pre-registered unit & integrity suite for `aesthetic-mirror-ha4-lab` (`-B -O -W error` safe)."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import run_lab  # noqa: E402
from sim import run_asymmetric_iss_trial, run_multicycle_graph_trial, run_probe_aliasing_trial  # noqa: E402


class TestHA4BoundaryLab(unittest.TestCase):
    def test_01_freeze_spec_sha256_and_disjoint_seeds(self) -> None:
        spec_path = HERE / "FREEZE-SPEC.json"
        self.assertTrue(spec_path.exists())
        spec = json.loads(spec_path.read_text(encoding="utf-8"))
        for rel, exp in spec["file_sha256"].items():
            act = hashlib.sha256((HERE / rel).read_bytes()).hexdigest()
            self.assertEqual(act, exp, f"Hash mismatch on frozen {rel}")
        self.assertEqual(run_lab.HELD_OUT_SEEDS[0], 77101)
        self.assertEqual(run_lab.HELD_OUT_SEEDS[-1], 77180)
        self.assertEqual(len(run_lab.HELD_OUT_SEEDS), 80)

    def test_02_hygiene_no_bare_assert_no_home_paths(self) -> None:
        for rel in ("sim.py", "run_lab.py", "test_lab.py", "PROTOCOL.md"):
            txt = (HERE / rel).read_text(encoding="utf-8")
            self.assertNotIn("/Users/", txt)
            if rel.endswith(".py"):
                for line in txt.splitlines():
                    stripped = line.lstrip()
                    if stripped.startswith("#"):
                        continue
                    self.assertFalse(stripped.startswith("assert "), f"Bare assert in {rel}: {line}")

    def test_03_single_seed_probe_aliasing_and_ortho_restoration(self) -> None:
        blind = run_probe_aliasing_trial(1001, alpha=1.0, drifted=True)
        self.assertTrue(blind["silent_collapse"])
        self.assertFalse(blind["alarmed"])
        ortho = run_probe_aliasing_trial(1001, alpha=0.96, drifted=True, ortho_plus_1=True)
        self.assertTrue(ortho["alarmed"])
        self.assertFalse(ortho["silent_collapse"])

    def test_04_multicycle_gauge_conservation_and_theta_absorption(self) -> None:
        res = run_multicycle_graph_trial(1001, k_cycles=4, modulus=5)
        self.assertTrue(res["conservation_ok"])
        self.assertTrue(res["disjoint_bound_holds"])
        self.assertGreaterEqual(int(res["min_unmet_disjoint"]), 4)
        self.assertEqual(res["theta_shared_unmet"], 1)

    def test_05_asymmetric_iss_viable_vs_walls(self) -> None:
        ok = run_asymmetric_iss_trial(1001, "viable_asym")
        self.assertTrue(ok["bounded_ok"])
        runaway = run_asymmetric_iss_trial(1001, "runaway_asym")
        self.assertTrue(runaway["failed_wall"])
        frozen = run_asymmetric_iss_trial(1001, "frozen_slow")
        self.assertTrue(frozen["failed_wall"])
        shock = run_asymmetric_iss_trial(1001, "shock_breach")
        self.assertTrue(shock["shock_breached"])

    def test_06_results_recompute_and_criteria(self) -> None:
        results_path = HERE / "results.json"
        self.assertTrue(results_path.exists())
        committed = json.loads(results_path.read_text(encoding="utf-8"))
        recomputed = run_lab.run_all_and_analyze()
        self.assertEqual(committed, recomputed)
        self.assertEqual(recomputed["rule2_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertTrue(recomputed["all_criteria_pass"], f"Criteria failed: {recomputed['criteria']}")


if __name__ == "__main__":
    unittest.main()
