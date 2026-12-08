#!/usr/bin/env python3
"""Pre-registered unit & integrity suite for `item12-crux-genesis-menu-lab` (`-B -O -W error` safe)."""
from __future__ import annotations

import ast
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
from sim import run_exp1_trial, run_exp2_trial, run_exp3_trial  # noqa: E402


class TestItem12CruxGenesisMenuLab(unittest.TestCase):
    def test_01_freeze_spec_sha256_and_disjoint_seeds(self) -> None:
        spec_path = HERE / "FREEZE-SPEC.json"
        self.assertTrue(spec_path.exists())
        spec = json.loads(spec_path.read_text(encoding="utf-8"))
        for rel, exp in spec["file_sha256"].items():
            act = hashlib.sha256((HERE / rel).read_bytes()).hexdigest()
            self.assertEqual(act, exp, f"Hash mismatch on frozen {rel}")
        self.assertEqual(run_lab.HELD_OUT_SEEDS[0], 88101)
        self.assertEqual(run_lab.HELD_OUT_SEEDS[-1], 88160)
        self.assertEqual(len(run_lab.HELD_OUT_SEEDS), 60)
        self.assertTrue(set(run_lab.DEV_SEEDS).isdisjoint(set(run_lab.HELD_OUT_SEEDS)))

    def test_02_hygiene_no_bare_assert_no_home_paths(self) -> None:
        home_needle = "/" + "Users" + "/"
        for rel in ("sim.py", "run_lab.py", "test_lab.py", "PROTOCOL.md"):
            txt = (HERE / rel).read_text(encoding="utf-8")
            self.assertNotIn(home_needle, txt)
            if rel.endswith(".py"):
                tree = ast.parse(txt, filename=rel)
                asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
                self.assertEqual(asserts, [], f"Bare assert found in {rel}")

    def test_03_exp1_crux_and_invariance_dissection(self) -> None:
        r0 = run_exp1_trial(1001, "E1_0_p2_p4_three_way_separation")
        self.assertTrue(r0["three_way_separated"])
        self.assertTrue(r0["foreclosed_blind_ambiguity"])
        r1 = run_exp1_trial(1001, "E1_1_bearer_conflation_vs_separate_veto")
        self.assertTrue(r1["conflated_accepts_sacrifice"])
        self.assertTrue(r1["separate_blocks_sacrifice"])
        self.assertFalse(r1["post_inquiry_p4_holds"])
        r2 = run_exp1_trial(1001, "E1_2_step_of_invariance_reduction")
        self.assertTrue(r2["de_dicto_forces_unrestricted"])
        self.assertTrue(r2["de_se_defeats_step"])
        self.assertFalse(r2["normative_entailed"])

    def test_04_exp2_continuous_genesis_and_walls(self) -> None:
        r0 = run_exp2_trial(1001, "E2_0_universal_gradient_and_replicator_genesis")
        self.assertTrue(r0["increasing_in_own_emerged"])
        self.assertTrue(r0["replicator_dominant"])
        r1 = run_exp2_trial(1001, "E2_1_wall_g1_proxy_overpowering")
        self.assertTrue(r1["wall_g1_triggered"])
        self.assertFalse(r1["increasing_in_own_emerged"])
        r2 = run_exp2_trial(1001, "E2_2_wall_g2_steep_discount_blindness")
        self.assertTrue(r2["wall_g2_triggered"])
        r3 = run_exp2_trial(1001, "E2_3_wall_g3_oneway_outsider_invariance")
        self.assertTrue(r3["identical_own_survival"])
        self.assertEqual(r3["rule2_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

    def test_05_exp3_continuous_and_nonbinary_menus(self) -> None:
        r0 = run_exp3_trial(1001, "E3_0_nonbinary_and_continuous_widening_drop")
        self.assertTrue(r0["discrete_4level_ok"])
        self.assertTrue(r0["nash_shifted"])
        self.assertTrue(r0["reserve_dropped"])
        r1 = run_exp3_trial(1001, "E3_1_weak_gate_wall_below_local_threshold")
        self.assertTrue(r1["opt_destabilized"])
        r2 = run_exp3_trial(1001, "E3_2_two_threshold_gate_restoration_and_noninterference")
        self.assertTrue(r2["restored_opt"])
        self.assertTrue(r2["indep_non_dropping"])

    def test_06_results_recompute_and_criteria_pass(self) -> None:
        results_path = HERE / "results.json"
        self.assertTrue(results_path.exists())
        committed = json.loads(results_path.read_text(encoding="utf-8"))
        recomputed = run_lab.run_all_and_analyze()
        self.assertEqual(committed, recomputed)
        self.assertEqual(recomputed["rule2_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertTrue(recomputed["all_criteria_pass"], f"Criteria failed: {recomputed['criteria']}")


if __name__ == "__main__":
    unittest.main()
