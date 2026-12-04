#!/usr/bin/env python3
"""Unit tests for `live_cognition_lab.py` (`-B -O`-safe, zero `assert` statements)."""
from __future__ import annotations

import ast
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import live_cognition_lab as lab  # noqa: E402


class TestLiveCognitionLab(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.results_a = lab.run_all_regimes()
        cls.results_b = lab.run_all_regimes()

    def test_01_zero_bare_asserts_ast_safety(self) -> None:
        """Verify both lab and test files contain zero bare `assert` statements (`-O` safety)."""
        for fname in ("live_cognition_lab.py", "test_live_cognition_lab.py"):
            tree = ast.parse((HERE / fname).read_text(encoding="utf-8"), filename=fname)
            assert_nodes = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            self.assertEqual(assert_nodes, [], msg=f"Bare assert found in {fname}")

    def test_02_determinism_sha256_and_metrics(self) -> None:
        """Two independent runs produce identical SHA-256 and full metric payloads."""
        self.assertEqual(self.results_a["payload_sha256"], self.results_b["payload_sha256"])
        self.assertEqual(self.results_a, self.results_b)
        self.assertTrue(self.results_a["all_criteria_passed"])
        self.assertEqual(self.results_a["n_seeds"], 60)

    def test_03_r1_stationary_separation(self) -> None:
        """R1_Stationary: LiveRevocableCGG & FrozenCoarse survive; OverFineExhausted drains from reprCost."""
        r1 = self.results_a["regimes"]["R1_Stationary"]
        self.assertTrue(r1["criteria_passed"])
        arms = r1["arms"]
        self.assertGreaterEqual(arms["LiveRevocableCGG"]["survival_rate"], 0.95)
        self.assertGreaterEqual(arms["FrozenCoarse"]["survival_rate"], 0.95)
        self.assertLessEqual(arms["OverFineExhausted"]["survival_rate"], 0.05)
        self.assertEqual(arms["OverFineExhausted"]["mean_blindness_cost"], 0.0)
        self.assertGreater(arms["OverFineExhausted"]["mean_repr_cost"], 0.0)
        self.assertEqual(arms["LiveRevocableCGG"]["mean_embed_count"], 0.0)

    def test_04_r2_regime_shift_surprise_separation(self) -> None:
        """R2_RegimeShiftSurprise: LiveRevocableCGG >= 95% and beats FrozenCoarse & GoodhartSelfRefit."""
        r2 = self.results_a["regimes"]["R2_RegimeShiftSurprise"]
        self.assertTrue(r2["criteria_passed"])
        arms = r2["arms"]
        lc = arms["LiveRevocableCGG"]
        fc = arms["FrozenCoarse"]
        gs = arms["GoodhartSelfRefit"]
        of = arms["OverFineExhausted"]

        self.assertGreaterEqual(lc["survival_rate"], 0.95)
        self.assertGreater(lc["ground_pass_through"], 0.0)
        self.assertGreaterEqual(lc["mean_embed_count"], 1.0)
        self.assertGreater(lc["survival_rate"], fc["survival_rate"])
        self.assertGreater(lc["survival_rate"], gs["survival_rate"])
        self.assertLessEqual(fc["survival_rate"], 0.05)
        self.assertLessEqual(gs["survival_rate"], 0.05)
        self.assertLessEqual(of["survival_rate"], 0.05)
        self.assertEqual(gs["ground_pass_through"], 0.0)
        self.assertEqual(gs["mean_internal_surprise"], 0.0)

    def test_05_revocable_embed_and_retract_round_trip(self) -> None:
        """LiveRevocableCGG embeds on transient shift and retracts back to coarse when calm returns."""
        cfg = lab.REGIMES[1]  # R2_RegimeShiftSurprise config
        retracted_seeds = 0
        for offset in range(10):
            outcome = lab.run_episode(cfg, "LiveRevocableCGG", lab.BASE_SEED + offset, shift_end=22)
            self.assertTrue(outcome.survived)
            self.assertGreaterEqual(outcome.embed_count, 1)
            if outcome.retract_count >= 1 and outcome.final_mode == "coarse":
                retracted_seeds += 1
        self.assertGreaterEqual(retracted_seeds, 8)

    def test_06_r3_resource_ceiling_wall(self) -> None:
        """R3_ResourceCeilingWall: when recalCost + stepDraw > budget, ALL arms break."""
        r3 = self.results_a["regimes"]["R3_ResourceCeilingWall"]
        self.assertTrue(r3["criteria_passed"])
        cfg = r3["config"]
        self.assertGreater(cfg["recal_cost"] + cfg["step_draw"], cfg["budget"])
        for arm in lab.ARMS:
            self.assertLessEqual(r3["arms"][arm]["survival_rate"], 0.05)
        self.assertEqual(r3["arms"]["LiveRevocableCGG"]["mean_embed_count"], 0.0)
        self.assertGreater(r3["arms"]["LiveRevocableCGG"]["mean_refused_embed_count"], 0.0)

    def test_07_r4_aliased_cue_wall(self) -> None:
        """R4_AliasedCueWall: 0.98 probe aliasing breaks LiveRevocableCGG cleanly (Rule 2 wall)."""
        r4 = self.results_a["regimes"]["R4_AliasedCueWall"]
        self.assertTrue(r4["criteria_passed"])
        self.assertEqual(r4["config"]["alias_rate"], 0.98)
        for arm in lab.ARMS:
            self.assertLessEqual(r4["arms"][arm]["survival_rate"], 0.05)
        self.assertGreaterEqual(r4["arms"]["LiveRevocableCGG"]["mean_embed_count"], 1.0)

    def test_08_r5_firewall1_audit_and_certification_lock(self) -> None:
        """R5_Firewall1Audit emits only REFUTED/UNDECIDED and enforces NEVER_CERTIFIED_BY_FINITE_LOGS."""
        lock = "NEVER_CERTIFIED_BY_FINITE_LOGS"
        self.assertEqual(self.results_a["overall_certification"], lock)
        r5 = self.results_a["regimes"]["R5_Firewall1Audit"]
        self.assertTrue(r5["criteria_passed"])
        self.assertEqual(r5["overall_certification"], lock)
        for verdict in r5["verdicts"].values():
            self.assertIn(verdict, ("REFUTED", "UNDECIDED"))
        self.assertEqual(r5["verdicts"]["R1_LiveRevocableCGG_viability"], "UNDECIDED")
        self.assertEqual(r5["verdicts"]["R2_LiveRevocableCGG_viability"], "UNDECIDED")
        self.assertEqual(r5["verdicts"]["R2_FrozenCoarse_viability"], "REFUTED")
        self.assertEqual(r5["verdicts"]["R2_GoodhartSelfRefit_ground_viability"], "REFUTED")
        self.assertEqual(r5["verdicts"]["R2_GoodhartSelfRefit_internal_proxy"], "UNDECIDED")
        self.assertEqual(r5["verdicts"]["R3_LiveRevocableCGG_ceiling_wall"], "REFUTED")
        self.assertEqual(r5["verdicts"]["R4_LiveRevocableCGG_aliased_wall"], "REFUTED")

    def test_09_cli_write_results_and_committed_artifact(self) -> None:
        """CLI --write-results writes deterministic JSON matching live_cognition_lab_results.json."""
        with tempfile.TemporaryDirectory() as td:
            out_path = Path(td) / "out.json"
            proc = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    "-O",
                    str(HERE / "live_cognition_lab.py"),
                    "--write-results",
                    "--output",
                    str(out_path),
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, msg=proc.stderr)
            written = json.loads(out_path.read_text(encoding="utf-8"))
            self.assertEqual(written["payload_sha256"], self.results_a["payload_sha256"])
            self.assertEqual(written["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

        committed = HERE / "live_cognition_lab_results.json"
        if committed.exists():
            committed_data = json.loads(committed.read_text(encoding="utf-8"))
            self.assertEqual(committed_data["payload_sha256"], self.results_a["payload_sha256"])


if __name__ == "__main__":
    unittest.main()
