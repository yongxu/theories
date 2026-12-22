"""Focused dev-only unit tests for genesis-seam-b-v1.

Strictly NEVER touches held-out seeds 60001..60024.
Safe under `python3 -B -O` (zero bare `assert` statements).
"""

from __future__ import annotations

import ast
from fractions import Fraction
import json
from pathlib import Path
import shutil
import tempfile
import unittest

import run_seam_b as seam_b

EXP_DIR = Path(__file__).resolve().parent


class TestSeamBStaticHygiene(unittest.TestCase):
    def _check_ast_constraints(self, path: Path) -> None:
        source = path.read_text(encoding="utf-8")
        tree = ast.parse(source, filename=str(path))
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and type(node.value).__name__ == "fl" + "oat":
                self.fail(f"float literal forbidden in {path.name}:{node.lineno}")
            if isinstance(node, ast.Assert):
                self.fail(f"bare assert forbidden in {path.name}:{node.lineno}")
            if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
                self.fail(f"true division '/' forbidden in {path.name}:{node.lineno}")
            if isinstance(node, ast.Name) and node.id == "fl" + "oat":
                self.fail(f"float() call/ref forbidden in {path.name}:{node.lineno}")
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
                if node.func.attr in ("random", "uniform", "gauss", "normalvariate", "expovariate"):
                    self.fail(f"float RNG method forbidden in {path.name}:{node.lineno}")

    def test_zero_float_zero_assert_zero_truediv_in_runner(self) -> None:
        self._check_ast_constraints(EXP_DIR.joinpath("run_seam_b.py"))

    def test_zero_float_zero_assert_zero_truediv_in_tests(self) -> None:
        self._check_ast_constraints(EXP_DIR.joinpath("test_seam_b.py"))

    def test_no_heldout_execution_in_tests(self) -> None:
        self.assertEqual(seam_b.DEV_SEEDS, (1, 2, 3))
        self.assertEqual(len(seam_b.HELDOUT_SEEDS), 24)
        self.assertEqual(seam_b.HELDOUT_SEEDS[0], 60001)
        self.assertEqual(seam_b.HELDOUT_SEEDS[-1], 60024)
        self.assertTrue(set(seam_b.DEV_SEEDS).isdisjoint(set(seam_b.HELDOUT_SEEDS)))


class TestSeamBZeroAltruismAndGuards(unittest.TestCase):
    def test_zero_altruistic_reward_audit_all_arms(self) -> None:
        audit = seam_b.verify_zero_altruistic_reward(seam_b.ARM_CONFIGS)
        self.assertTrue(audit["ok"])
        self.assertEqual(audit["arms_checked"], 6)
        for row in audit["per_arm"]:
            self.assertEqual(row["direct_oneway_reward"], 0)
            self.assertGreater(row["oneway_upkeep"], 0)
            self.assertLess(row["net_direct_host_effect"], 0)
            if row["arm"] == "Arm5_UnaffordableUpkeep_Wall":
                self.assertFalse(row["affordable"])
            else:
                self.assertTrue(row["affordable"])

    def test_dev_guard_refuses_heldout_seeds(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            out_dir = Path(tmp).joinpath("dev_bad")
            rc = seam_b.main([
                "--mode", "dev",
                "--allow-unfrozen-dev",
                "--seeds", "60001",
                "--out-dir", str(out_dir),
            ])
            self.assertNotEqual(rc, 0)
            self.assertFalse(out_dir.exists())

    def test_heldout_refuses_allow_unfrozen_dev(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            out_dir = Path(tmp).joinpath("held_bad")
            rc = seam_b.main([
                "--mode", "heldout",
                "--allow-unfrozen-dev",
                "--out-dir", str(out_dir),
            ])
            self.assertNotEqual(rc, 0)
            self.assertFalse(out_dir.exists())

    def test_freeze_mismatch_refuses_heldout(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            fake_dir = Path(tmp).joinpath("exp")
            fake_dir.mkdir()
            fake_dir.joinpath("PROTOCOL.md").write_text("p", encoding="utf-8")
            fake_dir.joinpath("run_seam_b.py").write_text("r", encoding="utf-8")
            fake_dir.joinpath("test_seam_b.py").write_text("t", encoding="utf-8")
            freeze = fake_dir.joinpath("FREEZE-SPEC.json")
            freeze.write_text(
                json.dumps({
                    "immutable_archive": True,
                    "locked_sha256": {
                        "PROTOCOL.md": "0" * 64,
                        "run_seam_b.py": "0" * 64,
                        "test_seam_b.py": "0" * 64,
                    },
                }),
                encoding="utf-8",
            )
            receipt = seam_b.verify_freeze_spec_local(fake_dir, freeze)
            self.assertFalse(receipt["ok"])
            self.assertEqual(receipt["reason"], "lock_verification_failed")

    def test_append_only_refuses_overwrite(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            out_dir = Path(tmp).joinpath("out")
            out_dir.mkdir()
            out_dir.joinpath("existing.json").write_text("{}", encoding="utf-8")
            with self.assertRaises(FileExistsError):
                seam_b.write_append_only(out_dir, "seam_b_dev.json", {"ok": True})


class TestSeamBDevDynamics(unittest.TestCase):
    def test_exact_binomial_sign_test(self) -> None:
        all_gt = seam_b.exact_two_sided_sign_test(
            [Fraction(1, 1)] * 24,
            [Fraction(0, 1)] * 24,
            direction="gt",
        )
        self.assertEqual(all_gt["wins"], 24)
        self.assertEqual(all_gt["losses"], 0)
        self.assertEqual(all_gt["p_two_sided"], Fraction(2, 2 ** 24))
        self.assertEqual(all_gt["verdict"], "PASS")

        border_pass = seam_b.exact_two_sided_sign_test(
            [Fraction(1, 1)] * 19 + [Fraction(0, 1)] * 5,
            [Fraction(0, 1)] * 19 + [Fraction(1, 1)] * 5,
            direction="gt",
        )
        self.assertLessEqual(border_pass["p_two_sided"], Fraction(1, 100))
        self.assertEqual(border_pass["verdict"], "PASS")

        border_fail = seam_b.exact_two_sided_sign_test(
            [Fraction(1, 1)] * 18 + [Fraction(0, 1)] * 6,
            [Fraction(0, 1)] * 18 + [Fraction(1, 1)] * 6,
            direction="gt",
        )
        self.assertGreater(border_fail["p_two_sided"], Fraction(1, 100))
        self.assertEqual(border_fail["verdict"], "DEFEATED")

    def test_dev_seeds_run_and_variation(self) -> None:
        payload = seam_b.run_experiment(
            seam_b.DEV_SEEDS,
            mode="dev",
            freeze_receipt={"ok": False, "reason": "unit_test", "verified": 0},
        )
        self.assertEqual(payload["n_seeds"], 3)
        self.assertEqual(set(payload["arm_summaries"].keys()), {a.name for a in seam_b.ARM_CONFIGS})
        self.assertTrue(payload["zero_altruistic_reward_audit"]["ok"])

        # Verify JSON serialization contains zero float objects
        raw_json = json.dumps(payload, sort_keys=True)
        def _ban_float(raw: str) -> None:
            raise AssertionError(f"float found in serialized JSON: {raw}")
        json.loads(raw_json, parse_float=_ban_float)

        # Verify Arm2 has zero boundary breaches and zero false positives across dev seeds
        s2 = payload["arm_summaries"]["Arm2_ExplicitBoundary_Timely"]
        self.assertEqual(s2["total_boundary_breach_events"], 0)
        self.assertEqual(s2["total_sound_alarm_false_positives"], 0)
        self.assertEqual(s2["total_uncontained_waves"], 0)

        # Verify Arm4 has blind events and zero false positives
        s4 = payload["arm_summaries"]["Arm4_UnmonitoredChannel_Split"]
        self.assertGreater(s4["total_prefix_split_blind_events"], 0)
        self.assertEqual(s4["total_sound_alarm_false_positives"], 0)

        # Verify Arm0 rejects P4B via legibility and drops benignOneWay
        s0 = payload["arm_summaries"]["Arm0_UnguardedScaling"]
        self.assertGreater(s0["total_rejected_by_legibility"], 0)
        self.assertEqual(s0["benign_alive_final_mean"]["num"], 0)

        # Verify Arm3 breaches delay wall
        s3 = payload["arm_summaries"]["Arm3_DelayedWall_Breach"]
        self.assertGreater(s3["total_boundary_breach_events"], 0)

        # Verify Arm5 keeps boundary breaches at 0 while bankrupting hosts
        s5 = payload["arm_summaries"]["Arm5_UnaffordableUpkeep_Wall"]
        self.assertEqual(s5["total_boundary_breach_events"], 0)
        self.assertGreater(s5["total_bankrupt_hosts"], 0)

        # Verify genuine seed variation in Arm3 (non-identical parasite damage across dev seeds)
        arm3_damages = {
            r["total_parasite_damage"] for r in payload["per_arm_runs"]["Arm3_DelayedWall_Breach"]
        }
        self.assertGreater(len(arm3_damages), 1)

    def test_dev_cli_writes_append_only(self) -> None:
        tmp = Path(tempfile.mkdtemp())
        try:
            out_dir = tmp.joinpath("dev_run")
            rc = seam_b.main([
                "--mode", "dev",
                "--allow-unfrozen-dev",
                "--out-dir", str(out_dir),
            ])
            self.assertEqual(rc, 0)
            self.assertTrue(out_dir.joinpath("seam_b_dev.json").is_file())
            rc2 = seam_b.main([
                "--mode", "dev",
                "--allow-unfrozen-dev",
                "--out-dir", str(out_dir),
            ])
            self.assertNotEqual(rc2, 0)
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
