#!/usr/bin/env python3
"""Stdlib unittest suite for COMMONS-H1B-DECOMP-V1 (run_h1b_decomp.py).

Pure stdlib unittest, zero bare `assert`s, zero float literals, zero user-home paths.
Safe under `python3 -B -O -m unittest`.
"""

from __future__ import annotations

import ast
from fractions import Fraction
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import run_h1b_decomp as hd  # noqa: E402


class TestCommonsH1bDecomp(unittest.TestCase):
    def test_ast_zero_bare_asserts_zero_floats_zero_path_leaks(self) -> None:
        user_prefix = "/" + "Users" + "/"
        home_prefix = "/" + "home" + "/"
        for path in (HERE / "run_h1b_decomp.py", Path(__file__)):
            text = path.read_text(encoding="utf-8")
            self.assertNotIn(user_prefix, text, str(path))
            self.assertNotIn(home_prefix, text, str(path))
            tree = ast.parse(text)
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            floats = [
                n.value
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and isinstance(n.value, float)
            ]
            self.assertEqual(asserts, [], str(path))
            self.assertEqual(floats, [], str(path))

    def test_exact_stats_helpers(self) -> None:
        ranks = hd.exact_midranks([Fraction(3), Fraction(1), Fraction(3), Fraction(2)])
        self.assertEqual(ranks, [Fraction(7, 2), Fraction(1), Fraction(7, 2), Fraction(2)])
        self.assertEqual(hd.frac_decimal_str(Fraction(-1, 3), 4), "-0.3333")
        self.assertEqual(hd.frac_decimal_str(Fraction(1, 20000), 4), "0.0001")

        diffs_neg = [Fraction(-1), Fraction(-2), Fraction(-3), Fraction(-4)]
        wx = hd.exact_wilcoxon_signed_rank(diffs_neg)
        self.assertEqual(wx["direction"], "negative")
        self.assertEqual(wx["w_neg"], "10/1")
        self.assertEqual(wx["w_pos"], "0/1")
        self.assertEqual(wx["p_one_sided_lt0"], "1/16")
        self.assertEqual(wx["p_one_sided_gt0"], "1/1")

        hl = hd.exact_hodges_lehmann([Fraction(1), Fraction(2), Fraction(3)])
        self.assertEqual(hl, Fraction(2, 1))

    def test_synthetic_negative_and_positive_controls(self) -> None:
        synth = hd.run_synthetic_controls()
        self.assertTrue(synth["all_passed"], json.dumps(synth, indent=2))
        nc = synth["negative_control_constant_slope_flat_floor_shrinking_denom"]
        self.assertTrue(nc["passed"])
        self.assertEqual(nc["within_society_exact_dtp_pro_median"], "0/1")
        self.assertEqual(nc["within_society_exact_dtp_pro_mean"], "0/1")
        self.assertEqual(nc["within_society_exact_dtp_anti_median"], "0/1")
        self.assertEqual(nc["within_group_exact_dt_pro_median"], "0/1")
        self.assertEqual(nc["within_group_exact_dt_anti_median"], "0/1")
        self.assertEqual(nc["within_group_exact_dtp_matched_cells"], 0)
        # Naive ratio MUST show a spurious positive shift
        num_s, den_s = nc["naive_total_per_shortfall_median"].split("/")
        self.assertGreater(Fraction(int(num_s), int(den_s)), Fraction(0, 1))

        p_hi = synth["positive_control_true_vigilance_plus1"]
        self.assertEqual(p_hi["within_society_median"], "1/1")
        self.assertEqual(p_hi["within_society_verdict"], "CONTRAST_VIGILANCE")
        self.assertEqual(p_hi["within_group_median"], "1/1")
        self.assertEqual(p_hi["within_group_verdict"], "CONTRAST_VIGILANCE")

        p_lo = synth["positive_control_true_complacency_minus1"]
        self.assertEqual(p_lo["within_society_median"], "-1/1")
        self.assertEqual(p_lo["within_society_verdict"], "MASKING_COMPLACENCY")
        self.assertEqual(p_lo["within_group_median"], "-1/1")
        self.assertEqual(p_lo["within_group_verdict"], "MASKING_COMPLACENCY")

    def test_four_way_verdict_classifier_branches(self) -> None:
        # <6 societies -> SUPPLY_LIMITED
        v_low_n = hd.classify_four_way_verdict([Fraction(1)] * 5)
        self.assertEqual(v_low_n["verdict"], "SUPPLY_LIMITED")
        self.assertEqual(v_low_n["sub_reason"], "insufficient_balanced_societies")
        self.assertEqual(v_low_n["status_manifest_verdict"], "INCONCLUSIVE")

        # 8 societies all +1/2 -> CONTRAST_VIGILANCE
        v_pos = hd.classify_four_way_verdict([Fraction(1, 2)] * 8)
        self.assertEqual(v_pos["verdict"], "CONTRAST_VIGILANCE")
        self.assertEqual(v_pos["status_manifest_verdict"], "PARTIAL")

        # 8 societies all -1/2 -> MASKING_COMPLACENCY
        v_neg = hd.classify_four_way_verdict([Fraction(-1, 2)] * 8)
        self.assertEqual(v_neg["verdict"], "MASKING_COMPLACENCY")
        self.assertEqual(v_neg["status_manifest_verdict"], "PARTIAL")

        # 8 societies all 0 -> PURE_OPPORTUNITY_ARTIFACT (TOST clears [-1/5, +1/5])
        v_zero = hd.classify_four_way_verdict([Fraction(0)] * 8)
        self.assertEqual(v_zero["verdict"], "PURE_OPPORTUNITY_ARTIFACT")
        self.assertEqual(v_zero["status_manifest_verdict"], "DEFEATED")
        self.assertTrue(v_zero["tost_vs_equiv_band"]["tost_equiv_cleared"])

        # 8 noisy wide values around 0 -> SUPPLY_LIMITED (indeterminate_precision)
        v_noisy = hd.classify_four_way_verdict(
            [Fraction(1), Fraction(-1), Fraction(1), Fraction(-1), Fraction(1), Fraction(-1), Fraction(0), Fraction(0)]
        )
        self.assertEqual(v_noisy["verdict"], "SUPPLY_LIMITED")
        self.assertEqual(v_noisy["sub_reason"], "indeterminate_precision")

    def test_freeze_manifest_integrity_and_tamper_rejection(self) -> None:
        manifest = hd.verify_freeze_manifest()
        self.assertEqual(manifest["schema"], "COMMONS-H1B-DECOMP-V1-FREEZE-SPEC")
        self.assertNotIn("freeze_commit", manifest)
        self.assertNotIn("code_snapshot_pins", manifest)
        self.assertIn("no_live_code_reason", manifest)
        self.assertIn(hd.ZIP_REL_PATH, manifest["locked_files_sha256"])

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_path = Path(tmpdir)
            for rel in manifest["locked_files_sha256"]:
                if rel == hd.ZIP_REL_PATH:
                    continue
                src = HERE / rel
                dst = tmp_path / rel
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(src, dst)
            bad = dict(manifest)
            bad_locked = dict(manifest["locked_files_sha256"])
            bad_locked["PROTOCOL.md"] = "0" * 64
            bad["locked_files_sha256"] = bad_locked
            bad_freeze = tmp_path / "FREEZE-SPEC.json"
            bad_freeze.write_text(json.dumps(bad), encoding="utf-8")
            with self.assertRaises(ValueError):
                hd.verify_freeze_manifest(bad_freeze)

            # Reject freeze_commit and code_snapshot_pins
            bad2 = dict(manifest)
            bad2["freeze_commit"] = "0" * 40
            bad_freeze.write_text(json.dumps(bad2), encoding="utf-8")
            with self.assertRaises(ValueError):
                hd.verify_freeze_manifest(bad_freeze)

    def test_offline_replay_if_results_present(self) -> None:
        if not hd.RESULTS_JSON_PATH.is_file():
            self.skipTest("RESULTS.json not generated yet (pre-run freeze verification)")
        self.assertEqual(hd.main(["--check"]), 0)


if __name__ == "__main__":
    unittest.main()
