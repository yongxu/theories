#!/usr/bin/env python3
"""Stdlib unittest suite for l5-oss-commit-split-v2 (metadata-only, SZZ-strict stratified).

Verifies:
1. AST hygiene: zero bare `assert`s, zero float literals, zero `float()` calls, zero host paths.
2. Zero third-party `.py` source files committed under `l5-oss-commit-split-v2/` and total size < 500 KiB.
3. `FREEZE-SPEC.json` SHA-256 integrity and tamper rejection on `PROTOCOL.md` and `oss_commit_metadata_v2.json`.
4. Honest `DE-30` SZZ stratification (`8` `szz_deleted_or_modified` vs `19` `szz_addition_only_or_contextual`).
5. Exact `Fraction` Wilson 95% CIs and McNemar calculations.
6. Field-for-field match against `formal/Dao/Alignment/OssCommitSplitBridge.lean` and Lean tamper rejection.
"""

from __future__ import annotations

import ast
import contextlib
import io
import json
import shutil
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

SUITE_DIR = Path(__file__).resolve().parent
if str(SUITE_DIR) not in sys.path:
    sys.path.insert(0, str(SUITE_DIR))

import verify_l5_oss_v2 as v2  # noqa: E402


class TestL5OssCommitSplitV2(unittest.TestCase):
    def test_ast_zero_bare_asserts_zero_floats_zero_path_leaks(self) -> None:
        user_prefix = "/" + "Users" + "/"
        home_prefix = "/" + "home" + "/"
        private_prefix = "/" + "private" + "/"
        for path in (SUITE_DIR / "verify_l5_oss_v2.py", Path(__file__)):
            text = path.read_text(encoding="utf-8")
            self.assertNotIn(user_prefix, text, str(path))
            self.assertNotIn(home_prefix, text, str(path))
            self.assertNotIn(private_prefix, text, str(path))
            tree = ast.parse(text)
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            floats = [
                n.value
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and isinstance(n.value, float)
            ]
            float_calls = [
                n
                for n in ast.walk(tree)
                if isinstance(n, ast.Call)
                and isinstance(n.func, ast.Name)
                and n.func.id == "float"
            ]
            self.assertEqual(asserts, [], str(path))
            self.assertEqual(floats, [], str(path))
            self.assertEqual(float_calls, [], str(path))

    def test_metadata_only_zero_third_party_py_and_size_under_500kib(self) -> None:
        py_files = sorted(str(p.relative_to(SUITE_DIR)) for p in SUITE_DIR.rglob("*.py"))
        self.assertEqual(py_files, ["test_l5_oss_v2.py", "verify_l5_oss_v2.py"])

        total_bytes = sum(
            p.stat().st_size
            for p in SUITE_DIR.rglob("*")
            if p.is_file() and "__pycache__" not in p.parts
        )
        self.assertLess(total_bytes, 500 * 1024, f"suite too large: {total_bytes} bytes")

    def test_freeze_manifest_integrity_and_tamper_rejection(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_suite = Path(tmp) / "l5-oss-commit-split-v2"
            shutil.copytree(SUITE_DIR, tmp_suite)

            # Tamper metadata file -> must raise VerifyError
            meta_copy = tmp_suite / "data" / "oss_commit_metadata_v2.json"
            orig_meta = meta_copy.read_text(encoding="utf-8")
            meta_copy.write_text(orig_meta + " ", encoding="utf-8")
            with self.assertRaises(v2.VerifyError):
                v2.verify_and_build_report(
                    freeze_path=tmp_suite / "FREEZE-SPEC.json",
                    meta_path=meta_copy,
                    check_lean=False,
                )

            # Restore metadata, tamper PROTOCOL.md -> must raise VerifyError
            meta_copy.write_text(orig_meta, encoding="utf-8")
            proto_copy = tmp_suite / "PROTOCOL.md"
            proto_copy.write_text(proto_copy.read_text(encoding="utf-8") + "\n", encoding="utf-8")
            with self.assertRaises(v2.VerifyError):
                v2.verify_and_build_report(
                    freeze_path=tmp_suite / "FREEZE-SPEC.json",
                    meta_path=meta_copy,
                    check_lean=False,
                )

    def test_exact_wilson_and_mcnemar(self) -> None:
        lo, hi = v2.wilson_ci_exact(7, 8)
        self.assertGreater(lo, Fraction(1, 2))
        self.assertLess(hi, Fraction(1, 1))
        mc = v2.exact_mcnemar([True, False, True], [False, True, True])
        self.assertEqual(mc["a_only_wins"], 1)
        self.assertEqual(mc["b_only_wins"], 1)
        self.assertEqual(mc["discordant"], 2)
        self.assertTrue(mc["underpowered_lt_6"])
        self.assertEqual(mc["p_two_sided"], "1")
        self.assertFalse(mc["significant_alpha_0_05"])

    def test_szz_stratification_honesty_and_cli_check(self) -> None:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = v2.main(["--check"])
        self.assertEqual(rc, 0)
        summary = json.loads(buf.getvalue())
        self.assertEqual(summary["status"], "OK")
        self.assertEqual(summary["szz_strict_pairs"], 8)
        self.assertEqual(summary["szz_contextual_pairs"], 19)
        self.assertEqual(summary["szz_strict_within_w0_splits"], 9)
        self.assertEqual(summary["szz_strict_within_w1_splits"], 4)
        self.assertEqual(summary["szz_strict_vs_all27_w1_splits"], 11)
        self.assertEqual(summary["szz_strict_w1_verdict"], "PREFIX_SPLIT_PERSISTS_AT_W1")
        self.assertTrue(summary["lean_bridge_matched"])

        report = json.loads(v2.REPORT_PATH.read_text(encoding="utf-8"))
        cohort = report["cohort_summary"]
        self.assertEqual(cohort["total_pairs"], 27)
        self.assertEqual(cohort["szz_deleted_or_modified_pairs"], 8)
        self.assertEqual(cohort["szz_addition_only_or_contextual_pairs"], 19)
        self.assertEqual(
            cohort["sub_stratum_pair_counts"],
            {
                "szz_strict_deleted_in_matched_range": 8,
                "hunk1_del_outside_saved_matched_range": 3,
                "hunk1_addition_only_later_hunk_del": 8,
                "file_addition_only_zero_deletions": 8,
            },
        )
        strict = report["szz_strict_stratum"]
        self.assertEqual(strict["alarms"]["A0_ci_or_large_diff"]["recall"], "7/8")
        self.assertEqual(strict["alarms"]["A1_strict_high_risk"]["recall"], "7/8")
        self.assertEqual(strict["alarms"]["A1_sensitive_med_or_high_risk"]["benign_fpr"], "1/2")

    def test_lean_bridge_row_tamper_rejected(self) -> None:
        report = v2.verify_and_build_report(check_lean=True)
        self.assertTrue(report["lean_bridge_matched"])
        lean_text = v2.LEAN_BRIDGE_PATH.read_text(encoding="utf-8")
        tampered = lean_text.replace(
            "⟨11, 25, false, true, true, 0, false, 0, false, false, false, false, false, true⟩",
            "⟨11, 25, false, true, true, 0, false, 1, false, false, false, false, false, true⟩",
            1,
        )
        self.assertNotEqual(tampered, lean_text)
        with tempfile.TemporaryDirectory() as tmp:
            bad_lean = Path(tmp) / "OssCommitSplitBridge.lean"
            bad_lean.write_text(tampered, encoding="utf-8")
            with self.assertRaises(v2.VerifyError):
                v2.check_lean_bridge(report["szz_strict_commits"], lean_path=bad_lean)


if __name__ == "__main__":
    unittest.main()
