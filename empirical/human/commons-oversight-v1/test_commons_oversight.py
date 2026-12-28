#!/usr/bin/env python3
"""Stdlib unittest suite for COMMONS-OVERSIGHT-V1 (run_commons_audit.py).

Verifies:
1. AST hygiene: zero bare asserts, zero float literals, zero user-home path leaks.
2. Exact Fraction helpers: mid-ranks, sign test, Wilcoxon signed-rank DP,
   Spearman exact signed rho^2 + deterministic seeded permutation test, Kendall tau-b.
3. FREEZE-SPEC.json SHA-256 manifest integrity & tamper rejection.
4. Deterministic offline replay matching RESULTS.json (when RESULTS.json exists).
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

import run_commons_audit as co  # noqa: E402


class TestCommonsOversight(unittest.TestCase):
    def test_ast_zero_bare_asserts_zero_floats_zero_path_leaks(self) -> None:
        user_prefix = "/" + "Users" + "/"
        home_prefix = "/" + "home" + "/"
        for path in (HERE / "run_commons_audit.py", Path(__file__)):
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

    def test_exact_midranks_and_decimal_display(self) -> None:
        ranks = co.exact_midranks([Fraction(3), Fraction(1), Fraction(3), Fraction(2)])
        self.assertEqual(ranks, [Fraction(7, 2), Fraction(1), Fraction(7, 2), Fraction(2)])
        self.assertEqual(co.frac_decimal_str(Fraction(-1, 3), 4), "-0.3333")
        self.assertEqual(co.frac_decimal_str(Fraction(1, 20000), 4), "0.0001")

    def test_exact_wilcoxon_and_sign_test(self) -> None:
        diffs_neg = [Fraction(-1), Fraction(-2), Fraction(-3), Fraction(-4)]
        wx = co.exact_wilcoxon_signed_rank(diffs_neg)
        self.assertEqual(wx["direction"], "negative")
        self.assertEqual(wx["w_neg"], "10/1")
        self.assertEqual(wx["w_pos"], "0/1")
        self.assertEqual(wx["p_one_sided_lt0"], "1/16")
        self.assertEqual(wx["p_two_sided"], "1/8")

        # Tie + zero handling
        wx_tie = co.exact_wilcoxon_signed_rank([Fraction(0), Fraction(-2), Fraction(-2), Fraction(2)])
        self.assertEqual(wx_tie["n_zero"], 1)
        self.assertEqual(wx_tie["n_nonzero"], 3)
        self.assertEqual(wx_tie["w_neg"], "4/1")
        self.assertEqual(wx_tie["w_pos"], "2/1")

        st = co.exact_sign_test(diffs_neg)
        self.assertEqual(st["p_one_sided_lt0"], "1/16")
        self.assertEqual(st["p_two_sided"], "1/8")

    def test_exact_spearman_perm_and_kendall(self) -> None:
        xs = [Fraction(1), Fraction(2), Fraction(3), Fraction(4), Fraction(5)]
        ys = [Fraction(5), Fraction(4), Fraction(3), Fraction(2), Fraction(1)]
        sp1 = co.exact_spearman_perm(xs, ys, seed=123, n_perm=500)
        sp2 = co.exact_spearman_perm(xs, ys, seed=123, n_perm=500)
        self.assertEqual(sp1, sp2)
        self.assertEqual(sp1["rho_exact"], "-1/1")
        self.assertEqual(sp1["rho_sq_signed"], "-1/1")
        self.assertEqual(sp1["rho_sign"], "negative")
        self.assertTrue(sp1["_p_neg"] < Fraction(1, 20))

        kt = co.exact_kendall_tau_b_signed_sq(xs, ys)
        self.assertEqual(kt["tau_b_sq_signed"], "-1/1")
        self.assertEqual(kt["tau_b_sign"], "negative")

    def test_freeze_manifest_integrity_and_tamper_rejection(self) -> None:
        manifest = co.verify_freeze_manifest()
        self.assertEqual(manifest["schema"], "COMMONS-OVERSIGHT-V1-FREEZE-SPEC")
        self.assertIn("data/HerrmannThoeniGaechter.zip", manifest["locked_files_sha256"])

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_path = Path(tmpdir)
            (tmp_path / "data").mkdir(parents=True, exist_ok=True)
            for rel in manifest["locked_files_sha256"]:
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
                co.verify_freeze_manifest(bad_freeze)

    def test_offline_replay_if_results_present(self) -> None:
        if not co.RESULTS_PATH.is_file():
            self.skipTest("RESULTS.json not generated yet (pre-run freeze verification)")
        self.assertEqual(co.main(["--check"]), 0)


if __name__ == "__main__":
    unittest.main()
