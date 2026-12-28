#!/usr/bin/env python3
"""Unit & integrity tests for WALL2-PAIRED-REF-V1."""
from __future__ import annotations

import ast
import hashlib
import json
import sys
import unittest
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import run_wall2_killtest as w2  # noqa: E402


class TestExactMathAndGates(unittest.TestCase):
    def test_shock_residual_no_false_kill(self) -> None:
        res = w2.run_analytical_checks()
        self.assertTrue(res["gate_b_analytical_3param_pass"])
        by_tg = {row["theta_gamma"]: row for row in res["shock_residual_checks"]}
        self.assertEqual(by_tg["1/1"]["r_old"], "1/13")
        self.assertEqual(by_tg["1/10"]["r_old"], "7/37")
        self.assertEqual(by_tg["1/20"]["r_old"], "2/7")
        self.assertEqual(by_tg["1/100"]["r_old"], "26/41")
        self.assertTrue(by_tg["1/100"]["r_old_would_false_kill"])
        self.assertEqual(by_tg["1/100"]["fit_b"], "0/1")
        self.assertEqual(by_tg["1/100"]["weighted_sse"], "0/1")

    def test_ar1_contiguous_vs_independent(self) -> None:
        res = w2.run_analytical_checks()
        by_phi = {row["phi"]: row for row in res["ar1_contiguous_checks"]}
        self.assertFalse(by_phi["9/10"]["exceeds_old_kill_half"])
        self.assertFalse(by_phi["19/20"]["exceeds_old_kill_half"])
        self.assertTrue(by_phi["97/100"]["exceeds_old_kill_half"])
        self.assertTrue(by_phi["99/100"]["exceeds_old_kill_half"])
        self.assertEqual(res["independent_pure_1_over_c"]["r_old"], "1/16")
        self.assertEqual(res["independent_pure_1_over_c"]["fit_b"], "0/1")

    def test_ou_finite_tau_cap(self) -> None:
        res = w2.run_analytical_checks()
        self.assertTrue(res["gate_d_ou_collapse_cap_pass"])
        ou = res["ou_finite_tau"]
        self.assertEqual(ou["exact_cap"], "121/40")
        self.assertEqual(ou["static_bias_crossover"]["crossover_C"], 73)
        for row in ou["variational_bounds"]:
            self.assertTrue(row["strictly_below_cap"])

    def test_fitter_kills_real_floor_and_recovers_pure_1_over_c(self) -> None:
        pure_1c = {c: Fraction(1, c) for c in w2.C_VALUES}
        fit_1c = w2.fit_three_param_model(pure_1c)
        self.assertEqual(fit_1c["a"], Fraction(1))
        self.assertEqual(fit_1c["s"], Fraction(0))
        self.assertEqual(fit_1c["b"], Fraction(0))
        self.assertLessEqual(fit_1c["b"], w2.B_KILL)

        floor = {c: Fraction(1, 500) for c in w2.C_VALUES}
        fit_floor = w2.fit_three_param_model(floor)
        self.assertEqual(fit_floor["a"], Fraction(0))
        self.assertEqual(fit_floor["s"], Fraction(0))
        self.assertEqual(fit_floor["b"], Fraction(1, 500))
        self.assertGreater(fit_floor["b"], w2.B_KILL)

    def test_signal_survival_rejects_contaminated_ref(self) -> None:
        delta = Fraction(100)
        base = [Fraction(10), Fraction(12), Fraction(11)]
        clean_sig = [x + delta for x in base]
        contam_sig = list(base)
        self.assertTrue(w2.in_signal_band(w2.eval_signal_ratio(base, clean_sig, delta)))
        self.assertFalse(w2.in_signal_band(w2.eval_signal_ratio(base, contam_sig, delta)))

    def test_verdict_rule_matrix(self) -> None:
        both_ok = {"int_hash_mix": True, "mem_stream_checksum": True}
        one_ok = {"int_hash_mix": True, "mem_stream_checksum": False}
        none_ok = {"int_hash_mix": False, "mem_stream_checksum": False}
        self.assertEqual(w2.compute_overall_verdict(True, True, both_ok, True), "PASS")
        self.assertEqual(w2.compute_overall_verdict(True, True, one_ok, True), "MIXED")
        self.assertEqual(w2.compute_overall_verdict(True, True, none_ok, True), "DEFEATED")
        self.assertEqual(w2.compute_overall_verdict(False, True, both_ok, True), "DEFEATED")
        self.assertEqual(w2.compute_overall_verdict(True, False, both_ok, True), "DEFEATED")
        self.assertEqual(w2.compute_overall_verdict(True, True, both_ok, False), "DEFEATED")

    def test_zero_floats_in_verdict_and_fit_functions(self) -> None:
        src = (HERE / "run_wall2_killtest.py").read_text(encoding="utf-8")
        tree = ast.parse(src)
        protected = {
            "frac_mean",
            "frac_sample_var",
            "frac_sample_cov",
            "solve_linear_exact",
            "fit_nnls_linear_basis",
            "fit_three_param_model",
            "old_ratio_r",
            "in_signal_band",
            "ar1_avg_variance",
            "eval_signal_ratio",
            "evaluate_mode_series",
            "compute_overall_verdict",
        }
        for node in ast.walk(tree):
            if isinstance(node, ast.FunctionDef) and node.name in protected:
                for sub in ast.walk(node):
                    if isinstance(sub, ast.Constant) and isinstance(sub.value, float):
                        self.fail(f"Float literal {sub.value!r} in {node.name}")
                    if isinstance(sub, ast.Call) and isinstance(sub.func, ast.Name) and sub.func.id == "float":
                        self.fail(f"float() call in {node.name}")

    def test_freeze_spec_integrity(self) -> None:
        freeze_path = HERE / "FREEZE-SPEC.json"
        if not freeze_path.exists():
            self.skipTest("FREEZE-SPEC.json not yet written")
        spec = json.loads(freeze_path.read_text(encoding="utf-8"))
        for fname, expected in spec["sha256"].items():
            h = hashlib.sha256((HERE / fname).read_bytes()).hexdigest()
            self.assertEqual(h, expected, f"SHA-256 mismatch for {fname}")

    def test_outputs_have_no_home_paths_and_valid_status(self) -> None:
        for fname in ("RESULTS.json", "RESULTS.md", "status.json"):
            p = HERE / fname
            if p.exists():
                txt = p.read_text(encoding="utf-8")
                self.assertNotIn("/Users/", txt, f"Absolute /Users/ path leaked into {fname}")
        status_path = HERE / "status.json"
        if status_path.exists():
            st = json.loads(status_path.read_text(encoding="utf-8"))
            self.assertEqual(st["schema"], "empirical-verdict-manifest/v1")
            self.assertEqual(st["standing"], "external-world")
            self.assertIn(st["overall_verdict"], {"PASS", "MIXED", "DEFEATED"})
            self.assertEqual(
                st["freeze_spec_sha256"],
                hashlib.sha256((HERE / "FREEZE-SPEC.json").read_bytes()).hexdigest(),
            )
            self.assertEqual(
                st["manifest_sha256"],
                hashlib.sha256((HERE / "RESULTS.json").read_bytes()).hexdigest(),
            )
            self.assertEqual(
                st["results_sha256"],
                hashlib.sha256((HERE / "RESULTS.md").read_bytes()).hexdigest(),
            )


if __name__ == "__main__":
    unittest.main(verbosity=2)
