#!/usr/bin/env python3
"""Unit & integrity tests for WALL2-PAIRED-REF-V2-IV (zero bare asserts, -O safe)."""
from __future__ import annotations

import ast
import hashlib
import json
import sys
import unittest
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE))

import run_wall2_v2 as w2  # noqa: E402


class TestWall2V2(unittest.TestCase):
    def test_analytical_checks_and_eiv_consistency(self) -> None:
        res = w2.run_analytical_checks()
        self.assertTrue(res["gate_b_analytical_pass"])
        self.assertTrue(res["pure_1_over_c_ok"])
        self.assertTrue(res["pure_floor_ok"])
        self.assertTrue(res["mixed_model_ok"])
        self.assertTrue(res["eiv_consistency_check"]["ok"])
        self.assertEqual(res["eiv_consistency_check"]["iv_beta"], "1/1")
        self.assertEqual(res["eiv_consistency_check"]["ols_beta_attenuated"], "1/2")
        self.assertEqual(res["ou_finite_tau_cap"]["exact_cap"], "121/40")

    def test_iv_two_ref_denominator_guard(self) -> None:
        # Uncorrelated R1, R2 -> guarded fallback to 0
        r1 = [Fraction(1), Fraction(-1), Fraction(1), Fraction(-1)]
        r2 = [Fraction(1), Fraction(1), Fraction(-1), Fraction(-1)]
        y = [Fraction(2), Fraction(-2), Fraction(2), Fraction(-2)]
        out = w2.fit_iv_two_ref_beta(y, r1, r2)
        self.assertTrue(out["guarded_fallback"])
        self.assertEqual(out["beta"], Fraction(0))

        # Negative cov(R1, R2) -> guarded fallback to 0
        r2_neg = [-x for x in r1]
        out_neg = w2.fit_iv_two_ref_beta(y, r1, r2_neg)
        self.assertTrue(out_neg["guarded_fallback"])
        self.assertEqual(out_neg["beta"], Fraction(0))

        # Strong common factor -> exact recovery without fallback
        z = [Fraction(1), Fraction(2), Fraction(3), Fraction(4), Fraction(5), Fraction(6)]
        out_ok = w2.fit_iv_two_ref_beta([2 * v for v in z], z, z)
        self.assertFalse(out_ok["guarded_fallback"])
        self.assertEqual(out_ok["beta"], Fraction(2))

    def test_shrunk_per_depth_behavior(self) -> None:
        # Perfect slope=1 -> exact 1
        x = [Fraction(i) for i in range(1, 21)]
        fit_id = w2.fit_shrunk_ols_beta(x, x)
        self.assertFalse(fit_id["guarded_fallback"])
        self.assertEqual(fit_id["beta"], Fraction(1))

        # Orthogonal noise -> stays near 0, does not cheat to 1
        r1 = [Fraction(1 if (i % 2 == 0) else -1) for i in range(64)]
        y = [Fraction(1 if ((i // 2) % 2 == 0) else -1) for i in range(64)]
        fit_orth = w2.fit_shrunk_ols_beta(y, r1)
        self.assertEqual(fit_orth["beta_ols"], Fraction(0))
        self.assertLess(fit_orth["beta"], Fraction(1, 10))

    def test_ratio_baseline_and_unit_sub(self) -> None:
        # Multiplicative drift scales canceled exactly by ratio_baseline
        s = [Fraction(100), Fraction(150), Fraction(200), Fraction(250)]
        q = w2.eval_ratio_residuals(s, s)
        self.assertEqual(q, [Fraction(1)] * 4)
        self.assertEqual(w2.frac_sample_var(q), Fraction(0))
        # Unit subtraction also cancels equal timings
        u = w2.eval_linear_residuals(s, s, Fraction(1))
        self.assertEqual(u, [Fraction(0)] * 4)

    def test_robust_summaries(self) -> None:
        xs = [Fraction(10), Fraction(11), Fraction(12), Fraction(13), Fraction(1000)]
        self.assertEqual(w2.frac_median(xs), Fraction(12))
        self.assertEqual(w2.frac_trimmed_mean(xs, 1, 5), Fraction(12))
        hl_xs = [Fraction(1), Fraction(2), Fraction(3)]
        self.assertEqual(w2.frac_hodges_lehmann(hl_xs), Fraction(2))
        self.assertGreater(w2.frac_mad_sq_scaled(xs), Fraction(0))

    def test_signal_survival_rejects_contaminated(self) -> None:
        delta = Fraction(50)
        mu = Fraction(200)
        base_y = [Fraction(200), Fraction(204), Fraction(196)]
        base_r = [Fraction(200), Fraction(204), Fraction(196)]
        sig_y = [y + delta for y in base_y]
        contam_r = [r + delta for r in base_r]

        # Additive
        b_res = w2.eval_linear_residuals(base_y, base_r, Fraction(1))
        s_res = w2.eval_linear_residuals(sig_y, base_r, Fraction(1))
        c_res = w2.eval_linear_residuals(sig_y, contam_r, Fraction(1))
        self.assertTrue(w2.in_signal_band(w2.eval_additive_signal_ratio(b_res, s_res, delta)))
        self.assertFalse(w2.in_signal_band(w2.eval_additive_signal_ratio(b_res, c_res, delta)))

        # Ratio
        bq = w2.eval_ratio_residuals(base_y, base_r)
        sq = w2.eval_ratio_residuals(sig_y, base_r)
        cq = w2.eval_ratio_residuals(sig_y, contam_r)
        self.assertTrue(w2.in_signal_band(w2.eval_ratio_signal_recovery(bq, sq, delta, mu)))
        self.assertFalse(w2.in_signal_band(w2.eval_ratio_signal_recovery(bq, cq, delta, mu)))

    def test_verdict_rule_and_load_confounding(self) -> None:
        both = {"int_hash_mix": True, "mem_stream_checksum": True}
        one = {"int_hash_mix": True, "mem_stream_checksum": False}
        none = {"int_hash_mix": False, "mem_stream_checksum": False}
        self.assertEqual(w2.compute_unconditional_verdict(True, True, both), "PASS")
        self.assertEqual(w2.compute_unconditional_verdict(True, True, one), "MIXED")
        self.assertEqual(w2.compute_unconditional_verdict(True, True, none), "DEFEATED")
        self.assertEqual(w2.compute_unconditional_verdict(False, True, both), "DEFEATED")

        quiet = w2.compute_study_verdicts("PASS", 450, 12)
        self.assertFalse(quiet["host_load_confounded"])
        self.assertEqual(quiet["study_verdict"], "PASS")
        self.assertEqual(quiet["status_manifest_verdict"], "PASS")

        loud = w2.compute_study_verdicts("PASS", 1380, 12)
        self.assertTrue(loud["host_load_confounded"])
        self.assertEqual(loud["study_verdict"], "HOST_LOAD_CONFOUNDED")
        self.assertEqual(loud["status_manifest_verdict"], "INCONCLUSIVE")
        self.assertEqual(loud["unconditional_gate_verdict"], "PASS")

    def test_zero_bare_asserts_in_v2_files(self) -> None:
        for fname in ("run_wall2_v2.py", "test_wall2_v2.py"):
            tree = ast.parse((HERE / fname).read_text(encoding="utf-8"))
            for node in ast.walk(tree):
                if isinstance(node, ast.Assert):
                    self.fail(f"Bare assert statement found in {fname}:{node.lineno}")

    def test_zero_floats_in_verdict_and_estimator_functions(self) -> None:
        tree = ast.parse((HERE / "run_wall2_v2.py").read_text(encoding="utf-8"))
        protected = {
            "quantize_frac",
            "frac_mean",
            "frac_median",
            "frac_trimmed_slice",
            "frac_trimmed_mean",
            "frac_mad_sq_scaled",
            "frac_hodges_lehmann",
            "frac_sample_var",
            "frac_sample_cov",
            "frac_r2",
            "solve_linear_exact",
            "fit_nnls_linear_basis",
            "fit_three_param_model",
            "in_signal_band",
            "fit_iv_two_ref_beta",
            "fit_shrunk_ols_beta",
            "fit_ols_beta",
            "eval_ratio_residuals",
            "eval_linear_residuals",
            "crossfit_linear_series",
            "eval_additive_signal_ratio",
            "eval_ratio_signal_recovery",
            "compute_unconditional_verdict",
            "compute_study_verdicts",
        }
        for node in ast.walk(tree):
            if isinstance(node, ast.FunctionDef) and node.name in protected:
                for sub in ast.walk(node):
                    if isinstance(sub, ast.Constant) and isinstance(sub.value, float):
                        self.fail(f"Float literal {sub.value!r} in {node.name}")
                    if isinstance(sub, ast.Call) and isinstance(sub.func, ast.Name) and sub.func.id == "float":
                        self.fail(f"float() call in {node.name}")

    def test_freeze_spec_and_outputs_hygiene(self) -> None:
        freeze_path = HERE / "FREEZE-SPEC.json"
        if not freeze_path.exists():
            self.skipTest("FREEZE-SPEC.json not yet written")
        spec = json.loads(freeze_path.read_text(encoding="utf-8"))
        self.assertNotIn("freeze_commit", spec)
        self.assertIn("no_live_code_reason", spec)
        self.assertEqual(spec["parameters"]["b_kill"], "1/2500")
        for rel_path, expected in spec["locked_sha256"].items():
            actual = hashlib.sha256((REPO_ROOT / rel_path).read_bytes()).hexdigest()
            self.assertEqual(actual, expected, f"SHA-256 mismatch for {rel_path}")

        for fname in ("RESULTS.json", "RESULTS.md", "status.json"):
            p = HERE / fname
            if p.exists():
                txt = p.read_text(encoding="utf-8")
                self.assertNotIn("/Users/", txt, f"Leaked /Users/ path in {fname}")

        status_path = HERE / "status.json"
        if status_path.exists():
            st = json.loads(status_path.read_text(encoding="utf-8"))
            self.assertEqual(st["schema"], "empirical-verdict-manifest/v1")
            self.assertEqual(st["standing"], "external-world")
            self.assertEqual(st["manifest_sha256"], w2.compute_manifest_sha256(st))
            self.assertEqual(
                st["freeze_spec_sha256"],
                hashlib.sha256(freeze_path.read_bytes()).hexdigest(),
            )
            self.assertEqual(
                st["results_sha256"],
                hashlib.sha256((HERE / "RESULTS.md").read_bytes()).hexdigest(),
            )


if __name__ == "__main__":
    unittest.main(verbosity=2)
