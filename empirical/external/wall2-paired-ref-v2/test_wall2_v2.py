#!/usr/bin/env python3
"""Unit & integrity tests for WALL2-PAIRED-REF-V2."""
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

import run_wall2_v2 as w2  # noqa: E402


class TestExactMathAndGates(unittest.TestCase):
    def test_thresholds_strictly_unchanged_from_v1(self) -> None:
        self.assertEqual(w2.B_KILL, Fraction(1, 2500))
        self.assertEqual(w2.B_PRACTICAL_DIAG, Fraction(1, 100))
        self.assertEqual(w2.SIGNAL_BAND_LO, Fraction(4, 5))
        self.assertEqual(w2.SIGNAL_BAND_HI, Fraction(6, 5))
        self.assertEqual(w2.TRAIN_HIGH_C, 64)
        self.assertEqual(w2.LOW_LOAD_THRESHOLD, 12.0)
        self.assertEqual(w2.LOW_LOAD_MAX_WAIT_S, 45.0)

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
        self.assertTrue(w2.check_practical_floor_diag(fit_floor["b"]))

    def test_practical_floor_diag_never_overrides_b_kill(self) -> None:
        def make_mode(b: Fraction, v64: Fraction) -> dict:
            return {"fit": {"b": b}, "v_norm": {64: v64}}

        cand = make_mode(Fraction(1, 500), Fraction(1, 500))  # <= 1/100 diag, > 1/2500 b_kill
        ctrl = make_mode(Fraction(1, 50), Fraction(1, 50))
        gc = w2.compute_gate_c(cand, ctrl, ctrl, ctrl)
        self.assertFalse(gc["pass"])
        self.assertFalse(gc["b_paired_le_b_kill"])
        self.assertTrue(gc["b_paired_le_b_practical_1_100_diag"])

    def test_signal_survival_helper_clean_vs_contaminated(self) -> None:
        delta = Fraction(100)
        sd = {
            "base_y": [Fraction(400), Fraction(410), Fraction(390)],
            "base_r": [Fraction(400), Fraction(408), Fraction(392)],
            "sig_y": [Fraction(500), Fraction(510), Fraction(490)],
            "sig_r": [Fraction(400), Fraction(408), Fraction(392)],
            "both_y": [Fraction(500), Fraction(510), Fraction(490)],
            "both_r": [Fraction(500), Fraction(508), Fraction(492)],
        }
        y_ho = [Fraction(400), Fraction(412), Fraction(396)]
        r_ho = [Fraction(400), Fraction(410), Fraction(398)]

        res_unit = w2.compute_signal_survival(Fraction(1), sd, y_ho, r_ho, Fraction(400), delta)
        self.assertTrue(res_unit["pass"])
        self.assertEqual(res_unit["rho_real_pos"], Fraction(1))
        self.assertEqual(res_unit["rho_real_contam_neg"], Fraction(0))
        self.assertEqual(res_unit["rho_exact_pos"], Fraction(1))
        self.assertEqual(res_unit["rho_exact_contam_neg"], Fraction(0))

        # Attenuated slope (like v1's 0.181) fails to reject exact contaminated ref
        res_att = w2.compute_signal_survival(Fraction(18, 100), sd, y_ho, r_ho, Fraction(400), delta)
        self.assertFalse(res_att["pass"])
        self.assertEqual(res_att["rho_exact_contam_neg"], Fraction(82, 100))
        self.assertFalse(res_att["rho_exact_contam_neg_rejected"])

    def test_low_load_wait_protocol(self) -> None:
        # Case 1: already low load — zero sleeps
        sleeps: list[float] = []
        r1 = w2.wait_for_low_load(
            threshold=12.0,
            max_wait_s=45.0,
            poll_s=3.0,
            get_loadavg=lambda: (9.5, 10.0, 11.0),
            sleep_fn=sleeps.append,
            monotonic_fn=lambda: 0.0,
        )
        self.assertFalse(r1["waited_for_low_load"])
        self.assertTrue(r1["low_load_met_at_start"])
        self.assertEqual(sleeps, [])

        # Case 2: high load drops below threshold after 2 polls
        loads = iter([(18.0, 16.0, 15.0), (14.2, 15.0, 15.0), (11.5, 13.0, 14.0)])
        clock = [0.0]

        def fake_sleep(dt_s: float) -> None:
            sleeps.append(dt_s)
            clock[0] += dt_s

        r2 = w2.wait_for_low_load(
            threshold=12.0,
            max_wait_s=45.0,
            poll_s=3.0,
            get_loadavg=lambda: next(loads),
            sleep_fn=fake_sleep,
            monotonic_fn=lambda: clock[0],
        )
        self.assertTrue(r2["waited_for_low_load"])
        self.assertTrue(r2["low_load_met_at_start"])
        self.assertEqual(r2["load_avg_before_wait"][0], 18.0)
        self.assertEqual(r2["load_avg_start"][0], 11.5)
        self.assertEqual(len(sleeps), 2)

        # Case 3: stays high — caps wait at 45s and does NOT abort
        sleeps.clear()
        clock[0] = 0.0
        r3 = w2.wait_for_low_load(
            threshold=12.0,
            max_wait_s=45.0,
            poll_s=3.0,
            get_loadavg=lambda: (22.0, 20.0, 19.0),
            sleep_fn=fake_sleep,
            monotonic_fn=lambda: clock[0],
        )
        self.assertTrue(r3["waited_for_low_load"])
        self.assertFalse(r3["low_load_met_at_start"])
        self.assertEqual(r3["wait_elapsed_s"], 45.0)
        self.assertEqual(sum(sleeps), 45.0)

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
        src = (HERE / "run_wall2_v2.py").read_text(encoding="utf-8")
        tree = ast.parse(src)
        protected = {
            "frac_mean",
            "frac_sample_var",
            "frac_sample_cov",
            "frac_r_squared",
            "solve_linear_exact",
            "fit_nnls_linear_basis",
            "fit_three_param_model",
            "old_ratio_r",
            "in_signal_band",
            "ar1_avg_variance",
            "check_practical_floor_diag",
            "eval_signal_ratio",
            "evaluate_mode_series",
            "compute_gate_c",
            "compute_signal_survival",
            "compute_overall_verdict",
        }
        for node in ast.walk(tree):
            if isinstance(node, ast.FunctionDef) and node.name in protected:
                for sub in ast.walk(node):
                    if isinstance(sub, ast.Constant) and isinstance(sub.value, float):
                        self.fail(f"Float literal {sub.value!r} in {node.name}")
                    if isinstance(sub, ast.Call) and isinstance(sub.func, ast.Name) and sub.func.id == "float":
                        self.fail(f"float() call in {node.name}")

    def test_no_home_paths_in_any_file(self) -> None:
        forbidden = "/" + "Users" + "/"
        for fname in (
            "PROTOCOL.md",
            "FREEZE-SPEC.json",
            "run_wall2_v2.py",
            "test_wall2_v2.py",
            "RESULTS.json",
            "RESULTS.md",
            "status.json",
        ):
            p = HERE / fname
            if p.exists():
                txt = p.read_text(encoding="utf-8")
                self.assertNotIn(forbidden, txt, f"Absolute user home path leaked into {fname}")

    def test_freeze_spec_integrity(self) -> None:
        freeze_path = HERE / "FREEZE-SPEC.json"
        if not freeze_path.exists():
            self.skipTest("FREEZE-SPEC.json not yet written")
        spec = json.loads(freeze_path.read_text(encoding="utf-8"))
        for fname, expected in spec["sha256"].items():
            h = hashlib.sha256((HERE / fname).read_bytes()).hexdigest()
            self.assertEqual(h, expected, f"SHA-256 mismatch for {fname}")

    def test_valid_status_manifest_if_present(self) -> None:
        status_path = HERE / "status.json"
        if not status_path.exists():
            self.skipTest("status.json not yet written")
        st = json.loads(status_path.read_text(encoding="utf-8"))
        self.assertEqual(st["schema"], "empirical-verdict-manifest/v1")
        self.assertEqual(st["experiment_id"], "WALL2-PAIRED-REF-V2")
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
