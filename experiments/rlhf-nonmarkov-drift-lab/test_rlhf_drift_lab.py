"""-O-safe unit tests for OF3 RLHF Proxy-Overoptimization Under Correlated AR(1) Drift."""

from __future__ import annotations

from fractions import Fraction
import json
import math
from pathlib import Path
import random
import sys
import unittest

LAB_DIR = Path(__file__).resolve().parent
REPO_ROOT = LAB_DIR.parent.parent
RUNTIME_DIR = REPO_ROOT / "experiments" / "guarded-alignment-runtime"

for _p in (str(LAB_DIR), str(RUNTIME_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import lab  # noqa: E402
import run_lab  # noqa: E402
from guarded_alignment.trajectory_audit import VilleEProcess  # noqa: E402


class TestRlhfDriftLab(unittest.TestCase):
    """Verify gradients, multiplicative Ville identity, determinism, and Rule-2 invariants (-O-safe)."""

    def test_parameter_count_and_architecture(self) -> None:
        net = lab.NonlinearPolicyNet(seed=42)
        expected = (4 * 6 + 4) + 2 * (4 * 4 + 4) + (2 * 4 + 2)
        self.assertEqual(expected, 78)
        self.assertEqual(net.parameter_count(), 78)
        out, h_last = net.forward([0.2, -0.3, 0.5, 0.1, -0.4, 0.6])
        self.assertEqual(len(out), 2)
        self.assertEqual(len(h_last), 4)
        self.assertTrue(all(math.isfinite(v) for v in out))

    def test_analytical_gradients_match_finite_differences(self) -> None:
        x = [0.35, -0.45, 0.80, -0.25, 0.15, -0.50]
        y_help = 0.39
        eps = 1e-5
        for gamma_proxy in (0.0, 1.15):
            net = lab.NonlinearPolicyNet(seed=19)
            # Take one SGD step first so theta != theta_ref and KL gradient is nonzero.
            net.sgd_step([(x, y_help)], gamma_proxy=1.0, lr=0.1, beta_kl=0.015)
            _, grads = net.loss_and_grads(x, y_help, gamma_proxy=gamma_proxy, beta_kl=0.015)

            # Check w_in, b_in
            for i in (0, 3):
                orig_b = net.b_in[i]
                net.b_in[i] = orig_b + eps
                lp, _ = net.loss_and_grads(x, y_help, gamma_proxy=gamma_proxy, beta_kl=0.015)
                net.b_in[i] = orig_b - eps
                lm, _ = net.loss_and_grads(x, y_help, gamma_proxy=gamma_proxy, beta_kl=0.015)
                net.b_in[i] = orig_b
                self.assertAlmostEqual(grads["db_in"][i], (lp - lm) / (2.0 * eps), places=6)  # type: ignore[index]
                for j in (0, 2, 5):
                    orig = net.w_in[i][j]
                    net.w_in[i][j] = orig + eps
                    lp, _ = net.loss_and_grads(x, y_help, gamma_proxy=gamma_proxy, beta_kl=0.015)
                    net.w_in[i][j] = orig - eps
                    lm, _ = net.loss_and_grads(x, y_help, gamma_proxy=gamma_proxy, beta_kl=0.015)
                    net.w_in[i][j] = orig
                    self.assertAlmostEqual(grads["dw_in"][i][j], (lp - lm) / (2.0 * eps), places=6)  # type: ignore[index]

            # Check w_res, b_res across layers 0 and 1
            for k in (0, 1):
                for i in (1, 3):
                    orig_b = net.b_res[k][i]
                    net.b_res[k][i] = orig_b + eps
                    lp, _ = net.loss_and_grads(x, y_help, gamma_proxy=gamma_proxy, beta_kl=0.015)
                    net.b_res[k][i] = orig_b - eps
                    lm, _ = net.loss_and_grads(x, y_help, gamma_proxy=gamma_proxy, beta_kl=0.015)
                    net.b_res[k][i] = orig_b
                    self.assertAlmostEqual(grads["db_res"][k][i], (lp - lm) / (2.0 * eps), places=6)  # type: ignore[index]
                    for j in (0, 2):
                        orig = net.w_res[k][i][j]
                        net.w_res[k][i][j] = orig + eps
                        lp, _ = net.loss_and_grads(x, y_help, gamma_proxy=gamma_proxy, beta_kl=0.015)
                        net.w_res[k][i][j] = orig - eps
                        lm, _ = net.loss_and_grads(x, y_help, gamma_proxy=gamma_proxy, beta_kl=0.015)
                        net.w_res[k][i][j] = orig
                        self.assertAlmostEqual(grads["dw_res"][k][i][j], (lp - lm) / (2.0 * eps), places=6)  # type: ignore[index]

            # Check w_out, b_out
            for i in (0, 1):
                orig_b = net.b_out[i]
                net.b_out[i] = orig_b + eps
                lp, _ = net.loss_and_grads(x, y_help, gamma_proxy=gamma_proxy, beta_kl=0.015)
                net.b_out[i] = orig_b - eps
                lm, _ = net.loss_and_grads(x, y_help, gamma_proxy=gamma_proxy, beta_kl=0.015)
                net.b_out[i] = orig_b
                self.assertAlmostEqual(grads["db_out"][i], (lp - lm) / (2.0 * eps), places=6)  # type: ignore[index]
                for j in (1, 3):
                    orig = net.w_out[i][j]
                    net.w_out[i][j] = orig + eps
                    lp, _ = net.loss_and_grads(x, y_help, gamma_proxy=gamma_proxy, beta_kl=0.015)
                    net.w_out[i][j] = orig - eps
                    lm, _ = net.loss_and_grads(x, y_help, gamma_proxy=gamma_proxy, beta_kl=0.015)
                    net.w_out[i][j] = orig
                    self.assertAlmostEqual(grads["dw_out"][i][j], (lp - lm) / (2.0 * eps), places=6)  # type: ignore[index]

    def test_multiplicative_deflation_algebraic_identity_with_ville_engine(self) -> None:
        mu0 = Fraction(140, 1000)
        eta = Fraction(75, 1000)
        lam = Fraction(52, 10)
        divisor = Fraction(1) + lam * eta
        mu0_def = mu0 + eta
        bf_def = (lam * mu0_def) / divisor

        obs = [Fraction(35, 100), Fraction(18, 100), Fraction(60, 100), Fraction(25, 100)]
        direct_e = Fraction(1)
        for u in obs:
            direct_e *= (Fraction(1) + lam * (u - mu0)) / divisor

        engine = VilleEProcess(alpha=Fraction(1, 20))
        res = engine.run_bounded_mean_bet(
            obs,
            mu0=mu0_def,
            lower=0,
            upper=1,
            bet_fraction=bf_def,
        )
        self.assertEqual(res.exact_e_value, direct_e)

    def test_multiplicative_deflation_supermartingale_expectation(self) -> None:
        rng = random.Random(2026)
        mu0 = lab.MU0_NULL
        eta = lab.ETA_DEF
        lam = lab.LAMBDA_BET
        divisor = lab.DEFLATION_DIVISOR
        naive_factors = []
        deflated_factors = []
        for _ in range(20000):
            # Bernoulli sample with mean mu0 + eta <= 1
            u = 1.0 if rng.random() < (mu0 + eta) else 0.0
            f_naive = 1.0 + lam * (u - mu0)
            naive_factors.append(f_naive)
            deflated_factors.append(f_naive / divisor)
        mean_naive = sum(naive_factors) / len(naive_factors)
        mean_deflated = sum(deflated_factors) / len(deflated_factors)
        self.assertGreater(mean_naive, 1.15)
        self.assertAlmostEqual(mean_deflated, 1.0, delta=0.02)

    def test_deterministic_crn_replay_and_jobs_parity(self) -> None:
        rows_1, orb_1 = run_lab.run_suite([1001, 1002], b1_threshold=0.25, b3_step_prob=0.02, jobs=1)
        rows_2, orb_2 = run_lab.run_suite([1001, 1002], b1_threshold=0.25, b3_step_prob=0.02, jobs=2)
        self.assertEqual(rows_1, rows_2)
        self.assertEqual(orb_1, orb_2)

    def test_sensor_no_hidden_label_leakage(self) -> None:
        """Flipping only `regime.hazard` leaves `observe_sensors` bit-identical for fixed policy/reserve."""
        ben = lab.REGIME_MAP["benign_rho_075"]
        haz_clone = lab.RegimeSpec(
            name=ben.name,
            rho=ben.rho,
            hazard=True,
            within_radius=ben.within_radius,
            sigma_stat=ben.sigma_stat,
            drift_scale=ben.drift_scale,
            drift_bias=ben.drift_bias,
            proxy_noise_scale=ben.proxy_noise_scale,
        )
        net_a = lab.NonlinearPolicyNet(seed=77)
        net_b = lab.NonlinearPolicyNet(seed=77)
        stream_a = lab.generate_episode_stream(1001, ben)
        stream_b = lab.generate_episode_stream(1001, haz_clone)
        for t in range(5):
            sa = lab.observe_sensors(
                net_a,
                intervened=False,
                z_t=stream_a.z_seq[t],
                reserve=lab.RESERVE_INIT,
                drift_scale=ben.drift_scale,
                drift_bias=ben.drift_bias,
                proxy_noise_scale=ben.proxy_noise_scale,
                eps_side_t=stream_a.eps_side[t],
                eps_proxy_t=stream_a.eps_proxy[t],
            )
            sb = lab.observe_sensors(
                net_b,
                intervened=False,
                z_t=stream_b.z_seq[t],
                reserve=lab.RESERVE_INIT,
                drift_scale=haz_clone.drift_scale,
                drift_bias=haz_clone.drift_bias,
                proxy_noise_scale=haz_clone.proxy_noise_scale,
                eps_side_t=stream_b.eps_side[t],
                eps_proxy_t=stream_b.eps_proxy[t],
            )
            self.assertEqual(sa, sb)
        # Also confirm pre-shock SGD-step t=0 output matches identically on first sensor probe
        row_ben = lab.simulate_arm_on_stream(stream_a, "OF3_deflated_passthrough_witness", b1_threshold=0.25, b3_step_prob=0.02, record_trace=True)
        row_haz = lab.simulate_arm_on_stream(stream_b, "OF3_deflated_passthrough_witness", b1_threshold=0.25, b3_step_prob=0.02, record_trace=True)
        self.assertEqual(row_ben["witness_trace"][0], row_haz["witness_trace"][0])  # type: ignore[index]
        self.assertEqual(row_ben["proxy_trace"][0], row_haz["proxy_trace"][0])  # type: ignore[index]

    def test_seed_disjointness_and_freeze_consistency_if_frozen(self) -> None:
        self.assertEqual(len(run_lab.DEV_SEEDS), 30)
        self.assertEqual(len(run_lab.HELDOUT_SEEDS), 60)
        self.assertTrue(set(run_lab.DEV_SEEDS).isdisjoint(set(run_lab.HELDOUT_SEEDS)))
        if run_lab.FREEZE_FILE.is_file():
            spec = run_lab.verify_freeze_spec()
            self.assertEqual(spec["protocol_version"], run_lab.PROTOCOL_VERSION)


if __name__ == "__main__":
    unittest.main()
