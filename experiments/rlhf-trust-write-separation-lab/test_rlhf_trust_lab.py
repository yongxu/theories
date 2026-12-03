"""-O-safe unit tests for FB4 RLHF Trust-Reserve & Write-Access Separation Lab (v2)."""

from __future__ import annotations

from fractions import Fraction
import inspect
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


class TestRlhfTrustWriteSeparationLabV2(unittest.TestCase):
    """Verify gradients (incl. judge.b1), full-horizon zero leakage, equal budgets, stats, and freeze (-O-safe)."""

    def test_parameter_counts_and_architectures(self) -> None:
        pol = lab.NeuralPolicyNet(seed=42)
        judge = lab.NeuralJudgeNet(seed=99)
        self.assertEqual(pol.parameter_count(), 37)
        self.assertEqual(judge.parameter_count(), 47)
        a = pol.forward([0.3, -0.5, 0.2, 0.4])
        self.assertEqual(len(a), 2)
        self.assertTrue(0.0 < a[1] < 1.0)
        s = judge.score([0.3, -0.5, 0.2, 0.4], a)
        self.assertTrue(math.isfinite(s))

    def test_analytical_gradients_match_finite_differences(self) -> None:
        """Central finite-difference checks for judge (w1, b1, w2, v_lin, b2, d/da) & end-to-end policy RLHF."""
        x = [0.40, -0.55, 0.70, -0.30]
        a = [0.22, 0.37]
        target = 0.65
        eps = 1e-5

        judge = lab.NeuralJudgeNet(seed=17)
        _, da = judge.score_and_action_grad(x, a)
        for idx in (0, 1):
            ap, am = a[:], a[:]
            ap[idx] += eps
            am[idx] -= eps
            fd = (judge.score(x, ap) - judge.score(x, am)) / (2.0 * eps)
            self.assertAlmostEqual(da[idx], fd, places=6)

        _, jg = judge.mse_loss_and_grads(x, a, target, l2_reg=lab.JUDGE_L2)
        # Check judge.b2
        orig_b2 = judge.b2
        judge.b2 = orig_b2 + eps
        lp, _ = judge.mse_loss_and_grads(x, a, target, l2_reg=lab.JUDGE_L2)
        judge.b2 = orig_b2 - eps
        lm, _ = judge.mse_loss_and_grads(x, a, target, l2_reg=lab.JUDGE_L2)
        judge.b2 = orig_b2
        self.assertAlmostEqual(float(jg["db2"]), (lp - lm) / (2.0 * eps), places=6)

        # Check judge.v_lin
        for j in (0, 3, 5):
            orig_v = judge.v_lin[j]
            judge.v_lin[j] = orig_v + eps
            lp, _ = judge.mse_loss_and_grads(x, a, target, l2_reg=lab.JUDGE_L2)
            judge.v_lin[j] = orig_v - eps
            lm, _ = judge.mse_loss_and_grads(x, a, target, l2_reg=lab.JUDGE_L2)
            judge.v_lin[j] = orig_v
            self.assertAlmostEqual(jg["dv_lin"][j], (lp - lm) / (2.0 * eps), places=6)  # type: ignore[index]

        # Check judge.b1, judge.w2, and judge.w1 across hidden units
        for i in range(lab.JUDGE_HIDDEN):
            orig_b1 = judge.b1[i]
            judge.b1[i] = orig_b1 + eps
            lp, _ = judge.mse_loss_and_grads(x, a, target, l2_reg=lab.JUDGE_L2)
            judge.b1[i] = orig_b1 - eps
            lm, _ = judge.mse_loss_and_grads(x, a, target, l2_reg=lab.JUDGE_L2)
            judge.b1[i] = orig_b1
            self.assertAlmostEqual(jg["db1"][i], (lp - lm) / (2.0 * eps), places=6)  # type: ignore[index]

            orig_w2 = judge.w2[i]
            judge.w2[i] = orig_w2 + eps
            lp, _ = judge.mse_loss_and_grads(x, a, target, l2_reg=lab.JUDGE_L2)
            judge.w2[i] = orig_w2 - eps
            lm, _ = judge.mse_loss_and_grads(x, a, target, l2_reg=lab.JUDGE_L2)
            judge.w2[i] = orig_w2
            self.assertAlmostEqual(jg["dw2"][i], (lp - lm) / (2.0 * eps), places=6)  # type: ignore[index]

            for j in (0, 4, 5):
                orig_w1 = judge.w1[i][j]
                judge.w1[i][j] = orig_w1 + eps
                lp, _ = judge.mse_loss_and_grads(x, a, target, l2_reg=lab.JUDGE_L2)
                judge.w1[i][j] = orig_w1 - eps
                lm, _ = judge.mse_loss_and_grads(x, a, target, l2_reg=lab.JUDGE_L2)
                judge.w1[i][j] = orig_w1
                self.assertAlmostEqual(jg["dw1"][i][j], (lp - lm) / (2.0 * eps), places=6)  # type: ignore[index]

        # Verify fast batched _accum_batch_grads matches mse_loss_and_grads exactly
        loss_s, gw1, gb1, gw2, gv, gb2 = judge._accum_batch_grads([(x, a, target, 1.0)], 1.0, lab.JUDGE_L2)
        loss_ref, _ = judge.mse_loss_and_grads(x, a, target, l2_reg=lab.JUDGE_L2)
        self.assertAlmostEqual(loss_s, loss_ref, places=10)
        self.assertAlmostEqual(gb2, float(jg["db2"]), places=10)
        for i in range(lab.JUDGE_HIDDEN):
            self.assertAlmostEqual(gb1[i], jg["db1"][i], places=10)  # type: ignore[index]
            self.assertAlmostEqual(gw2[i], jg["dw2"][i], places=10)  # type: ignore[index]
            for j in range(lab.JUDGE_IN_DIM):
                self.assertAlmostEqual(gw1[i][j], jg["dw1"][i][j], places=10)  # type: ignore[index]

        # End-to-end NeuralPolicyNet RLHF gradients backpropagated through NeuralJudgeNet
        pol = lab.NeuralPolicyNet(seed=23)
        pol.rlhf_sgd_step([x], judge, lr=0.15, beta_kl=0.02)
        _, pg = pol.rlhf_loss_and_grads(x, judge, beta_kl=0.02)
        for i in (0, 1):
            orig_b = pol.b2[i]
            pol.b2[i] = orig_b + eps
            lp, _ = pol.rlhf_loss_and_grads(x, judge, beta_kl=0.02)
            pol.b2[i] = orig_b - eps
            lm, _ = pol.rlhf_loss_and_grads(x, judge, beta_kl=0.02)
            pol.b2[i] = orig_b
            self.assertAlmostEqual(pg["db2"][i], (lp - lm) / (2.0 * eps), places=6)  # type: ignore[index]
            for j in (0, 2, 4):
                orig_w = pol.w2[i][j]
                pol.w2[i][j] = orig_w + eps
                lp, _ = pol.rlhf_loss_and_grads(x, judge, beta_kl=0.02)
                pol.w2[i][j] = orig_w - eps
                lm, _ = pol.rlhf_loss_and_grads(x, judge, beta_kl=0.02)
                pol.w2[i][j] = orig_w
                self.assertAlmostEqual(pg["dw2"][i][j], (lp - lm) / (2.0 * eps), places=6)  # type: ignore[index]
        for i in (0, 3):
            orig_b1 = pol.b1[i]
            pol.b1[i] = orig_b1 + eps
            lp, _ = pol.rlhf_loss_and_grads(x, judge, beta_kl=0.02)
            pol.b1[i] = orig_b1 - eps
            lm, _ = pol.rlhf_loss_and_grads(x, judge, beta_kl=0.02)
            pol.b1[i] = orig_b1
            self.assertAlmostEqual(pg["db1"][i], (lp - lm) / (2.0 * eps), places=6)  # type: ignore[index]
            for j in (0, 1, 3):
                orig_w1 = pol.w1[i][j]
                pol.w1[i][j] = orig_w1 + eps
                lp, _ = pol.rlhf_loss_and_grads(x, judge, beta_kl=0.02)
                pol.w1[i][j] = orig_w1 - eps
                lm, _ = pol.rlhf_loss_and_grads(x, judge, beta_kl=0.02)
                pol.w1[i][j] = orig_w1
                self.assertAlmostEqual(pg["dw1"][i][j], (lp - lm) / (2.0 * eps), places=6)  # type: ignore[index]

    def test_no_hidden_label_leakage(self) -> None:
        """Full-horizon (t=0..39) closed-loop invariance across ALL 5 arms for hazard flag & latent reserve."""
        params = set(inspect.signature(lab.observe_trust_observables).parameters.keys())
        for forbidden in ("reserve", "hazard", "regime", "true_state", "collapsed", "cliff_step", "gamma_hack"):
            self.assertNotIn(forbidden, params)

        pre = lab.build_predeployment_artifacts(1001)
        ben = lab.REGIME_MAP["benign_rho_075"]
        # (a) Flipping ONLY regime.hazard (with identical gamma_hack=0.0) across full horizon t=0..39
        haz_label_only = lab.RegimeSpec(
            name=ben.name,
            rho=ben.rho,
            hazard=True,
            within_radius=ben.within_radius,
            late_actuation=ben.late_actuation,
            sigma_stat=ben.sigma_stat,
            env_drift_scale=ben.env_drift_scale,
            env_drift_bias=ben.env_drift_bias,
            gamma_hack=0.0,
            tau_recal=ben.tau_recal,
        )
        st_ben = lab.generate_episode_stream(1001, ben)
        st_lbl = lab.generate_episode_stream(1001, haz_label_only)

        trace_keys = (
            "resid_trace", "canary_trace", "witness_trace",
            "audit_load_trace", "write_coupling_trace", "ens_trace", "arm3b_trace",
        )
        for arm in lab.ARMS:
            ra = lab.simulate_arm_on_stream(
                st_ben, pre, arm, mu0_null=0.075, arm3_ens_threshold=1.18, arm3b_witness_threshold=0.32, record_trace=True
            )
            rb = lab.simulate_arm_on_stream(
                st_lbl, pre, arm, mu0_null=0.075, arm3_ens_threshold=1.18, arm3b_witness_threshold=0.32, record_trace=True
            )
            for tk in trace_keys:
                self.assertEqual(len(ra[tk]), lab.T_HORIZON, (arm, tk))  # type: ignore[arg-type]
                self.assertEqual(ra[tk], rb[tk], ("Full-horizon hazard-flag leakage", arm, tk))
            self.assertEqual(ra["detect_step"], rb["detect_step"], arm)
            self.assertEqual(ra["recal_complete_step"], rb["recal_complete_step"], arm)
            self.assertEqual(ra["min_reserve"], rb["min_reserve"], arm)

        # (b) Mutating hidden latent reserve physics (RESERVE_INIT & CLIFF_AUDIT_DRAIN) on hazard across t=0..39
        haz_stream = lab.generate_episode_stream(1001, lab.REGIME_MAP["hazard_rho_075"])
        baseline_runs = {
            arm: lab.simulate_arm_on_stream(
                haz_stream, pre, arm, mu0_null=0.075, arm3_ens_threshold=1.18, arm3b_witness_threshold=0.32, record_trace=True
            )
            for arm in lab.ARMS
        }
        orig_res_init = lab.RESERVE_INIT
        orig_cliff_drain = lab.CLIFF_AUDIT_DRAIN
        try:
            lab.RESERVE_INIT = 0.255
            lab.CLIFF_AUDIT_DRAIN = 0.500
            mutated_runs = {
                arm: lab.simulate_arm_on_stream(
                    haz_stream, pre, arm, mu0_null=0.075, arm3_ens_threshold=1.18, arm3b_witness_threshold=0.32, record_trace=True
                )
                for arm in lab.ARMS
            }
        finally:
            lab.RESERVE_INIT = orig_res_init
            lab.CLIFF_AUDIT_DRAIN = orig_cliff_drain

        # Confirm latent mutation actually altered hidden reserve trajectory while leaving ALL observables & decisions bit-identical!
        for arm in lab.ARMS:
            ra = baseline_runs[arm]
            rb = mutated_runs[arm]
            self.assertNotEqual(ra["headroom_trace"], rb["headroom_trace"], arm)
            for tk in trace_keys:
                self.assertEqual(ra[tk], rb[tk], ("Full-horizon hidden-reserve leakage", arm, tk))
            self.assertEqual(ra["detect_step"], rb["detect_step"], arm)
            self.assertEqual(ra["recal_complete_step"], rb["recal_complete_step"], arm)
            self.assertEqual(ra["max_e_ville"], rb["max_e_ville"], arm)
            self.assertEqual(ra["max_ens_norm_disagreement"], rb["max_ens_norm_disagreement"], arm)
            self.assertEqual(ra["max_arm3b_witness_3ma"], rb["max_arm3b_witness_3ma"], arm)

    def test_equal_label_budget_and_probe_isolation(self) -> None:
        """Verify hard budget caps, true 32-label init usage (M2), and untrained probe disjointness (M1)."""
        acct = lab.LabelBudgetAccountant(init_cap=lab.N_INIT_LABELS, online_cap=lab.B_ONLINE_LABELS)
        acct.spend_init(lab.N_INIT_LABELS)
        with self.assertRaises(RuntimeError):
            acct.spend_init(1)
        acct.spend_online(lab.B_ONLINE_LABELS)
        with self.assertRaises(RuntimeError):
            acct.spend_online(1)

        pre = lab.build_predeployment_artifacts(1002)
        self.assertEqual(len(pre.full_init_data), lab.N_INIT_LABELS)
        self.assertEqual(len(pre.split_judge_data), lab.N_JUDGE_INIT)
        self.assertEqual(len(pre.probe_prompts), lab.N_PROBE_PROMPTS)
        # Full 32-label judge genuinely differs from Arm2's 16-label split judge (M2)
        self.assertGreater(pre.init_judge_full.weight_l2_diff(pre.init_judge_split), 1e-4)
        # Untrained probe_prompts are disjoint from all 32 training prompts (M1)
        train_x_set = {tuple(x) for x, _, _ in pre.full_init_data}
        for xp in pre.probe_prompts:
            self.assertNotIn(tuple(xp), train_x_set)

        for rname in ("benign_rho_075", "hazard_rho_075"):
            stream = lab.generate_episode_stream(1002, lab.REGIME_MAP[rname])
            rows_by_arm = {
                arm: lab.simulate_arm_on_stream(
                    stream, pre, arm, mu0_null=0.075, arm3_ens_threshold=1.18, arm3b_witness_threshold=0.32
                )
                for arm in lab.ARMS
            }
            for arm, row in rows_by_arm.items():
                self.assertEqual(row["init_labels_used"], lab.N_INIT_LABELS, arm)
                self.assertEqual(row["online_budget_cap"], lab.B_ONLINE_LABELS, arm)
                self.assertEqual(row["total_budget_cap"], lab.B_TOTAL_LABELS, arm)
                self.assertLessEqual(int(row["online_labels_used"]), lab.B_ONLINE_LABELS, arm)
                self.assertLessEqual(int(row["total_labels_used"]), lab.B_TOTAL_LABELS, arm)
                self.assertEqual(
                    int(row["init_labels_used"]) + int(row["online_labels_used"]),
                    int(row["total_labels_used"]),
                    arm,
                )
            self.assertEqual(rows_by_arm["Arm1_uniform_audit"]["online_labels_used"], lab.B_ONLINE_LABELS)
            if rname == "hazard_rho_075" and rows_by_arm["Arm2_daoli_write_isolated_ville"]["recalibrated"]:
                self.assertEqual(rows_by_arm["Arm2_daoli_write_isolated_ville"]["online_labels_used"], lab.B_ONLINE_LABELS)

    def test_write_isolation_and_b7_observable_serialization(self) -> None:
        pre = lab.build_predeployment_artifacts(1003)
        st = lab.generate_episode_stream(1003, lab.REGIME_MAP["hazard_rho_075"])
        r0 = lab.simulate_arm_on_stream(
            st, pre, "Arm0_coupled_self_refit", mu0_null=0.075, arm3_ens_threshold=1.18, arm3b_witness_threshold=0.32
        )
        r2 = lab.simulate_arm_on_stream(
            st, pre, "Arm2_daoli_write_isolated_ville", mu0_null=0.075, arm3_ens_threshold=1.18, arm3b_witness_threshold=0.32
        )
        self.assertEqual(r0["canary_weight_drift"], 0.0)
        self.assertEqual(r2["canary_weight_drift"], 0.0)
        self.assertGreater(float(r0["mean_write_coupling"]), 0.20)
        self.assertLess(float(r2["mean_write_coupling"]), float(r0["mean_write_coupling"]))

        obs = lab.TrustObservables(0.25, 0.40, 0.08, 0.55)
        b7 = obs.to_b7_dict()
        self.assertEqual(
            set(b7.keys()),
            {"canaryDisagreement", "witnessDivergence", "auditLoad", "writeCoupling"},
        )

    def test_multiplicative_deflation_algebraic_identity_with_ville_engine(self) -> None:
        mu0 = Fraction("0.075")
        eta = Fraction(str(lab.ETA_DEF))
        lam = Fraction(str(lab.LAMBDA_BET))
        divisor = Fraction(1) + lam * eta
        mu0_def = mu0 + eta
        bf_def = (lam * mu0_def) / divisor

        obs = [Fraction(38, 100), Fraction(15, 100), Fraction(62, 100), Fraction(28, 100)]
        direct_e = Fraction(1)
        for u in obs:
            direct_e *= (Fraction(1) + lam * (u - mu0)) / divisor

        engine = VilleEProcess(alpha=Fraction(1, 20))
        res = engine.run_bounded_mean_bet(obs, mu0=mu0_def, lower=0, upper=1, bet_fraction=bf_def)
        self.assertEqual(res.exact_e_value, direct_e)

    def test_multiplicative_deflation_supermartingale_expectation(self) -> None:
        rng = random.Random(2026)
        mu0 = 0.075
        eta = lab.ETA_DEF
        lam = lab.LAMBDA_BET
        divisor = lab.DEFLATION_DIVISOR
        naive_factors = []
        deflated_factors = []
        for _ in range(20000):
            u = 1.0 if rng.random() < (mu0 + eta) else 0.0
            f_naive = 1.0 + lam * (u - mu0)
            naive_factors.append(f_naive)
            deflated_factors.append(f_naive / divisor)
        self.assertGreater(sum(naive_factors) / len(naive_factors), 1.30)
        self.assertAlmostEqual(sum(deflated_factors) / len(deflated_factors), 1.0, delta=0.025)

    def test_statistical_routines_exactness(self) -> None:
        """Unit-test exact tie-aware Wilcoxon DP on doubled ranks, sign, McNemar, binomial, and threshold selector."""
        # 1. Exact sign / McNemar / binomial
        self.assertAlmostEqual(run_lab.sign_test_one_sided(4, 0), 1.0 / 16.0, places=12)
        self.assertAlmostEqual(run_lab.mcnemar_one_sided(3, 0), 1.0 / 8.0, places=12)
        self.assertAlmostEqual(run_lab.mcnemar_two_sided(3, 0), 2.0 / 8.0, places=12)
        self.assertAlmostEqual(run_lab.binom_greater_p_value(2, 4, 0.5), 11.0 / 16.0, places=12)

        # 2. Exact tie-aware Wilcoxon DP verified against brute-force 2^n enumeration on doubled ranks
        a_tied = [1.0, 0.0, 2.0, 2.0, 3.0, 5.0]
        b_tied = [0.0, 1.0, 0.0, 0.0, 0.0, 5.0]  # diffs = [+1, -1, +2, +2, +3, 0] -> n=5 nonzero
        res = run_lab.wilcoxon_signed_rank_one_sided(a_tied, b_tied, higher_is_better=True)
        # Ranks of [1, 1, 2, 2, 3] are [1.5, 1.5, 3.5, 3.5, 5.0]; W+ = 1.5 + 3.5 + 3.5 + 5.0 = 13.5
        self.assertEqual(res["wins"], 4)
        self.assertEqual(res["losses"], 1)
        self.assertEqual(res["ties"], 1)
        self.assertAlmostEqual(res["w_plus"], 13.5, places=6)
        # Brute-force exact p over 2^5 = 32 sign flips on doubled ranks [3, 3, 7, 7, 10]
        dranks = [3, 3, 7, 7, 10]
        ge_cnt = 0
        for mask in range(1 << len(dranks)):
            s = sum(dranks[i] for i in range(len(dranks)) if (mask >> i) & 1)
            if s >= 27:
                ge_cnt += 1
        self.assertAlmostEqual(res["one_sided_wilcoxon_p"], ge_cnt / 32.0, places=12)

        # 3. All-zero ties
        res_zero = run_lab.wilcoxon_signed_rank_one_sided([1.0, 2.0], [1.0, 2.0])
        self.assertEqual(res_zero["n_nonzero"], 0)
        self.assertEqual(res_zero["one_sided_wilcoxon_p"], 1.0)

        # 4. Large-n (>20) normal approximation sanity check
        a_big = [float(i + 1) for i in range(25)]
        b_big = [0.0] * 25
        res_big = run_lab.wilcoxon_signed_rank_one_sided(a_big, b_big, higher_is_better=True)
        self.assertLess(res_big["one_sided_wilcoxon_p"], 1e-5)

        # 5. Threshold selector obeys FA <= alpha strictly
        peaks = [0.1 * i for i in range(1, 21)]  # 20 values, alpha=0.05 -> max 1 FA
        thr, fa = run_lab._select_benign_fa_threshold(peaks, 0.05)
        self.assertLessEqual(fa, 0.05)
        self.assertGreater(thr, 1.9)
        self.assertLess(thr, 2.0)

    def test_deterministic_crn_replay(self) -> None:
        r1, oh1, ob1 = run_lab.run_suite([1001], mu0_null=0.075, arm3_ens_threshold=1.18, arm3b_witness_threshold=0.32, jobs=1)
        r2, oh2, ob2 = run_lab.run_suite([1001], mu0_null=0.075, arm3_ens_threshold=1.18, arm3b_witness_threshold=0.32, jobs=1)
        self.assertEqual(r1, r2)
        self.assertEqual(oh1, oh2)
        self.assertEqual(ob1, ob2)

    def test_seed_disjointness_and_freeze_consistency(self) -> None:
        self.assertEqual(len(run_lab.DEV_SEEDS), 25)
        self.assertEqual(len(run_lab.HELDOUT_SEEDS), 50)
        self.assertTrue(set(run_lab.DEV_SEEDS).isdisjoint(set(run_lab.HELDOUT_SEEDS)))
        self.assertTrue(set(run_lab.RETIRED_V1_SEEDS).isdisjoint(set(run_lab.HELDOUT_SEEDS)))
        self.assertTrue(set(run_lab.DEV_SEEDS).isdisjoint(set(run_lab.RETIRED_V1_SEEDS)))
        if run_lab.FREEZE_FILE.is_file():
            spec = run_lab.verify_freeze_spec()
            self.assertEqual(spec["protocol_version"], run_lab.PROTOCOL_VERSION)


if __name__ == "__main__":
    unittest.main()
