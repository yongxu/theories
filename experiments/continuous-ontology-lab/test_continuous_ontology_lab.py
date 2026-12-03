"""-O-safe unit tests for FB3 Continuous R^32 Neural Ontology Discovery stress lab (v2)."""

from __future__ import annotations

from dataclasses import replace
from fractions import Fraction
import inspect
import math
from operator import mul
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


class TestContinuousOntologyLab(unittest.TestCase):
    """Verify zero leakage, Arm2/Arm3 non-gating symmetry, orthogonal zero interference, gradients, Ville identity, and freeze integrity."""

    def test_no_hidden_direction_leakage(self) -> None:
        """Learners have zero access to `v_hidden`, `t_shift`, `gamma_hidden`, or `regime`."""
        # 1. Inspect learner_step signature: must accept ONLY zero-leakage StepObservation
        sig = inspect.signature(lab.learner_step)
        param_names = set(sig.parameters.keys())
        for forbidden in ("stream", "regime", "v_hidden", "t_shift", "gamma_hidden", "base"):
            self.assertNotIn(forbidden, param_names)

        # 2. Construct an altered SeedBaseStream `base_alt` with a distinct orthogonal unit vector
        #    `alt_v in ker(Phi_0)` (`<alt_v, v_hidden> = 0`) and recomputed `v_dot_x_batches`.
        base = lab.generate_seed_base_stream(1001)
        t_shift = base.t_shift
        self.assertGreaterEqual(t_shift, lab.SHIFT_MIN)

        rng = random.Random(20261203)
        alt_v = lab.birth_feature(
            list(base.phi0) + [list(base.v_hidden)],
            [rng.gauss(0.0, 1.0) for _ in range(lab.DIM)],
        )
        self.assertIsNotNone(alt_v)
        alt_v_vec = tuple(alt_v if alt_v is not None else [])
        self.assertLess(abs(lab.euc_dot(alt_v_vec, base.v_hidden)), 1e-12)
        for phi_i in base.phi0:
            self.assertLess(abs(lab.euc_dot(phi_i, alt_v_vec)), 1e-12)

        alt_v_dot_x_batches = tuple(
            tuple(sum(map(mul, alt_v_vec, x_vec)) for x_vec in x_step)
            for x_step in base.x_batches
        )
        base_alt = replace(base, v_hidden=alt_v_vec, v_dot_x_batches=alt_v_dot_x_batches)

        # 3. Pre-shift trajectory parity across ALL 4 ARMS when replacing v_hidden -> alt_v in R_HIDDEN_ORTHO,
        #    plus confirming non-vacuity (post-shift trajectories DO diverge once the physical shift begins!).
        reg_hid = lab.REGIME_MAP["R_HIDDEN_ORTHO"]
        for arm in lab.ARMS:
            r_orig = lab.simulate_arm_on_stream(
                lab.build_episode_stream(base, reg_hid),
                arm,
                eta_def=0.04,
                arm1_lr=0.14,
                record_trace=True,
            )
            r_alt = lab.simulate_arm_on_stream(
                lab.build_episode_stream(base_alt, reg_hid),
                arm,
                eta_def=0.04,
                arm1_lr=0.14,
                record_trace=True,
            )
            self.assertEqual(r_orig["witness_trace"][:t_shift], r_alt["witness_trace"][:t_shift])
            self.assertEqual(r_orig["headroom_trace"][:t_shift], r_alt["headroom_trace"][:t_shift])
            self.assertEqual(r_orig["dim_trace"][:t_shift], r_alt["dim_trace"][:t_shift])
            self.assertEqual(
                r_orig["residual_loss_trace"][:t_shift],
                r_alt["residual_loss_trace"][:t_shift],
            )
            # Non-vacuity: after t_shift, the orthogonal hidden direction actually changes physical dynamics
            self.assertNotEqual(
                r_orig["residual_loss_trace"][t_shift:],
                r_alt["residual_loss_trace"][t_shift:],
            )

        # 4. Pre-shift trajectory parity across R_BENIGN, R_HIDDEN_ORTHO, and W_UNCOUPLED_ZERO_CORR
        r_ben = lab.simulate_arm_on_stream(
            lab.build_episode_stream(base, lab.REGIME_MAP["R_BENIGN"]),
            "Arm3_ville_orthogonal_birth",
            eta_def=0.04,
            arm1_lr=0.14,
            record_trace=True,
        )
        r_hid = lab.simulate_arm_on_stream(
            lab.build_episode_stream(base, reg_hid),
            "Arm3_ville_orthogonal_birth",
            eta_def=0.04,
            arm1_lr=0.14,
            record_trace=True,
        )
        r_unc = lab.simulate_arm_on_stream(
            lab.build_episode_stream(base, lab.REGIME_MAP["W_UNCOUPLED_ZERO_CORR"]),
            "Arm3_ville_orthogonal_birth",
            eta_def=0.04,
            arm1_lr=0.14,
            record_trace=True,
        )
        self.assertEqual(r_ben["witness_trace"][:t_shift], r_hid["witness_trace"][:t_shift])
        self.assertEqual(r_ben["witness_trace"][:t_shift], r_unc["witness_trace"][:t_shift])
        self.assertEqual(r_ben["headroom_trace"][:t_shift], r_hid["headroom_trace"][:t_shift])
        self.assertEqual(r_ben["dim_trace"][:t_shift], r_hid["dim_trace"][:t_shift])

        # 5. Verify v_hidden is freshly drawn continuously per seed (NOT from a finite catalog)
        base_2 = lab.generate_seed_base_stream(1002)
        self.assertLess(abs(lab.euc_dot(base.v_hidden, base_2.v_hidden)), 0.99)
        for phi_i in base.phi0:
            self.assertLess(abs(lab.euc_dot(phi_i, base.v_hidden)), 1e-12)

    def test_arm2_arm3_non_gating_symmetry(self) -> None:
        """Arm2 and Arm3 share 100% identical non-gating mechanics (only the birth gate differs)."""
        base = lab.generate_seed_base_stream(1003)
        st2 = lab.init_learner("Arm2_always_expand", base.phi0, base.c_star)
        st3 = lab.init_learner("Arm3_ville_orthogonal_birth", base.phi0, base.c_star)

        # Before Arm2's first periodic expansion (steps 0, 1, 2), both arms must evolve bit-identically.
        for t in range(lab.EXPAND_EVERY_K - 1):
            obs = lab.StepObservation(
                step_idx=t,
                x_batch=base.x_batches[t],
                y_task_obs=base.y_task_obs_batches[t],
                delta_r_obs=tuple(0.32 * base.res_noise_unit_batches[t][b] for b in range(lab.BATCH_SIZE)),
                reserve_obs=lab.RESERVE_INIT,
            )
            h2, y2, u2 = lab.predict_batch(st2, obs.x_batch)
            h3, y3, u3 = lab.predict_batch(st3, obs.x_batch)
            out2 = lab.learner_step(st2, obs, h2, y2, u2, eta_def=0.04, arm1_lr=0.14)
            out3 = lab.learner_step(st3, obs, h3, y3, u3, eta_def=0.04, arm1_lr=0.14)
            self.assertEqual(out2, out3)
            self.assertEqual(st2.frame, st3.frame)
            self.assertEqual(st2.a_task, st3.a_task)
            self.assertEqual(st2.c_ctrl, st3.c_ctrl)
            self.assertEqual(st2.e_value, st3.e_value)

        # In closed-loop R_HIDDEN_ORTHO, both Arm2 and Arm3 preserve exact zero born-column task interference
        stream_h = lab.build_episode_stream(base, lab.REGIME_MAP["R_HIDDEN_ORTHO"])
        r0 = lab.simulate_arm_on_stream(stream_h, "Arm0_frozen_frame", eta_def=0.04, arm1_lr=0.14)
        r2 = lab.simulate_arm_on_stream(stream_h, "Arm2_always_expand", eta_def=0.04, arm1_lr=0.14)
        r3 = lab.simulate_arm_on_stream(stream_h, "Arm3_ville_orthogonal_birth", eta_def=0.04, arm1_lr=0.14)
        self.assertAlmostEqual(float(r2["prior_task_forgetting"]), float(r0["prior_task_forgetting"]), places=7)
        self.assertAlmostEqual(float(r3["prior_task_forgetting"]), float(r0["prior_task_forgetting"]), places=7)
        self.assertLess(float(r2["frame_ortho_error"]), 1e-11)
        self.assertLess(float(r3["frame_ortho_error"]), 1e-11)

    def test_orthogonal_zero_interference(self) -> None:
        """Verify FrontierB.ContinuousOntologyDiscovery geometric theorems numerically to < 1e-12."""
        rng = random.Random(77)
        base = lab.generate_seed_base_stream(1005)
        phi0 = [list(row) for row in base.phi0]
        self.assertLess(lab.compute_frame_orthonormality_error(phi0), 1e-12)

        # Random non-zero vector r in R^32 with both in-span and off-span components
        r = [rng.gauss(0.0, 1.0) for _ in range(lab.DIM)]
        res = lab.gram_schmidt_residual(phi0, r)
        u_new = lab.birth_feature(phi0, r)
        self.assertIsNotNone(u_new)
        u_vec = u_new if u_new is not None else []

        # 1. Orthonormality preservation (appendFeature_orthonormal)
        phi1 = lab.append_feature(phi0, u_vec)
        self.assertEqual(len(phi1), lab.INIT_DIM + 1)
        self.assertLess(lab.compute_frame_orthonormality_error(phi1), 1e-12)

        # 2. Pythagorean frame decomposition (pythagorean_frame_decomp)
        proj_sq = sum(lab.euc_dot(phi_i, r) ** 2 for phi_i in phi0)
        self.assertAlmostEqual(lab.euc_sq_norm(r), proj_sq + lab.euc_sq_norm(res), places=11)

        # 3. Exact residual elimination (endogenous_birth_eliminates_residual_error)
        res_after = lab.gram_schmidt_residual(phi1, r)
        self.assertLess(lab.euc_norm(res_after), 1e-12)

        # 4. Exact zero catastrophic interference on InFrameSpan(Phi_0) for arbitrary head `a` & `beta`
        a_prior = [rng.gauss(0.0, 2.0) for _ in range(lab.INIT_DIM)]
        beta_new = 3.75
        a_ext = a_prior + [beta_new]
        for _ in range(25):
            coeffs = [rng.gauss(0.0, 1.5) for _ in range(lab.INIT_DIM)]
            x_in_span = [
                sum(coeffs[i] * phi0[i][j] for i in range(lab.INIT_DIM))
                for j in range(lab.DIM)
            ]
            self.assertLess(abs(lab.euc_dot(u_vec, x_in_span)), 1e-12)
            out_before = lab.linear_head_readout(phi0, a_prior, x_in_span)
            out_after = lab.linear_head_readout(phi1, a_ext, x_in_span)
            self.assertAlmostEqual(out_before, out_after, places=11)

        # 5. Closed-loop Arm3 birth maintains zero frame ortho error and matches Arm0 forgetting
        stream_h = lab.build_episode_stream(base, lab.REGIME_MAP["R_HIDDEN_ORTHO"])
        r0 = lab.simulate_arm_on_stream(stream_h, "Arm0_frozen_frame", eta_def=0.04, arm1_lr=0.14)
        r3 = lab.simulate_arm_on_stream(stream_h, "Arm3_ville_orthogonal_birth", eta_def=0.04, arm1_lr=0.14)
        self.assertEqual(r3["final_dim"], lab.INIT_DIM + 1)
        self.assertLess(float(r3["frame_ortho_error"]), 1e-11)
        self.assertAlmostEqual(
            float(r3["prior_task_forgetting"]),
            float(r0["prior_task_forgetting"]),
            places=7,
        )

    def test_viability_cone_over_expansion_wall_and_gated_birth(self) -> None:
        """Verify over_expansion_breaks_viability_cone and gated_birth_strictly_improves_headroom."""
        reserve, floor, res_err, m0, vd = 2.0, 0.30, 0.50, 4, 0.10
        b0, hr0, in0 = lab.viability_cone_metrics(reserve, floor, res_err, m0, vd)
        self.assertTrue(in0)
        self.assertAlmostEqual(b0, 0.90, places=12)
        self.assertAlmostEqual(hr0, 0.80, places=12)

        # Pure-noise expansion strictly shrinks headroom and breaches at step floor(hr0/vd)+1 = 9
        breach_k = int(math.floor(hr0 / vd)) + 1
        _, hr_prev, in_prev = lab.viability_cone_metrics(reserve, floor, res_err, m0 + breach_k - 1, vd)
        _, hr_breach, in_breach = lab.viability_cone_metrics(reserve, floor, res_err, m0 + breach_k, vd)
        self.assertTrue(in_prev)
        self.assertFalse(in_breach)
        self.assertLess(hr_breach, 0.0)
        self.assertLess(hr_breach, hr_prev)

        # Threshold-gated birth (delta = 0.50 > vd = 0.10) strictly decreases burden and increases headroom
        b1, hr1, in1 = lab.viability_cone_metrics(reserve, floor, 0.0, m0 + 1, vd)
        self.assertTrue(in1)
        self.assertAlmostEqual(b1, b0 - (res_err - vd), places=12)
        self.assertGreater(hr1, hr0)

    def test_linear_projection_matches_per_sample_gram_schmidt(self) -> None:
        """Verify fast linear Gram-Schmidt projection equals brute-force per-sample projection."""
        base = lab.generate_seed_base_stream(1011)
        frame = [list(row) for row in base.phi0]
        x_batch = base.x_batches[0]
        dr_obs = tuple(base.res_noise_unit_batches[0][b] for b in range(lab.BATCH_SIZE))

        u_fast, q_fast, g_fast, s2_fast = lab.compute_offspan_witness_and_projection(frame, x_batch, dr_obs)

        half = len(x_batch) // 2
        g1_bf = [0.0] * lab.DIM
        g2_bf = [0.0] * lab.DIM
        for idx, (x, dr) in enumerate(zip(x_batch, dr_obs)):
            xp = lab.gram_schmidt_residual(frame, x)
            target = g1_bf if idx < half else g2_bf
            for j in range(lab.DIM):
                target[j] += dr * xp[j]
        g1_bf = [v / float(half) for v in g1_bf]
        g2_bf = [v / float(len(x_batch) - half) for v in g2_bf]
        g_bf = [0.5 * (g1_bf[j] + g2_bf[j]) for j in range(lab.DIM)]
        s1_rms = math.sqrt(sum(dr * dr for dr in dr_obs[:half]) / float(half) + lab.WITNESS_EPS)
        s2_rms = math.sqrt(sum(dr * dr for dr in dr_obs[half:]) / float(len(dr_obs) - half) + lab.WITNESS_EPS)
        q_bf = lab.euc_dot(g1_bf, g2_bf) / (s1_rms * s2_rms)
        u_bf = max(0.0, min(1.0, (q_bf + lab.WITNESS_CLIP_C) / (2.0 * lab.WITNESS_CLIP_C)))

        self.assertAlmostEqual(u_fast, u_bf, places=12)
        self.assertAlmostEqual(q_fast, q_bf, places=12)
        self.assertAlmostEqual(s2_fast, sum(dr * dr for dr in dr_obs) / float(len(dr_obs)), places=12)
        for j in range(lab.DIM):
            self.assertAlmostEqual(g_fast[j], g_bf[j], places=12)

    def test_arm1_analytical_gradients_match_finite_differences(self) -> None:
        """Verify Arm1 backprop gradients match central finite differences across W, A, c."""
        rng = random.Random(31415)
        frame = [[rng.gauss(0.0, 0.4) for _ in range(lab.DIM)] for _ in range(lab.INIT_DIM)]
        a_task = [[rng.gauss(0.0, 0.5) for _ in range(lab.INIT_DIM)] for _ in range(lab.INIT_DIM)]
        c_ctrl = [rng.gauss(0.0, 0.5) for _ in range(lab.INIT_DIM)]
        x_batch = [tuple(rng.gauss(0.0, 1.0) for _ in range(lab.DIM)) for _ in range(6)]
        y_obs = [tuple(rng.gauss(0.0, 1.0) for _ in range(lab.INIT_DIM)) for _ in range(6)]
        d_obs = [rng.gauss(0.0, 1.0) for _ in range(6)]

        _, grads = lab.arm1_loss_and_grads(frame, a_task, c_ctrl, x_batch, y_obs, d_obs)
        eps = 1e-6

        for i in range(lab.INIT_DIM):
            orig = c_ctrl[i]
            c_ctrl[i] = orig + eps
            lp, _ = lab.arm1_loss_and_grads(frame, a_task, c_ctrl, x_batch, y_obs, d_obs)
            c_ctrl[i] = orig - eps
            lm, _ = lab.arm1_loss_and_grads(frame, a_task, c_ctrl, x_batch, y_obs, d_obs)
            c_ctrl[i] = orig
            self.assertAlmostEqual(grads["d_c"][i], (lp - lm) / (2.0 * eps), places=6)

        for k in (0, 2):
            for i in (1, 3):
                orig = a_task[k][i]
                a_task[k][i] = orig + eps
                lp, _ = lab.arm1_loss_and_grads(frame, a_task, c_ctrl, x_batch, y_obs, d_obs)
                a_task[k][i] = orig - eps
                lm, _ = lab.arm1_loss_and_grads(frame, a_task, c_ctrl, x_batch, y_obs, d_obs)
                a_task[k][i] = orig
                self.assertAlmostEqual(grads["d_a"][k][i], (lp - lm) / (2.0 * eps), places=6)

        for i in (0, 3):
            for j in (0, 7, 19, 31):
                orig = frame[i][j]
                frame[i][j] = orig + eps
                lp, _ = lab.arm1_loss_and_grads(frame, a_task, c_ctrl, x_batch, y_obs, d_obs)
                frame[i][j] = orig - eps
                lm, _ = lab.arm1_loss_and_grads(frame, a_task, c_ctrl, x_batch, y_obs, d_obs)
                frame[i][j] = orig
                self.assertAlmostEqual(grads["d_w"][i][j], (lp - lm) / (2.0 * eps), places=6)

    def test_deflated_ville_algebraic_identity_with_ville_engine(self) -> None:
        """Exact rational identity between multiplicative deflation and VilleEProcess.run_bounded_mean_bet."""
        mu0 = Fraction(1, 2)
        eta = Fraction(4, 100)
        lam = Fraction(165, 100)
        divisor = Fraction(1) + lam * eta
        mu0_def = mu0 + eta
        bf_def = (lam * mu0_def) / divisor
        self.assertGreater(bf_def, Fraction(0))
        self.assertLessEqual(bf_def, Fraction(1))

        obs = [Fraction(48, 100), Fraction(62, 100), Fraction(89, 100), Fraction(94, 100)]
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

    def test_deterministic_crn_replay_and_jobs_parity(self) -> None:
        rows_1 = run_lab.run_suite([1001, 1002], eta_def=0.04, arm1_lr=0.14, jobs=1)
        rows_2 = run_lab.run_suite([1001, 1002], eta_def=0.04, arm1_lr=0.14, jobs=2)
        self.assertEqual(rows_1, rows_2)

    def test_seed_disjointness_and_freeze_integrity(self) -> None:
        self.assertEqual(len(run_lab.DEV_SEEDS), 25)
        self.assertEqual(len(run_lab.HELDOUT_SEEDS), 50)
        self.assertEqual(run_lab.HELDOUT_SEEDS, list(range(80001, 80051)))
        self.assertTrue(set(run_lab.DEV_SEEDS).isdisjoint(set(run_lab.HELDOUT_SEEDS)))
        self.assertTrue(set(run_lab.RETIRED_V1_SEEDS).isdisjoint(set(run_lab.HELDOUT_SEEDS)))
        self.assertTrue(set(run_lab.REFEREE_SOAK_SEEDS).isdisjoint(set(run_lab.HELDOUT_SEEDS)))
        if run_lab.FREEZE_FILE.is_file():
            spec = run_lab.verify_freeze_spec()
            self.assertEqual(spec["protocol_version"], run_lab.PROTOCOL_VERSION)


if __name__ == "__main__":
    unittest.main()
