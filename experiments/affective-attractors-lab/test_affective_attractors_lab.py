#!/usr/bin/env python3
"""Unit tests for `affective-attractors-lab` (`-O`-safe, zero bare `assert`, disjoint dev seeds)."""
from __future__ import annotations

from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import sim_engine as eng  # noqa: E402


class TestAffectiveAttractorsLab(unittest.TestCase):
    def test_1_a1_crn_determinism_and_causal_lag_flip(self) -> None:
        t1 = eng.sample_a1_tape(99001, 60)
        t2 = eng.sample_a1_tape(99001, 60)
        self.assertEqual(t1, t2)
        self.assertEqual(len(t1), 60)
        fast = eng.run_a1_episode(eng.A1Config(arm="fast", switch_lag=1), 99001)
        slow = eng.run_a1_episode(eng.A1Config(arm="slow", switch_lag=6), 99001)
        self.assertGreater(fast["match_rate"], slow["match_rate"])

    def test_2_a2_single_flag_guilt_vs_shame_and_proxy_divergence(self) -> None:
        guilt = eng.run_a2_episode(eng.A2Config(arm="g", mode="live_guilt"), 99002)
        shame = eng.run_a2_episode(eng.A2Config(arm="s", mode="toxic_shame"), 99002)
        addict = eng.run_a2_episode(eng.A2Config(arm="a", mode="proxy_addiction"), 99002)
        self.assertTrue(guilt["survived"])
        self.assertGreater(guilt["repairs_done"], 0)
        self.assertTrue(shame["collapsed"])
        self.assertEqual(shame["repairs_done"], 0)
        self.assertAlmostEqual(shame["rejection_rate"], 1.0)
        self.assertTrue(addict["collapsed"])
        self.assertGreater(addict["final_proxy_score"], 15.0)

    def test_3_a3_hysteresis_and_damping_causal_ablation(self) -> None:
        ctrl = eng.run_a3_hysteresis_episode(eng.A3HysteresisConfig(arm="c", apply_shock=False), 99003)
        shock = eng.run_a3_hysteresis_episode(eng.A3HysteresisConfig(arm="s", apply_shock=True), 99003)
        rep = eng.run_a3_hysteresis_episode(
            eng.A3HysteresisConfig(arm="r", apply_shock=True, apply_repair=True), 99003
        )
        self.assertGreater(ctrl["x_end"], 0.80)
        self.assertLess(shock["x_end"], 0.20)
        self.assertGreater(rep["x_end"], 0.80)

        spiral = eng.run_a3_conflict_episode(eng.A3ConflictConfig(arm="sp", damping_mu=0.0), 99004)
        zhige = eng.run_a3_conflict_episode(
            eng.A3ConflictConfig(arm="zh", damping_mu=0.45, deadband_tau=0.20, cap=2.0), 99004
        )
        self.assertTrue(spiral["collapsed"])
        self.assertTrue(zhige["survived"])

    def test_4_a4_probing_eprocess_and_mcnemar_exactness(self) -> None:
        h1_seed = 99005  # odd => has_shift = True
        passive = eng.run_a4_episode(eng.A4Config(arm="p", enable_probing=False), h1_seed)
        play = eng.run_a4_episode(eng.A4Config(arm="pl", enable_probing=True), h1_seed)
        self.assertEqual(passive["n_probes"], 0)
        self.assertFalse(passive["switched"])
        self.assertGreater(play["n_probes"], 0)
        self.assertGreaterEqual(play["max_e"], 1.0)
        self.assertAlmostEqual(eng.mcnemar_exact_two_sided(0, 0), 1.0)
        self.assertAlmostEqual(eng.mcnemar_exact_two_sided(10, 0), 2.0 * (0.5 ** 10))

    def test_5_daoli_audit_adapter_lock_on_dev_stream(self) -> None:
        import json
        import subprocess
        import tempfile
        repo_root = HERE.parents[1]
        spec = {
            "dataset": "ea1_dev_unit_test",
            "alpha": "1/20",
            "streams": [
                {
                    "premise_id": "dev_stream",
                    "statement": "dev collapse rate <= 5%",
                    "method": "betting_kt",
                    "p0": "1/20",
                    "alpha": "1/20",
                    "observations": [0, 0, 0, 0, 0],
                }
            ],
            "blind_spot_premises": [
                {
                    "premise_id": "dev_tv0",
                    "statement": "TV=0 blind spot",
                    "evidence_basis": "dev test",
                    "lean_ref": "AffectiveAttractorsDynamics.play_curiosity_probing_vs_passive_blindness",
                    "blind_channel": "passive_obs_channel",
                    "hidden_state_or_witness": "H1_vs_H0",
                    "indistinguishable_tv": "0",
                    "required_external_probe": "active_probe",
                    "falsification_condition": "none",
                }
            ],
        }
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "dev_audit.json"
            p.write_text(json.dumps(spec), encoding="utf-8")
            proc = subprocess.run(
                [sys.executable, "-B", "-O", str(repo_root / "tools/daoli.py"), "audit-trajectory", str(p), "--json"],
                cwd=str(repo_root),
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            out = json.loads(proc.stdout)
            self.assertEqual(out.get("overall_certification"), "NEVER_CERTIFIED_BY_FINITE_LOGS")

    def test_6_changepoint_ville_supermartingale_validity(self) -> None:
        # Verify telescoping prior sum <= 1 and exact single-step supermartingale expectation <= 1 at p <= p0
        p0 = 0.15
        w_sum = sum(eng.changepoint_ville_weight(s) for s in range(100))
        self.assertLess(w_sum, 1.0)
        self.assertAlmostEqual(w_sum, 100.0 / 101.0, places=9)
        for p_true in (0.05, 0.12, 0.15):
            for nb, kb in ((0, 0), (3, 0), (5, 2), (10, 6)):
                q_hat = max(p0, min(1.0 - 1e-6, (kb + 0.5) / (nb + 1.0)))
                e_factor = p_true * (q_hat / p0) + (1.0 - p_true) * ((1.0 - q_hat) / (1.0 - p0))
                self.assertLessEqual(e_factor, 1.0 + 1e-12)


if __name__ == "__main__":
    unittest.main()
