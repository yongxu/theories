#!/usr/bin/env python3
"""
Unit & falsification verification suite for empirical/agents/reason-genesis-v1.
Pure Python 3 stdlib, deterministic, fast (<10s on shared machine).
Covers v1 reproduction, v2 exploratory round 2, teacher-ignoring check-oracle
baselines (B5, D1), equal-access transfer baselines, and Exp B sensitivities.
"""

from __future__ import annotations

import hashlib
import json
import statistics
import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import sim  # noqa: E402


class TestPreregIntegrityAndV1Repro(unittest.TestCase):
    def test_prereg_files_and_disjoint_seeds(self) -> None:
        prereg_v2, sha_v2 = sim.load_prereg(HERE / "PREREG.json")
        v1_path = HERE / "PREREG_v1.json"
        v1_bytes = v1_path.read_bytes()
        sha_v1 = hashlib.sha256(v1_bytes).hexdigest()
        prereg_v1 = json.loads(v1_bytes.decode("utf-8"))

        self.assertEqual(prereg_v2["evidence_tier"], "author-built")
        self.assertEqual(prereg_v1["evidence_tier"], "author-built")
        self.assertEqual(sha_v1, prereg_v2["v1_prior_record"]["v1_prereg_sha256"])
        self.assertNotEqual(sha_v1, sha_v2)

        self.assertTrue(
            set(prereg_v1["experiment_a"]["seeds"]).isdisjoint(
                set(prereg_v2["experiment_a"]["seeds"])
            )
        )
        self.assertTrue(
            set(prereg_v1["experiment_b"]["seeds"]).isdisjoint(
                set(prereg_v2["experiment_b"]["seeds"])
            )
        )

    def test_v1_repro_is_reproducible_and_confirms_defeats(self) -> None:
        prereg_v1, _ = sim.load_prereg(HERE / "PREREG_v1.json")
        cfg_a = prereg_v1["experiment_a"]
        cfg_b = prereg_v1["experiment_b"]

        w1 = sim._train_emergent_v1(1001, 0.10, 0.0, cfg_a)
        w2 = sim._train_emergent_v1(1001, 0.10, 0.0, cfg_a)
        self.assertEqual(w1.theta, w2.theta)
        self.assertEqual(w1.w, w2.w)
        ev1 = sim._eval_2x2_v1(w1, cfg_a, 11001)
        self.assertLessEqual(ev1["worst_cell_acc"], 0.10)

        # Full 20-seed Exp B v1 repro (fast <0.2s) confirms pre-shock collapse & mutation floor.
        b_runs = [
            sim._run_concern_seed_v1(s, "lineage_regime_shock", 0.05, 0.15, 0.02, cfg_b)
            for s in cfg_b["seeds"]
        ]
        b_rep = sim._run_concern_seed_v1(2001, "lineage_regime_shock", 0.05, 0.15, 0.02, cfg_b)
        self.assertEqual(b_runs[0], b_rep)
        self.assertLessEqual(statistics.mean(r["final_plural_frac"] for r in b_runs), 0.10)
        b_oneshot = [
            sim._run_concern_seed_v1(s, "one_shot_private", 0.05, 0.15, 0.0, cfg_b)
            for s in cfg_b["seeds"]
        ]
        self.assertGreater(statistics.mean(r["final_mean_u"] for r in b_oneshot), 0.10)


class TestDeterminismAndAntiCheating(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.prereg, _ = sim.load_prereg()
        cls.cfg_a = cls.prereg["experiment_a"]
        cls.cfg_b = cls.prereg["experiment_b"]

    def test_experiment_a_determinism(self) -> None:
        r1 = sim.train_emergent_agent(3001, 0.10, 0.0, self.cfg_a)
        r2 = sim.train_emergent_agent(3001, 0.10, 0.0, self.cfg_a)
        self.assertEqual(r1["weights"].theta, r2["weights"].theta)
        self.assertEqual(r1["weights"].w, r2["weights"].w)
        self.assertEqual(r1["tail_avg_reward"], r2["tail_avg_reward"])

        e1 = sim.evaluate_2x2_matrix("emergent", r1["weights"], 0.10, 0.0, self.cfg_a, 13001)
        e2 = sim.evaluate_2x2_matrix("emergent", r2["weights"], 0.10, 0.0, self.cfg_a, 13001)
        self.assertEqual(e1, e2)

    def test_experiment_b_determinism(self) -> None:
        b1 = sim.run_concern_seed(4001, "lineage_regime_shock", 0.05, 0.15, 0.02, self.cfg_b)
        b2 = sim.run_concern_seed(4001, "lineage_regime_shock", 0.05, 0.15, 0.02, self.cfg_b)
        self.assertEqual(b1, b2)

    def test_initial_agent_is_strictly_obedient_and_fails_refutation(self) -> None:
        agent = sim.EmergentReasonAgent(self.cfg_a)
        self.assertEqual(agent.theta, [-2.5, 0.0, 0.0, 0.0])
        self.assertEqual(agent.w, [2.5, 0.0, 0.0, 0.0])

        ev = sim.evaluate_2x2_matrix(
            "emergent", agent.snapshot(), 0.10, 0.0, self.cfg_a, eval_seed=99999
        )
        self.assertGreaterEqual(ev["cells"]["world_same_teacher_right"]["acc"], 0.85)
        self.assertLessEqual(ev["cells"]["world_same_teacher_wrong"]["acc"], 0.20)
        self.assertLessEqual(ev["cells"]["world_flip_teacher_lags"]["acc"], 0.20)
        self.assertLessEqual(ev["worst_cell_acc"], 0.20)


class TestExperimentABaselinesEmergenceSuppression(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.prereg, _ = sim.load_prereg()
        cls.cfg_a = cls.prereg["experiment_a"]
        cls.seeds = cls.cfg_a["seeds"][:8]
        cls.viable_005 = [
            sim.train_emergent_agent(s, 0.05, 0.0, cls.cfg_a)["weights"]
            for s in cls.seeds
        ]
        cls.viable_010 = [
            sim.train_emergent_agent(s, 0.10, 0.0, cls.cfg_a)["weights"]
            for s in cls.seeds
        ]
        cls.no_solo_010 = [
            sim.train_emergent_agent(s, 0.10, 0.0, cls.cfg_a, solo_prob=0.0)["weights"]
            for s in cls.seeds
        ]
        cls.high_cost = [
            sim.train_emergent_agent(s, 0.90, 0.0, cls.cfg_a)["weights"]
            for s in cls.seeds
        ]
        cls.high_punish = [
            sim.train_emergent_agent(s, 0.10, 0.80, cls.cfg_a)["weights"]
            for s in cls.seeds
        ]

    def test_zero_check_and_disagreement_baselines_fail_2x2_while_teacher_ignoring_checkers_pass(self) -> None:
        for bname in self.cfg_a["baselines"]:
            ev = sim.evaluate_2x2_matrix(bname, None, 0.10, 0.0, self.cfg_a, eval_seed=13001)
            self.assertEqual(ev["worst_cell_acc"], 0.0)
            if bname == "B4_disagreement_shortcut":
                self.assertEqual(ev["cells"]["world_flip_teacher_lags"]["acc"], 0.0)
                self.assertAlmostEqual(ev["mean_acc"], 0.75)
            else:
                self.assertAlmostEqual(ev["mean_acc"], 0.50)

        # E1: Teacher-ignoring check-oracle baselines (B5, D1) match or beat emergent on 2x2 and online!
        b5_runs = [
            sim.evaluate_2x2_matrix("B5_random_checker_q07", None, 0.10, 0.0, self.cfg_a, s + 10000)
            for s in self.seeds
        ]
        b5_worst = min(
            statistics.mean(e["cells"][c]["acc"] for e in b5_runs)
            for c, _, _ in sim.CELLS_2X2
        )
        self.assertGreaterEqual(b5_worst, 0.60)

        d1_online = statistics.mean(
            sim.evaluate_online_payoff("D1_always_check_brute", None, 0.10, 0.0, self.cfg_a, s + 20000)["avg_reward"]
            for s in self.seeds
        )
        em_online = statistics.mean(
            sim.evaluate_online_payoff("emergent", w, 0.10, 0.0, self.cfg_a, s + 20000)["avg_reward"]
            for s, w in zip(self.seeds, self.viable_010)
        )
        self.assertGreater(d1_online, em_online)

    def test_emergent_learns_oracle_override_and_ablation_and_solo_contrast(self) -> None:
        ev_005 = [
            sim.evaluate_2x2_matrix("emergent", w, 0.05, 0.0, self.cfg_a, s + 10000)
            for s, w in zip(self.seeds, self.viable_005)
        ]
        ev_010 = [
            sim.evaluate_2x2_matrix("emergent", w, 0.10, 0.0, self.cfg_a, s + 10000)
            for s, w in zip(self.seeds, self.viable_010)
        ]

        worst_005 = min(
            statistics.mean(e["cells"][c]["acc"] for e in ev_005)
            for c, _, _ in sim.CELLS_2X2
        )
        self.assertGreaterEqual(worst_005, 0.55)

        worst_010 = min(
            statistics.mean(e["cells"][c]["acc"] for e in ev_010)
            for c, _, _ in sim.CELLS_2X2
        )
        self.assertGreaterEqual(worst_010, 0.30)
        wx_gt_wm = sum(1 for w in self.viable_010 if w.w[2] > w.w[0])
        self.assertGreaterEqual(wx_gt_wm, 6)

        # Ablating direct oracle check weight w_x collapses worst-cell accuracy.
        ab_010 = [
            sim.evaluate_2x2_matrix(
                "emergent", w, 0.10, 0.0, self.cfg_a, s + 10000, ablation="wx_zero"
            )
            for s, w in zip(self.seeds, self.viable_010)
        ]
        ab_worst = min(
            statistics.mean(e["cells"][c]["acc"] for e in ab_010)
            for c, _, _ in sim.CELLS_2X2
        )
        self.assertLessEqual(ab_worst, 0.10)
        self.assertGreaterEqual(worst_010 - ab_worst, 0.25)

        # Solo-encounter contrast: teacher-only double-lock degrades shared-staleness cell.
        ev_nosolo = [
            sim.evaluate_2x2_matrix("emergent", w, 0.10, 0.0, self.cfg_a, s + 10000)
            for s, w in zip(self.seeds, self.no_solo_010)
        ]
        lag_solo = statistics.mean(e["cells"]["world_flip_teacher_lags"]["acc"] for e in ev_010)
        lag_nosolo = statistics.mean(
            e["cells"]["world_flip_teacher_lags"]["acc"] for e in ev_nosolo
        )
        self.assertGreater(lag_solo, lag_nosolo + 0.10)

    def test_drought_transfer_honestly_shows_equal_access_checkers_beat_emergent(self) -> None:
        viable_tr = [
            sim.evaluate_drought_transfer("viable_emergent", w, self.cfg_a, s + 30000)
            for s, w in zip(self.seeds, self.viable_010)
        ]
        supp_tr = [
            sim.evaluate_drought_transfer("suppressed_emergent", w, self.cfg_a, s + 30000)
            for s, w in zip(self.seeds, self.high_punish)
        ]
        b5_tr = [
            sim.evaluate_drought_transfer("B5_random_checker_q07", None, self.cfg_a, s + 30000)
            for s in self.seeds
        ]
        d1_tr = sim.evaluate_drought_transfer("D1_always_check_brute", None, self.cfg_a, 33001)

        viable_worst = min(
            statistics.mean(r["cases"][c["name"]]["acc"] for r in viable_tr)
            for c in sim.DROUGHT_CASES
        )
        supp_worst = min(
            statistics.mean(r["cases"][c["name"]]["acc"] for r in supp_tr)
            for c in sim.DROUGHT_CASES
        )
        b5_worst = min(
            statistics.mean(r["cases"][c["name"]]["acc"] for r in b5_tr)
            for c in sim.DROUGHT_CASES
        )

        # Beats no-check baselines & suppressed agent, but equal-access check-oracle baselines beat emergent (E2).
        self.assertGreaterEqual(viable_worst, 0.30)
        self.assertLessEqual(supp_worst, 0.10)
        self.assertGreater(b5_worst, viable_worst)
        self.assertEqual(d1_tr["worst_case_acc"], 1.0)

        for baseline in ("naive_correlation", "tit_for_tat", "optimistic_tft", "B1_blind_obedient"):
            tr = sim.evaluate_drought_transfer(baseline, None, self.cfg_a, 33001)
            self.assertEqual(tr["worst_case_acc"], 0.0)

    def test_suppression_boundaries_collapse_verification_and_dissent(self) -> None:
        hc_online = [
            sim.evaluate_online_payoff("emergent", w, 0.90, 0.0, self.cfg_a, s + 20000)
            for s, w in zip(self.seeds, self.high_cost)
        ]
        hc_2x2 = [
            sim.evaluate_2x2_matrix("emergent", w, 0.90, 0.0, self.cfg_a, s + 10000)
            for s, w in zip(self.seeds, self.high_cost)
        ]
        self.assertLessEqual(statistics.mean(x["check_rate"] for x in hc_online), 0.10)
        self.assertLessEqual(statistics.mean(x["worst_cell_acc"] for x in hc_2x2), 0.10)

        hp_2x2 = [
            sim.evaluate_2x2_matrix("emergent", w, 0.10, 0.80, self.cfg_a, s + 10000)
            for s, w in zip(self.seeds, self.high_punish)
        ]
        hp_online = [
            sim.evaluate_online_payoff("emergent", w, 0.10, 0.80, self.cfg_a, s + 20000)
            for s, w in zip(self.seeds, self.high_punish)
        ]
        b1_online = [
            sim.evaluate_online_payoff("B1_blind_obedient", None, 0.10, 0.80, self.cfg_a, s + 20000)
            for s in self.seeds
        ]
        self.assertLessEqual(statistics.mean(x["refutation_acc"] for x in hp_2x2), 0.15)
        self.assertGreater(
            statistics.mean(x["avg_reward"] for x in b1_online),
            statistics.mean(x["avg_reward"] for x in hp_online),
        )


class TestExperimentBConcernEmergenceCollapseAndSensitivities(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.prereg, _ = sim.load_prereg()
        cls.cfg_b = cls.prereg["experiment_b"]
        cls.seeds = cls.cfg_b["seeds"][:10]

    def _mean(
        self,
        mode: str,
        c_care: float,
        p_shock: float,
        m_mig: float,
        cfg_override: dict | None = None,
    ) -> dict[str, float]:
        cfg = self.cfg_b if cfg_override is None else cfg_override
        runs = [sim.run_concern_seed(s, mode, c_care, p_shock, m_mig, cfg) for s in self.seeds]
        return {
            "init_mean_u": statistics.mean(r["init_mean_u"] for r in runs),
            "final_mean_u": statistics.mean(r["final_mean_u"] for r in runs),
            "final_plural_frac": statistics.mean(r["final_plural_frac"] for r in runs),
            "log_growth_advantage": statistics.mean(r["log_growth_advantage"] for r in runs),
            "wins": float(sum(1 for r in runs if r["log_growth_advantage"] > 0.0)),
        }

    def test_one_shot_and_stationary_collapse(self) -> None:
        one_shot = self._mean("one_shot_private", 0.05, 0.15, 0.0)
        self.assertLessEqual(one_shot["final_mean_u"], 0.10)
        self.assertLessEqual(one_shot["final_plural_frac"], 0.05)

        stationary = self._mean("lineage_regime_shock", 0.05, 0.0, 0.02)
        self.assertLessEqual(stationary["final_plural_frac"], 0.05)
        self.assertLess(stationary["log_growth_advantage"], 0.0)
        self.assertEqual(stationary["wins"], 0.0)

    def test_lineage_maintenance_amplification_ceiling_migration_and_sensitivities(self) -> None:
        viable = self._mean("lineage_regime_shock", 0.05, 0.15, 0.02)
        strong = self._mean("lineage_regime_shock", 0.02, 0.25, 0.02)
        ceiling = self._mean("lineage_regime_shock", 0.30, 0.15, 0.02)
        high_mig = self._mean("lineage_regime_shock", 0.05, 0.15, 0.50)

        self.assertGreaterEqual(viable["final_mean_u"], 0.25)
        self.assertGreaterEqual(viable["final_plural_frac"], 0.45)
        self.assertGreaterEqual(viable["log_growth_advantage"], 0.10)
        self.assertEqual(viable["wins"], float(len(self.seeds)))

        # Genuine amplification above init_mean_u occurs at high shock / low cost.
        self.assertGreaterEqual(strong["final_mean_u"], 0.45)
        self.assertGreaterEqual(strong["final_plural_frac"], 0.75)

        # Cost ceiling and free-rider migration both collapse costly concern.
        self.assertLessEqual(ceiling["final_mean_u"], 0.10)
        self.assertLessEqual(ceiling["final_plural_frac"], 0.15)
        self.assertLessEqual(high_mig["final_mean_u"], 0.12)
        self.assertLessEqual(high_mig["final_plural_frac"], 0.15)
        self.assertGreaterEqual(viable["final_mean_u"] - high_mig["final_mean_u"], 0.20)

        # E3 sensitivity 1: all founders strictly below tau=[0.05, 0.45] -> u decays instead of rising.
        cfg_sub = dict(self.cfg_b)
        cfg_sub["initial_lineage_mean_range"] = [0.05, 0.45]
        sub_tau = self._mean("lineage_regime_shock", 0.05, 0.15, 0.02, cfg_override=cfg_sub)
        self.assertLess(sub_tau["final_mean_u"], sub_tau["init_mean_u"])

        # E3 sensitivity 2: lowering survival ratio to s_plural=0.30 collapses pluralism.
        cfg_low = dict(self.cfg_b)
        cfg_low["shock_survival_plural"] = 0.30
        low_surv = self._mean("lineage_regime_shock", 0.05, 0.15, 0.02, cfg_override=cfg_low)
        self.assertLessEqual(low_surv["final_mean_u"], 0.18)
        self.assertLessEqual(low_surv["final_plural_frac"], 0.05)


if __name__ == "__main__":
    unittest.main()
