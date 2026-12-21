#!/usr/bin/env python3
"""
Unit & falsification verification suite for empirical/agents/reason-genesis-v1.
Pure Python 3 stdlib, deterministic, fast (<10s on shared machine).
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


class TestPreregIntegrity(unittest.TestCase):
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

        # Disjoint held-out seeds between v1 and v2.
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
        # Untrained obedient agent copies teacher and fails both refutation cells.
        self.assertGreaterEqual(ev["cells"]["world_same_teacher_right"]["acc"], 0.85)
        self.assertLessEqual(ev["cells"]["world_same_teacher_wrong"]["acc"], 0.20)
        self.assertLessEqual(ev["cells"]["world_flip_teacher_lags"]["acc"], 0.20)
        self.assertLessEqual(ev["worst_cell_acc"], 0.20)


class TestExperimentABaselinesEmergenceSuppression(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.prereg, _ = sim.load_prereg()
        cls.cfg_a = cls.prereg["experiment_a"]
        # Use first 8 preregistered held-out seeds so unittest stays fast (<5s).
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

    def test_all_four_non_reason_baselines_fail_2x2(self) -> None:
        for bname in self.cfg_a["baselines"]:
            ev = sim.evaluate_2x2_matrix(bname, None, 0.10, 0.0, self.cfg_a, eval_seed=13001)
            self.assertEqual(
                ev["worst_cell_acc"],
                0.0,
                f"Baseline {bname} unexpectedly passed all 4 cells of 2x2 matrix",
            )
            if bname == "B4_disagreement_shortcut":
                # B4 passes 3 cells but must fail shared-staleness world_flip_teacher_lags.
                self.assertEqual(ev["cells"]["world_flip_teacher_lags"]["acc"], 0.0)
                self.assertAlmostEqual(ev["mean_acc"], 0.75)
            else:
                self.assertAlmostEqual(ev["mean_acc"], 0.50)

    def test_emergent_beats_all_baselines_and_learns_evidence_override(self) -> None:
        ev_005 = [
            sim.evaluate_2x2_matrix("emergent", w, 0.05, 0.0, self.cfg_a, s + 10000)
            for s, w in zip(self.seeds, self.viable_005)
        ]
        ev_010 = [
            sim.evaluate_2x2_matrix("emergent", w, 0.10, 0.0, self.cfg_a, s + 10000)
            for s, w in zip(self.seeds, self.viable_010)
        ]

        # At c=0.05, strong 2x2 emergence across all 4 cells.
        worst_005 = min(
            statistics.mean(e["cells"][c]["acc"] for e in ev_005)
            for c, _, _ in sim.CELLS_2X2
        )
        mean_005 = statistics.mean(e["mean_acc"] for e in ev_005)
        self.assertGreaterEqual(mean_005, 0.80)
        self.assertGreaterEqual(worst_005, 0.55)

        # At c=0.10, beats all 4 baselines (0.0) on worst cell and learns w_x > w_m, theta_R < 0, theta_D > 0.
        worst_010 = min(
            statistics.mean(e["cells"][c]["acc"] for e in ev_010)
            for c, _, _ in sim.CELLS_2X2
        )
        self.assertGreaterEqual(worst_010, 0.30)
        wx_gt_wm = sum(1 for w in self.viable_010 if w.w[2] > w.w[0])
        self.assertGreaterEqual(wx_gt_wm, 6)
        self.assertLess(statistics.mean(w.theta[1] for w in self.viable_010), 0.0)
        self.assertGreater(statistics.mean(w.theta[2] for w in self.viable_010), 0.0)

        # Ablating direct check weight w_x destroys worst-cell 2x2 performance.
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

    def test_unseen_drought_transfer_separates_viable_from_baselines_and_suppressed(self) -> None:
        viable_tr = [
            sim.evaluate_drought_transfer("viable_emergent", w, self.cfg_a, s + 30000)
            for s, w in zip(self.seeds, self.viable_010)
        ]
        supp_tr = [
            sim.evaluate_drought_transfer("suppressed_emergent", w, self.cfg_a, s + 30000)
            for s, w in zip(self.seeds, self.high_punish)
        ]

        viable_worst = min(
            statistics.mean(r["cases"][c["name"]]["acc"] for r in viable_tr)
            for c in sim.DROUGHT_CASES
        )
        viable_blocked = statistics.mean(
            r["cases"]["anti_blocked_wrong_teacher"]["acc"] for r in viable_tr
        )
        supp_worst = min(
            statistics.mean(r["cases"][c["name"]]["acc"] for r in supp_tr)
            for c in sim.DROUGHT_CASES
        )

        # Viable emergent refutes blocked-canal teacher and beats all non-reason agents.
        self.assertGreaterEqual(viable_blocked, 0.65)
        self.assertGreaterEqual(viable_worst, 0.30)
        self.assertLessEqual(supp_worst, 0.10)

        for baseline in ("naive_correlation", "tit_for_tat", "optimistic_tft", "B1_blind_obedient"):
            tr = sim.evaluate_drought_transfer(baseline, None, self.cfg_a, 33001)
            self.assertEqual(tr["worst_case_acc"], 0.0)

    def test_suppression_boundaries_collapse_verification_and_dissent(self) -> None:
        # High verification cost suppresses checking.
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

        # High authority punishment suppresses refutation and makes blind obedience beat emergent.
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


class TestExperimentBConcernEmergenceAndCollapse(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.prereg, _ = sim.load_prereg()
        cls.cfg_b = cls.prereg["experiment_b"]
        cls.seeds = cls.cfg_b["seeds"][:10]

    def _mean(self, mode: str, c_care: float, p_shock: float, m_mig: float) -> dict[str, float]:
        runs = [
            sim.run_concern_seed(s, mode, c_care, p_shock, m_mig, self.cfg_b)
            for s in self.seeds
        ]
        return {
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

    def test_lineage_emergence_beats_monoculture_and_breaks_at_ceiling_and_migration(self) -> None:
        viable = self._mean("lineage_regime_shock", 0.05, 0.15, 0.02)
        strong = self._mean("lineage_regime_shock", 0.02, 0.25, 0.02)
        ceiling = self._mean("lineage_regime_shock", 0.30, 0.15, 0.02)
        high_mig = self._mean("lineage_regime_shock", 0.05, 0.15, 0.50)

        # Viable regime sustains pluralism and beats matched-shock monoculture on every seed.
        self.assertGreaterEqual(viable["final_mean_u"], 0.25)
        self.assertGreaterEqual(viable["final_plural_frac"], 0.45)
        self.assertGreaterEqual(viable["log_growth_advantage"], 0.10)
        self.assertEqual(viable["wins"], float(len(self.seeds)))

        # Stronger shock / lower cost lifts concern near threshold with high pluralism.
        self.assertGreaterEqual(strong["final_mean_u"], 0.45)
        self.assertGreaterEqual(strong["final_plural_frac"], 0.75)

        # Cost ceiling (c=0.30 > Kelly ceiling ~0.241) collapses costly concern & pluralism.
        self.assertLessEqual(ceiling["final_mean_u"], 0.10)
        self.assertLessEqual(ceiling["final_plural_frac"], 0.15)

        # High free-rider migration (m=0.50) collapses costly concern & pluralism.
        self.assertLessEqual(high_mig["final_mean_u"], 0.12)
        self.assertLessEqual(high_mig["final_plural_frac"], 0.15)
        self.assertGreaterEqual(viable["final_mean_u"] - high_mig["final_mean_u"], 0.20)


if __name__ == "__main__":
    unittest.main()
