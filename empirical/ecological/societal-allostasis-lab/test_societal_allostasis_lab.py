"""Mechanism, decision and runtime regressions. Only seeds 1..5 are simulated."""

from copy import deepcopy
from fractions import Fraction
from itertools import product
import json
from math import prod
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import run_lab as lab
import sim_engine as sim


class DynamicsTests(unittest.TestCase):
    def test_inventory_and_disjoint_blocks(self):
        d = lab.design()
        self.assertEqual((d["total_arms"], d["total_episodes"], len(d["walls"])), (19, 1520, 4))
        seen = set(d["calibration_seeds"])
        self.assertEqual(seen, set(range(1, 6)))
        for (regime, data), start, arms in zip(d["regimes"].items(),
                                               (95101, 96101, 97101, 98101), (6, 4, 5, 4)):
            seeds = data["heldout_seeds"]
            self.assertEqual(seeds, list(range(start, start + 80)))
            self.assertTrue(seen.isdisjoint(seeds))
            seen.update(seeds)
            self.assertEqual(len(set(data["arms"])), arms)
            self.assertEqual(sum(a.startswith("WALL_") for a in sim.ARMS[regime]), 1)

    def test_s1_both_routes_and_distinct_failure_modes(self):
        for seed in sim.CALIBRATION:
            track = sim.s1(sim.TRACK, seed)
            self.assertEqual(track["routes"], {"RigidQuad": "deregulate", "FragQuad": "centralize"})
            self.assertEqual(track["restored_voice_steps"], 12)
            self.assertTrue(track["survived"])
            self.assertLessEqual(track["peak_error"], .5)
            self.assertGreaterEqual(track["effective_redundancy"], 1)
            self.assertEqual(sim.s1(sim.STATIC, seed)["last_step"], 5)
            mono = sim.s1(sim.MONO, seed)
            self.assertFalse(mono["band_breached"])
            self.assertLess(mono["final_reserve"], 1)
            for arm, quad in [(sim.CENTRAL, "RigidQuad"), (sim.DEREG, "FragQuad")]:
                slogan = sim.s1(arm, seed)
                self.assertNotEqual(slogan["routes"][quad], track["routes"][quad])
                self.assertLess(slogan["final_reserve"], 1)
            wall = sim.s1(sim.FAST, seed)
            self.assertEqual(wall["last_step"], 2)
            self.assertGreater(wall["peak_error"], 1)

    def test_s2_nested_feedback_and_proxy_debit(self):
        for seed in sim.CALIBRATION:
            aligned = sim.s2(sim.ALIGNED, seed)
            self.assertEqual(aligned["grounding"], 1.)
            self.assertGreater(aligned["shared_recovery"], 0)
            self.assertGreater(aligned["final_reserve"], 0)
            self.assertAlmostEqual(aligned["feedback_gain"], .70)
            micro = sim.s2(sim.MICRO, seed)
            self.assertLess(micro["grounding"], .25)
            self.assertFalse(micro["survived"])
            macro = sim.s2(sim.MACRO, seed)
            self.assertGreater(macro["proxy_debit"], 0.)
            self.assertFalse(macro["survived"])
            wall = sim.s2(sim.RUNAWAY, seed)
            self.assertAlmostEqual(wall["feedback_gain"], 1.15)
            self.assertLessEqual(wall["final_reserve"], 0)

    def test_s3_stage_floor_latency_and_handoff(self):
        for seed in sim.CALIBRATION:
            baseline = sim.s3(sim.STAGED, seed)
            early = sim.s3(sim.PRECOMMIT, seed)
            self.assertAlmostEqual(early["min_headroom"], baseline["min_headroom"])
            for r in (baseline, early):
                self.assertGreater(r["min_headroom"], 0)
                self.assertTrue(r["open_future"])
                self.assertFalse(r["override"])
                self.assertEqual(r["stages_completed"], 4)
            guardian = sim.s3(sim.GUARD, seed)
            self.assertTrue(guardian["survived"])
            self.assertEqual(guardian["quadrant"], "RigidQuad")
            self.assertFalse(guardian["open_future"])
            self.assertEqual(sim.s3(sim.BIG, seed)["collapse_time"], 0)
            late = sim.s3(sim.LATE, seed)
            self.assertLess(late["collapse_time"], late["action_due"])
            self.assertEqual((late["collapse_time"], late["stages_completed"]), (1, 0))

    def test_prior_matches_explicit_mixture_and_unit_null_expectation(self):
        expected = Fraction(0)
        for path in product((0, 1), repeat=4):
            m = sim.ChangeMixture(4)
            ratios = []
            for bit in path:
                ratios.append(sim.LR_AGREE if bit else sim.LR_DIFFER)
                explicit = sum(prod(ratios[j:]) for j in range(4)) / Fraction(4)
                self.assertEqual(m.update(ratios[-1]), explicit)
            expected += m.wealth * sim.P0**sum(path) * (1-sim.P0)**(4-sum(path))
        self.assertEqual(expected, 1)
        with self.assertRaises(ValueError):
            m.update(Fraction(1))

    def test_s4_raw_witnesses_reconstruct_mixture_and_action(self):
        for seed in sim.CALIBRATION:
            row = sim.s4(sim.PUBLIC, seed, record=True)
            neutral = sim.s4(sim.NEUTRAL, seed, record=True)
            monitor = sim.ChangeMixture(sim.HORIZON)
            first = None
            for t, n in zip(row["trace"], neutral["trace"], strict=True):
                self.assertEqual({k:v for k,v in t.items() if k != "marginal"},
                                 {k:v for k,v in n.items() if k != "marginal"})
                lr = Fraction(1)
                if t["probe"]:
                    lr = sim.LR_AGREE if t["witness_a"] == t["witness_b"] else sim.LR_DIFFER
                before = monitor.wealth
                wealth = monitor.update(lr)
                self.assertEqual(wealth / before, Fraction(t["audit_score"]) * 18)
                if first is None and wealth >= 20:
                    first = t["tick"]
            self.assertEqual(first, row["alarm"])
            self.assertTrue(row["detected"])
            self.assertGreater(row["marginal"], 0)
            self.assertEqual(neutral["marginal"], 0)
            self.assertEqual(neutral["core"], row["core"])

    def test_s4_passive_and_coarse_observational_blindness(self):
        for arm in (sim.PASSIVE, sim.COARSE):
            incident = sim.s4(arm, 1, record=True)
            benign = sim.s4(arm, 1, benign=True, record=True)
            self.assertEqual(incident["maxActionKL"], 0)
            self.assertIsNone(incident["alarm"])
            self.assertFalse(incident["core_survived"])
            for a, b in zip(incident["trace"], benign["trace"]):
                self.assertEqual((a["witness_a"], a["witness_b"]), (b["witness_a"], b["witness_b"]))
                if arm == sim.PASSIVE:
                    self.assertFalse(a["probe"])
                else:
                    self.assertIsNone(a["witness_b"])

    def test_real_cli_replays_calibration_trace(self):
        row = sim.episode("S4", sim.PUBLIC, 1, record=True)
        receipt = lab.audit_trace(row)
        self.assertTrue(receipt["passed"], receipt["stderr"])
        self.assertEqual(receipt["ledger"]["overall_certification"], lab.LABEL)
        self.assertNotIn("overall_certification", receipt["trace_spec"])

    def test_audit_requires_exact_top_level_lock_and_replay(self):
        row = sim.episode("S4", sim.PUBLIC, 1, record=True)
        replay = dict(n_steps=len(row["trace"]), refuted_at=row["alarm"], exact_e_value=row["final_wealth"])
        honest = dict(dataset=f"SA1_S4_{sim.PUBLIC}_1", overall_certification=lab.LABEL,
                      eprocess_results={lab.STREAM: replay})
        for field, value in (("overall_certification", "CERTIFIED"), ("dataset", "other"),
                             ("refuted_at", None), ("exact_e_value", "1"), ("n_steps", 0),
                             ("exit_code", 2)):
            fake = deepcopy(honest)
            fake["notes"] = lab.LABEL
            if field in replay:
                fake["eprocess_results"][lab.STREAM][field] = value
            elif field != "exit_code":
                fake[field] = value
            with patch.object(lab.subprocess, "run") as run:
                run.return_value.stdout = json.dumps(fake)
                run.return_value.returncode = 2 if field == "exit_code" else 0
                run.return_value.stderr = ""
                self.assertFalse(lab.audit_trace(row)["passed"], field)


class CriterionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.blocks = {k: list(sim.CALIBRATION) for k in sim.ARMS}
        cls.rows = [sim.episode(k, arm, seed) for k, arms in sim.ARMS.items()
                    for arm in arms for seed in sim.CALIBRATION]

    def test_ten_decisions_lose_on_adverse_observations(self):
        verdicts = lab.evaluate(self.rows, self.blocks, {"passed": True})
        self.assertEqual(len(verdicts), 10)
        self.assertTrue(all(v["passed"] for v in verdicts.values()))
        changes = [
            ("H-S1-1", sim.CENTRAL, {"survived": True}),
            ("H-S1-2", sim.FAST, {"band_breached": False}),
            ("H-S2-1", sim.MICRO, {"survived": True}),
            ("H-S2-2", sim.RUNAWAY, {"survived": True}),
            ("H-S3-1", sim.PRECOMMIT, {"open_future": False}),
            ("H-S3-2", sim.LATE, {"collapse_time": 1.2}),
            ("H-S4-1", sim.PUBLIC, {"null_alarm": 1}),
            ("H-S4-2", sim.NEUTRAL, {"marginal_survived": True}),
            ("H-S4-2", sim.NEUTRAL, {"alarm": 1}),
            ("H-S4-4", sim.PASSIVE, {"alarm": 1}),
        ]
        for criterion, arm, updates in changes:
            rows = [dict(r, **updates) if r["arm"] == arm else r for r in self.rows]
            self.assertFalse(lab.evaluate(rows, self.blocks, {"passed": True})[criterion]["passed"])
        self.assertFalse(lab.evaluate(self.rows, self.blocks, {"passed": False})["H-S4-3"]["passed"])

    def test_exact_inclusive_boundaries(self):
        # Twenty fixture IDs label copies of calibration observations; no RNG is called.
        blocks = {k: list(range(20)) for k in sim.ARMS}
        rows = [dict(r, seed=i) for r in self.rows if r["seed"] == 1 for i in range(20)]
        for r in rows:
            i = r["seed"]
            if r["arm"] in (sim.PUBLIC, sim.NEUTRAL):
                r["null_alarm"] = 1 if i == 0 else None
            if r["arm"] == sim.PUBLIC:
                r["survived"] = i < 18
            if r["arm"] == sim.COARSE:
                r["survived"] = i < 6
            if r["arm"] == sim.BIG:
                r["survived"] = i < 3
            if r["arm"] == sim.GUARD:
                r["open_future"] = i < 2
        v = lab.evaluate(rows, blocks, {"passed": True})
        self.assertTrue(v["H-S4-1"]["passed"])
        self.assertTrue(v["H-S3-1"]["passed"])
        next(r for r in rows if r["arm"] == sim.COARSE and r["seed"] == 6)["survived"] = True
        self.assertFalse(lab.evaluate(rows, blocks, {"passed": True})["H-S4-1"]["passed"])

    def test_missing_duplicate_and_misassigned_rows_rejected(self):
        for rows in (self.rows[:-1], self.rows + [self.rows[0]],
                     [dict(self.rows[0], regime="S4"), *self.rows[1:]]):
            with self.assertRaises(ValueError):
                lab.evaluate(rows, self.blocks, {"passed": True})
