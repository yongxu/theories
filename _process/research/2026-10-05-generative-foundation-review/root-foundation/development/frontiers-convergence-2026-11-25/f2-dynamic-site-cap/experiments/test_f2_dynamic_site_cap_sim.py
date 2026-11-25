#!/usr/bin/env python3
"""Unit tests for Frontier 2 Dynamic Site/Cap Discovery CPU simulator & Rule 2 boundaries.

AI-written (Frontier 2 M4 unit test suite, 25-26 November 2026).
Pure stdlib unittest, -O-safe (zero bare assert statements).
"""
from __future__ import annotations

import sys
from pathlib import Path
import unittest

EXPERIMENTS_DIR = Path(__file__).resolve().parent
if str(EXPERIMENTS_DIR) not in sys.path:
    sys.path.insert(0, str(EXPERIMENTS_DIR))

import f2_dynamic_site_cap_sim as sim  # noqa: E402


class _OracleGuardedPlant(sim.PhysicalPlant):
    """Test wrapper raising RuntimeError if any caller reads private plant attributes."""

    def __init__(self, *args, **kwargs) -> None:
        self._guard_armed = False
        super().__init__(*args, **kwargs)
        self._guard_armed = True

    def __getattribute__(self, name: str):
        if name in ("_route", "_shared_caps", "_true_draw", "_site_avail"):
            armed = object.__getattribute__(self, "_guard_armed")
            if armed:
                caller_frame = sys._getframe(1)
                caller_self = caller_frame.f_locals.get("self")
                if caller_self is not self:
                    raise RuntimeError(f"Oracle leak: external access to {name}")
        return object.__getattribute__(self, name)


class TestDynamicSiteCapSim(unittest.TestCase):
    def test_prediction_sha_mismatch_raises_value_error(self) -> None:
        if not sim.PREDICTIONS_PATH.is_file():
            sim.cmd_predict()
        with self.assertRaises(ValueError):
            sim.cmd_evaluate("0" * 64)

    def test_no_oracle_controller_isolation(self) -> None:
        route = {0: 0, 1: 1, 2: 2, 3: 3, 4: 0, 5: 1}
        plant = _OracleGuardedPlant(
            route=route,
            site_avail={0: 1, 1: 1, 2: 1, 3: 1},
            shared_caps=[sim.SharedCapConstraint(sites=frozenset({0, 1, 2}), cap=2)],
            true_draw=3,
        )
        ctrl = sim.Controller(plant.handle_ids())
        classes, reps = ctrl.discover_classes(plant)
        self.assertEqual(len(classes), 4)
        pairs = sim.Controller.expected_alias_pairs_from_classes(classes, reps)
        selected, _, caught = ctrl.select_batch_with_lease_reprobe(plant, reps, pairs)
        self.assertFalse(caught)
        self.assertEqual(len(selected), 4)
        _, feasible, rejected = ctrl.discover_joint_bundles(plant, k_max=3)
        self.assertEqual(len(feasible[3]), 3)
        self.assertEqual(len(rejected[3]), 1)
        self.assertTrue(ctrl.switchover_gate(9, sim.FLOOR_REQ, sim.D_HI))
        ok, post = plant.execute_switchover(9, sim.FLOOR_REQ)
        self.assertTrue(ok)
        self.assertEqual(post, 6)

    def test_static_pulse_fails_within_lease_rewire_while_dynamic_reprobe_prevents_overcommit(self) -> None:
        res = sim.run_seed(8001)
        self.assertGreater(res["static_rewire_overcommits"], 0)
        self.assertEqual(res["dynamic_caught_rewires"], res["within_lease_rewire_events"])
        self.assertEqual(res["dynamic_within_lease_false_adm"], 0)

    def test_toctou_post_confirm_rewire_causes_overcommit(self) -> None:
        plant = sim.PhysicalPlant(
            route={0: 0, 1: 1, 2: 2, 3: 3},
            site_avail={0: 1, 1: 1, 2: 1, 3: 1},
        )
        ctrl = sim.Controller(plant.handle_ids())
        classes, reps = ctrl.discover_classes(plant)
        pairs = sim.Controller.expected_alias_pairs_from_classes(classes, reps)
        self.assertTrue(plant.pre_commit_confirm(reps, pairs))
        # Adversarial post-confirm rewire outside lease window
        plant.set_route(sim._post_confirm_toctou_route({0: 0, 1: 1, 2: 2, 3: 3}, reps))
        ok, reason = plant.execute_batch(reps)
        self.assertFalse(ok)
        self.assertEqual(reason, "site_overcommit")

    def test_pairwise_probe_misses_3way_shared_cap_joint_probe_blocks(self) -> None:
        plant = sim.PhysicalPlant(
            route={0: 0, 1: 1, 2: 2, 3: 3, 4: 0, 5: 1, 6: 2, 7: 3},
            site_avail={0: 1, 1: 1, 2: 1, 3: 1},
            shared_caps=[sim.SharedCapConstraint(sites=frozenset({0, 1, 2}), cap=2)],
        )
        ctrl = sim.Controller(plant.handle_ids())
        _, feasible, rejected = ctrl.discover_joint_bundles(plant, k_max=3)
        self.assertEqual(len(feasible[2]), 6)
        self.assertEqual(len(feasible[3]), 3)
        self.assertEqual(rejected[3], [(0, 1, 2)])
        ok_bad, reason_bad = plant.execute_batch([0, 1, 2])
        self.assertFalse(ok_bad)
        self.assertEqual(reason_bad, "shared_cap_overcommit")
        ok_good, reason_good = plant.execute_batch([0, 1, 3])
        self.assertTrue(ok_good)
        self.assertEqual(reason_good, "ok")

    def test_kmax3_probe_misses_arity4_bottleneck(self) -> None:
        plant = sim.PhysicalPlant(
            route={0: 0, 1: 1, 2: 2, 3: 3},
            site_avail={0: 1, 1: 1, 2: 1, 3: 1},
            shared_caps=[sim.SharedCapConstraint(sites=frozenset({0, 1, 2, 3}), cap=3)],
        )
        ctrl = sim.Controller(plant.handle_ids())
        reps, feasible, rejected = ctrl.discover_joint_bundles(plant, k_max=3)
        self.assertEqual(len(feasible[3]), 4)
        self.assertEqual(len(rejected[3]), 0)
        quad = ctrl.extrapolate_arity_4_from_k3(reps, feasible[3])
        self.assertEqual(quad, (0, 1, 2, 3))
        ok, reason = plant.execute_batch(list(quad))
        self.assertFalse(ok)
        self.assertEqual(reason, "shared_cap_overcommit")

    def test_minimax_dhi_switchover_gate_safe_in_envelope_vs_point_and_underest_breach(self) -> None:
        plant = sim.PhysicalPlant(route={0: 0}, site_avail={0: 1}, true_draw=5)
        ctrl = sim.Controller(plant.handle_ids())
        # Boundary reserve = 8: d_mid=3 and d_underest=4 admit and breach at true_draw=5
        self.assertTrue(ctrl.switchover_gate(8, sim.FLOOR_REQ, sim.D_MID))
        self.assertTrue(ctrl.switchover_gate(8, sim.FLOOR_REQ, sim.D_UNDEREST))
        ok_8, post_8 = plant.execute_switchover(8, sim.FLOOR_REQ)
        self.assertFalse(ok_8)
        self.assertEqual(post_8, 3)

        # Minimax d_hi=5 rejects reserve=8, admits reserve=9 with 0 breaches across [2,5]
        self.assertFalse(ctrl.switchover_gate(8, sim.FLOOR_REQ, sim.D_HI))
        self.assertTrue(ctrl.switchover_gate(9, sim.FLOOR_REQ, sim.D_HI))
        for d in sim.IN_ENV_DRAWS:
            plant.set_true_draw(d)
            ok, post = plant.execute_switchover(9, sim.FLOOR_REQ)
            self.assertTrue(ok)
            self.assertGreaterEqual(post, sim.FLOOR_REQ)

    def test_minimax_conservative_liveness_loss_and_tail_breach(self) -> None:
        plant = sim.PhysicalPlant(route={0: 0}, site_avail={0: 1}, true_draw=sim.D_LO)
        ctrl = sim.Controller(plant.handle_ids())
        # Conservative liveness loss at reserve=7 when realized true_draw=2
        self.assertFalse(ctrl.switchover_gate(7, sim.FLOOR_REQ, sim.D_HI))
        ok_safe, post_safe = plant.execute_switchover(7, sim.FLOOR_REQ)
        self.assertTrue(ok_safe)
        self.assertEqual(post_safe, 5)

        # Out-of-envelope tail breach at reserve=9 when true_draw=7 > d_hi=5
        plant.set_true_draw(sim.OUT_OF_ENV_DRAW)
        self.assertTrue(ctrl.switchover_gate(9, sim.FLOOR_REQ, sim.D_HI))
        ok_tail, post_tail = plant.execute_switchover(9, sim.FLOOR_REQ)
        self.assertFalse(ok_tail)
        self.assertEqual(post_tail, 2)

    def test_deterministic_seed_reproducibility(self) -> None:
        self.assertEqual(sim.run_seed(8001), sim.run_seed(8001))
        self.assertEqual(sim.run_seed(8064), sim.run_seed(8064))


if __name__ == "__main__":
    unittest.main()
