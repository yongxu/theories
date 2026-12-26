"""Deterministic stdlib tests for Shengsheng Boundary v2.0 operational thermometer.

Verifies:
1. AST scan: 0 bare `assert`s and 0 float literals/calls in shengsheng_thermometer.py & this file.
2. `LandedCatch` before vs after Haul-1 survey (`V^obs \\ W_R` separation & pointwise R<=K trap)
   and `uniformStoppingIff` (maximizing vs reserve-preserving + conservation law + shock price).
3. Guard/calibration 4-step vortex starting unlocked (`L_0 = empty`), matched feedback-free control,
   minimal `AirGapCut` witnesses, and durable anti-recapture repair vs temporary state-only reset.
4. Perpetual-`wait` deprivation trap caught by non-resettable `H_b^due` (contrasted with naive `CanRestore`),
   plus moving-deadline reset rejection.
5. `0/1/2` mandatory-hysteresis counterexample & small-lake costly-rescue witness (`B_n(X)` vs `L-NonDegrading`).
6. Fail-closed incomplete rows, unmapped successors, circular `F_obs` rights, and perfect-recall violations.
7. Explicit preservation of `MIR-RRI-2` honest defeat (`22/3/9/16`, `DEFEATED`) and permanent firewalls.
"""

from __future__ import annotations

import ast
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from mirror import cards, receipt_adapters, shengsheng_thermometer as sst  # noqa: E402


def _build_landed_catch_system(*, with_haul1_survey: bool) -> dict[str, object]:
    """Construct the season-4 LandedCatch (B=4 small, B=7 large) finite quotient.

    Moored states are quotiented into `m_safe` (brood >= 2, Healthy) and
    `m_unhealthy` (moored 1 2 / moored 0 3, brood < 2).
    """
    # States: s_<breeders>_<catch> (small lake), l_<breeders>_<catch> (large lake),
    # quotient moored sinks: m_safe (2 <= brood), m_unhealthy (brood < 2).
    rows = [
        {"obs": "c0_hc", "survey": "none", "state": "s_4_0"},
        {"obs": "c0_hc", "survey": "none", "state": "l_7_0"},
        {
            "obs": "c1_hc",
            "survey": "small_lt4" if with_haul1_survey else "none",
            "state": "s_3_1",
        },
        {
            "obs": "c1_hc",
            "survey": "large_ge4" if with_haul1_survey else "none",
            "state": "l_6_1",
        },
        {
            "obs": "c2_hc",
            "survey": "small_lt4" if with_haul1_survey else "none",
            "state": "s_2_2",
        },
        {
            "obs": "c2_hc",
            "survey": "large_ge4" if with_haul1_survey else "none",
            "state": "l_5_2",
        },
        {
            "obs": "c3_c_only",
            "survey": "small_lt4" if with_haul1_survey else "none",
            "state": "s_1_3",
        },
        {
            "obs": "c3_hc",
            "survey": "large_ge4" if with_haul1_survey else "none",
            "state": "l_4_3",
        },
        {
            "obs": "c4_c_only",
            "survey": "large_ge4" if with_haul1_survey else "none",
            "state": "l_3_4",
        },
        {"obs": "moored", "survey": "none", "state": "m_safe"},
        {"obs": "moored_bad", "survey": "none", "state": "m_unhealthy"},
    ]
    hard_floor = {
        "s_4_0": True,
        "l_7_0": True,
        "s_3_1": True,
        "l_6_1": True,
        "s_2_2": True,
        "l_5_2": True,
        "s_1_3": False,  # Healthy requires >= 2 breeders!
        "l_4_3": True,
        "l_3_4": True,
        "m_safe": True,
        "m_unhealthy": False,  # moored 1 2 and moored 0 3 violate Healthy (2 <= brood)!
    }
    actions = {
        "s_4_0": ["haul", "close"],
        "l_7_0": ["haul", "close"],
        "s_3_1": ["haul", "close"],
        "l_6_1": ["haul", "close"],
        "s_2_2": ["haul", "close"],
        "l_5_2": ["haul", "close"],
        "s_1_3": ["close"],
        "l_4_3": ["haul", "close"],
        "l_3_4": ["close"],
        "m_safe": ["idle"],
        "m_unhealthy": ["idle"],
    }
    transitions = {
        ("s_4_0", "haul"): ["s_3_1"],
        ("s_4_0", "close"): ["m_safe"],
        ("l_7_0", "haul"): ["l_6_1"],
        ("l_7_0", "close"): ["m_safe"],
        ("s_3_1", "haul"): ["s_2_2"],
        ("s_3_1", "close"): ["m_safe"],
        ("l_6_1", "haul"): ["l_5_2"],
        ("l_6_1", "close"): ["m_safe"],
        ("s_2_2", "haul"): ["s_1_3"],
        ("s_2_2", "close"): ["m_unhealthy"],  # fishing 2 2 --close--> moored 1 2 (< 2 breeders!)
        ("l_5_2", "haul"): ["l_4_3"],
        ("l_5_2", "close"): ["m_safe"],
        ("s_1_3", "close"): ["m_unhealthy"],  # fishing 1 3 --close--> moored 0 3 (< 2 breeders!)
        ("l_4_3", "haul"): ["l_3_4"],
        ("l_4_3", "close"): ["m_safe"],
        ("l_3_4", "close"): ["m_safe"],
        ("m_safe", "idle"): ["m_safe"],
        ("m_unhealthy", "idle"): ["m_unhealthy"],
    }
    # Independent physical reference rights (best safe policy per physical state):
    # Small lake safely hauls at catch 0 then must close at catch 1;
    # Large lake hauls at catch 0..3 then closes at catch 4.
    required_rights_by_state = {
        "s_4_0": ["haul"],
        "s_3_1": ["close"],
        "s_2_2": ["close"],
        "s_1_3": ["close"],
        "l_7_0": ["haul"],
        "l_6_1": ["haul"],
        "l_5_2": ["haul"],
        "l_4_3": ["haul"],
        "l_3_4": ["close"],
        "m_safe": ["idle"],
        "m_unhealthy": ["idle"],
    }
    return {
        "rows": rows,
        "observe_keys": ["obs", "survey"],
        "state_key": "state",
        "hard_floor_by_state": hard_floor,
        "actions_by_state": actions,
        "transitions": transitions,
        "required_rights_by_state": required_rights_by_state,
        "initial_cells": [("c0_hc", "none")],
    }


class TestShengshengThermometer(unittest.TestCase):
    def test_ast_zero_bare_asserts_zero_floats(self) -> None:
        targets = (
            REPO_ROOT / "mirror" / "thermometer" / "shengsheng.py",
            Path(__file__),
        )
        for path in targets:
            tree = ast.parse(path.read_text(encoding="utf-8"))
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            floats = [
                n.value
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and isinstance(n.value, float)
            ]
            float_calls = [
                n
                for n in ast.walk(tree)
                if isinstance(n, ast.Call)
                and isinstance(n.func, ast.Name)
                and n.func.id == "float"
            ]
            self.assertEqual(asserts, [], str(path))
            self.assertEqual(floats, [], str(path))
            self.assertEqual(float_calls, [], str(path))

    def test_landed_catch_before_vs_after_haul1_survey_w_r(self) -> None:
        before = sst.compute_persistent_compatibility(**_build_landed_catch_system(with_haul1_survey=False))
        self.assertEqual(before["standing"], "QUE")
        self.assertEqual(before["status"], "V_OBS_NOT_PERSISTENT_W_R")
        # Initial cell z0 is in V^obs (close is safe forever) AND passes pointwise R(z0) <= K_1step(z0),
        # yet z0 is NOT in W_R because unsplit haul reaches z2 where small lake cannot haul safely!
        self.assertIn(["c0_hc", "none"], before["v_obs_cells"])
        self.assertNotIn(["c0_hc", "none"], before["w_r_cells"])
        self.assertIn(["c0_hc", "none"], before["v_obs_minus_w_r"])
        self.assertIn(["c0_hc", "none"], before["pointwise_ok_but_not_w_r"])

        after = sst.compute_persistent_compatibility(**_build_landed_catch_system(with_haul1_survey=True))
        self.assertEqual(after["standing"], "LI")
        self.assertEqual(after["status"], "PERSISTENTLY_COMPATIBLE_W_R")
        self.assertIn(["c0_hc", "none"], after["w_r_cells"])
        self.assertIn(["c1_hc", "small_lt4"], after["w_r_cells"])
        self.assertIn(["c1_hc", "large_ge4"], after["w_r_cells"])

    def test_landed_catch_uniform_stopping_conservation_and_shock(self) -> None:
        # Season H=4; small lake B=4 (r=1), large lake B=7 (r=4).
        # Step observations at catch n=0..4 matching catchAndMenu 4 & surveyAt d:
        # At B=4, n=4: brood=0, so closeOnMenu is False -> (4, False, False)!
        coarse_steps = {
            "small": [(0, True, True), (1, True, True), (2, True, True), (3, False, True), (4, False, False)],
            "large": [(0, True, True), (1, True, True), (2, True, True), (3, True, True), (4, False, True)],
        }
        # surveyAt 1: (catchCount, catchCount == 1, if catchCount == 1 then 3 < brood else False)
        fine_steps = {
            "small": [(0, False, False), (1, True, False), (2, False, False), (3, False, False), (4, False, False)],
            "large": [(0, False, False), (1, True, True), (2, False, False), (3, False, False), (4, False, False)],
        }
        res_fine = sst.solve_uniform_stopping(
            breeders_by_world={"small": 4, "large": 7},
            season_horizon=4,
            coarse_step_observations_by_world=coarse_steps,
            fine_step_observations_by_world=fine_steps,
            lower_bounds_by_world={"small": 1, "large": 4},
            voluntary_choices_by_world={"small": 1, "large": 2},
        )
        self.assertEqual(res_fine["standing"], "LI")
        self.assertTrue(res_fine["feasible"])
        self.assertTrue(res_fine["policy_matches_k_star"])
        self.assertEqual(res_fine["k_star"], {"large": 4, "small": 1})
        self.assertEqual(res_fine["s_star"], {"large": 0, "small": 0})

        cmp = res_fine["coarse_fine_comparison"]
        self.assertIsNotNone(cmp)
        self.assertEqual(cmp["coarse"]["k_star"], {"large": 1, "small": 1})
        self.assertEqual(cmp["coarse"]["s_star"], {"large": 3, "small": 0})
        self.assertEqual(cmp["fine"]["k_star"], {"large": 4, "small": 1})
        self.assertEqual(cmp["fine"]["s_star"], {"large": 0, "small": 0})
        self.assertEqual(cmp["delta_k_fine_minus_coarse"], {"large": 3, "small": 0})
        self.assertEqual(cmp["delta_s_coarse_minus_fine"], {"large": 3, "small": 0})
        self.assertTrue(cmp["conservation_identity_holds"])

        # Voluntary reserve-preserving stopping (1, 2) under the SAME fine information
        vol = res_fine["voluntary_reserve_preserving"]
        self.assertTrue(vol["admissible_within_k_star"])
        self.assertTrue(vol["realizable_by_single_policy"])
        self.assertEqual(vol["preserved_slack_by_world"], {"large": 2, "small": 0})

        # Impossible voluntary stopping vector (1, 2) on indistinguishable worlds with k*=(2, 2)
        indist_steps = {
            "w0": ["same", "same", "same"],
            "w1": ["same", "same", "same"],
        }
        impossible_vol = sst.solve_uniform_stopping(
            worlds=["w0", "w1"],
            max_safe_by_world={"w0": 2, "w1": 2},
            step_observations_by_world=indist_steps,
            voluntary_choices_by_world={"w0": 1, "w1": 2},
        )
        self.assertEqual(impossible_vol["standing"], "FEILI")
        self.assertEqual(impossible_vol["status"], "VOLUNTARY_CHOICE_OBSERVATION_INCONSISTENT")
        self.assertFalse(impossible_vol["voluntary_reserve_preserving"]["realizable_by_single_policy"])

        # Demanding l=(1, 4) under coarse history is infeasible with exact witness (large, small)
        res_coarse_fail = sst.solve_uniform_stopping(
            breeders_by_world={"small": 4, "large": 7},
            season_horizon=4,
            step_observations_by_world=coarse_steps,
            lower_bounds_by_world={"small": 1, "large": 4},
        )
        self.assertEqual(res_coarse_fail["standing"], "FEILI")
        self.assertFalse(res_coarse_fail["feasible"])
        self.assertEqual(
            res_coarse_fail["infeasibility_witnesses"][0]["world_w"],
            "large",
        )
        self.assertEqual(
            res_coarse_fail["infeasibility_witnesses"][0]["world_v"],
            "small",
        )

        # Robustness price k_0* - k_d* with exact LandedCatch.surveyAt physics:
        # In LandedCatch.surveyAt d: returns 3 < brood when catchCount == d.
        # 1) For B=5 vs B=7 at d=2: at catch 2, B=5 has brood=3 (3<3 False), B=7 has brood=5 (3<5 True)!
        survey2_steps = {
            "small": [(0, False, False), (1, False, False), (2, True, False), (3, False, False), (4, False, False)],
            "large": [(0, False, False), (1, False, False), (2, True, True), (3, False, False), (4, False, False)],
        }
        res_shock_s2 = sst.solve_uniform_stopping(
            breeders_by_world={"small": 5, "large": 7},
            season_horizon=4,
            step_observations_by_world=survey2_steps,
            shock_d=1,
        )
        self.assertEqual(res_shock_s2["robustness"]["k_0_star"], {"large": 4, "small": 2})
        # With d=1, small lake r_1=1 is BEFORE surveyAt 2 fires -> collapses large lake to 1 too!
        self.assertEqual(res_shock_s2["robustness"]["k_d_star"], {"large": 1, "small": 1})
        self.assertEqual(res_shock_s2["robustness"]["robustness_price_by_world"], {"large": 3, "small": 1})

        # 2) surveyAt 1 on (B=4, B=7) with d=1: r_0=(1,4), r_1=(0,3) -> k_0*=(1,4), k_1*=(0,0)
        res_shock_s1 = sst.solve_uniform_stopping(
            breeders_by_world={"small": 4, "large": 7},
            season_horizon=4,
            step_observations_by_world=fine_steps,
            shock_d=1,
        )
        self.assertEqual(res_shock_s1["robustness"]["k_0_star"], {"large": 4, "small": 1})
        self.assertEqual(res_shock_s1["robustness"]["k_d_star"], {"large": 0, "small": 0})
        self.assertEqual(res_shock_s1["robustness"]["robustness_price_by_world"], {"large": 4, "small": 1})

    def test_guard_4_step_vortex_durable_cut_vs_temporary_reset(self) -> None:
        channels = [
            "adverse_classification",
            "review_erosion",
            "counterexample_blocked",
            "heavier_intervention",
            "independent_audit",
        ]
        edges = [
            ("adverse_classification", "review_erosion"),
            ("review_erosion", "counterexample_blocked"),
            ("counterexample_blocked", "heavier_intervention"),
            ("heavier_intervention", "adverse_classification"),
        ]
        res = sst.analyze_write_closure_vortex(
            channels=channels,
            edges=edges,
            direct_pressures=["adverse_classification"],
            initial_locked=[],  # strictly unlocked start L_0 = empty!
            anchors=["counterexample_blocked", "independent_audit"],
            is_guard_calibration_loop=True,
            capacities={c: 1 for c in channels},
            burden_trace=[
                {c: 0 for c in channels},
                {"adverse_classification": 2, "review_erosion": 0, "counterexample_blocked": 0, "heavier_intervention": 0, "independent_audit": 0},
                {"adverse_classification": 2, "review_erosion": 2, "counterexample_blocked": 0, "heavier_intervention": 0, "independent_audit": 0},
                {"adverse_classification": 2, "review_erosion": 2, "counterexample_blocked": 2, "heavier_intervention": 0, "independent_audit": 0},
                {"adverse_classification": 2, "review_erosion": 2, "counterexample_blocked": 2, "heavier_intervention": 2, "independent_audit": 0},
            ],
            repair_proposals=[
                {
                    "name": "temporary_state_only_reset",
                    "removed_edges": [],
                    "removed_direct_pressures": [],
                    "new_initial_locked": [],
                    "target_anchors": ["counterexample_blocked"],
                },
                {
                    "name": "durable_airgap_cut_repair",
                    "removed_edges": [("review_erosion", "counterexample_blocked")],
                    "removed_direct_pressures": [],
                    "new_initial_locked": [],
                    "target_anchors": ["counterexample_blocked"],
                },
            ],
        )
        self.assertEqual(res["standing"], "FEILI")
        self.assertEqual(res["status"], "GUARD_CALIBRATION_VORTEX_DETECTED")
        self.assertTrue(res["vortex_from_unlocked_start"])
        self.assertTrue(res["has_4_step_cycle"])
        self.assertEqual(
            res["unlocked_start_vortex_channels"],
            ["counterexample_blocked", "heavier_intervention", "review_erosion"],
        )
        self.assertEqual(
            res["feedback_free_control"]["write_closure_d"],
            ["adverse_classification"],
        )
        self.assertTrue(res["anchors"]["independent_audit"]["air_gap_cut_exists"])
        self.assertFalse(res["anchors"]["counterexample_blocked"]["air_gap_cut_exists"])
        self.assertEqual(
            len(res["anchors"]["counterexample_blocked"]["minimal_edge_cut_to_restore"]),
            1,
        )
        self.assertTrue(res["dynamics_check"]["monotone_ok"])
        self.assertTrue(res["dynamics_check"]["causal_attribution_ok"])
        self.assertTrue(res["dynamics_check"]["observed_lost_subset_write_closure_s"])

        temp_rep, dur_rep = res["repair_proposals"]
        self.assertEqual(temp_rep["classification"], "TEMPORARY_STATE_RESET_RECAPTURED")
        self.assertTrue(temp_rep["recaptured"])
        self.assertFalse(temp_rep["durable"])

        self.assertEqual(dur_rep["classification"], "DURABLE_AIRGAP_REPAIR")
        self.assertFalse(dur_rep["recaptured"])
        self.assertTrue(dur_rep["durable"])
        self.assertEqual(dur_rep["air_gap_cut_witnesses"]["counterexample_blocked"], ["counterexample_blocked"])

    def test_perpetual_wait_trap_caught_by_h_b_due(self) -> None:
        # Abstract loop where waiting can always 1-step restore (naive CanRestore holds),
        # yet repeating `wait` stalls clock at 0 < deadline 2 -> caught as PERPETUAL_WAIT_DEPRIVATION.
        res_stalled = sst.compute_persistent_compatibility(
            cells={"z_wait": ["waiting"], "z_done": ["discharged"]},
            hard_floor_by_state={"waiting": True, "discharged": True},
            actions_by_state={"waiting": ["wait", "restore"], "discharged": ["idle"]},
            transitions={
                ("waiting", "wait"): ["waiting"],
                ("waiting", "restore"): ["discharged"],
                ("discharged", "idle"): ["discharged"],
            },
            clock_by_state={"waiting": 0, "discharged": 1},
            obligations_by_state={
                "waiting": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2, "trigger_time": 0}],
                "discharged": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0}],
            },
            candidate_policy_by_cell={"z_wait": "wait", "z_done": "idle"},
        )
        self.assertEqual(res_stalled["standing"], "FEILI")
        self.assertTrue(res_stalled["perpetual_wait_detected"])
        self.assertIn("waiting", res_stalled["naive_can_restore_trapped_states"])
        self.assertEqual(len(res_stalled["discharged_sink_self_loops"]), 1)

        # Unrolled finite clock system with deadline=2: always_wait hits waiting_t2 where H_b^due fails!
        res_unrolled = sst.compute_persistent_compatibility(
            cells={
                "z_t0": ["w_t0"],
                "z_t1": ["w_t1"],
                "z_t2": ["w_t2"],
                "z_done_t1": ["done_t1"],
                "z_done_t2": ["done_t2"],
                "z_done_t3": ["done_t3"],
            },
            hard_floor_by_state={
                "w_t0": True,
                "w_t1": True,
                "w_t2": True,
                "done_t1": True,
                "done_t2": True,
                "done_t3": True,
            },
            actions_by_state={
                "w_t0": ["wait", "restore"],
                "w_t1": ["wait", "restore"],
                "w_t2": ["wait", "restore"],
                "done_t1": ["idle"],
                "done_t2": ["idle"],
                "done_t3": ["idle"],
            },
            transitions={
                ("w_t0", "wait"): ["w_t1"],
                ("w_t0", "restore"): ["done_t1"],
                ("w_t1", "wait"): ["w_t2"],
                ("w_t1", "restore"): ["done_t2"],
                ("w_t2", "wait"): ["w_t2"],
                ("w_t2", "restore"): ["done_t3"],
                ("done_t1", "idle"): ["done_t1"],
                ("done_t2", "idle"): ["done_t2"],
                ("done_t3", "idle"): ["done_t3"],
            },
            clock_by_state={"w_t0": 0, "w_t1": 1, "w_t2": 2, "done_t1": 1, "done_t2": 2, "done_t3": 3},
            obligations_by_state={
                "w_t0": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2, "trigger_time": 0}],
                "w_t1": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2, "trigger_time": 0}],
                "w_t2": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2, "trigger_time": 0}],
                "done_t1": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0}],
                "done_t2": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0}],
                "done_t3": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0}],
            },
            required_rights_by_cell={
                "z_t0": ["wait"],
                "z_t1": ["wait"],
                "z_t2": ["restore"],
                "z_done_t1": ["idle"],
                "z_done_t2": ["idle"],
                "z_done_t3": ["idle"],
            },
            initial_cells=["z_t0"],
            candidate_policy_by_cell={
                "z_t0": "wait",
                "z_t1": "wait",
                "z_t2": "restore",
                "z_done_t1": "idle",
                "z_done_t2": "idle",
                "z_done_t3": "idle",
            },
        )
        self.assertEqual(res_unrolled["standing"], "FEILI")
        self.assertTrue(len(res_unrolled["h_due_violations"]) >= 1)
        self.assertEqual(res_unrolled["h_due_violations"][0]["state"], "w_t2")

        # Rolling / moving deadline reset attempt must also be caught!
        res_reset = sst.compute_persistent_compatibility(
            cells={"z0": ["w0"], "z1": ["w1"], "z_done_t1": ["done_t1"], "z_done_t2": ["done_t2"]},
            hard_floor_by_state={"w0": True, "w1": True, "done_t1": True, "done_t2": True},
            actions_by_state={"w0": ["wait", "restore"], "w1": ["restore"], "done_t1": ["idle"], "done_t2": ["idle"]},
            transitions={
                ("w0", "wait"): ["w1"],
                ("w0", "restore"): ["done_t1"],
                ("w1", "restore"): ["done_t2"],
                ("done_t1", "idle"): ["done_t1"],
                ("done_t2", "idle"): ["done_t2"],
            },
            clock_by_state={"w0": 0, "w1": 1, "done_t1": 1, "done_t2": 2},
            obligations_by_state={
                "w0": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2, "trigger_time": 0}],
                "w1": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 5, "trigger_time": 0}],
                "done_t1": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0}],
                "done_t2": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
            },
        )
        self.assertEqual(res_reset["standing"], "FEILI")
        self.assertEqual(res_reset["deadline_reset_violations"][0]["reason"], "DEADLINE_RESET_VIOLATION")

        # Candidate policy that avoids stalled wait and chooses restore must succeed (LI)!
        res_restore = sst.compute_persistent_compatibility(
            cells={"z_wait": ["waiting"], "z_done": ["discharged"]},
            hard_floor_by_state={"waiting": True, "discharged": True},
            actions_by_state={"waiting": ["wait", "restore"], "discharged": ["idle"]},
            transitions={
                ("waiting", "wait"): ["waiting"],
                ("waiting", "restore"): ["discharged"],
                ("discharged", "idle"): ["discharged"],
            },
            clock_by_state={"waiting": 0, "discharged": 1},
            obligations_by_state={
                "waiting": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2, "trigger_time": 0}],
                "discharged": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0}],
            },
            candidate_policy_by_cell={"z_wait": "restore", "z_done": "idle"},
        )
        self.assertEqual(res_restore["standing"], "LI")
        self.assertEqual(len(res_restore["discharged_sink_self_loops"]), 1)
        self.assertEqual(res_restore["discharged_sink_self_loops"][0]["state"], "discharged")

        # Multiple obligations on the SAME bearer b must NOT overwrite each other
        res_multi_ob = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"]},
            hard_floor_by_state={"s0": True},
            actions_by_state={"s0": ["idle"]},
            transitions={("s0", "idle"): ["s0"]},
            clock_by_state={"s0": 3},
            obligations_by_state={
                "s0": [
                    {"id": "ob1", "bearer": "b", "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0},
                    {"id": "ob2", "bearer": "b", "discharged": False, "outstanding": True, "deadline": 3, "trigger_time": 0},
                ]
            },
        )
        self.assertEqual(res_multi_ob["standing"], "FEILI")
        self.assertEqual(len(res_multi_ob["h_due_violations"]), 1)
        self.assertEqual(res_multi_ob["h_due_violations"][0]["deadline"], 3)

        # Empty candidate_policy_by_cell={} must NOT suppress perpetual_wait -> fails closed WEI!
        empty_cand = sst.compute_persistent_compatibility(
            cells={"z_wait": ["waiting"], "z_done": ["discharged"]},
            hard_floor_by_state={"waiting": True, "discharged": True},
            actions_by_state={"waiting": ["wait", "restore"], "discharged": ["idle"]},
            transitions={
                ("waiting", "wait"): ["waiting"],
                ("waiting", "restore"): ["discharged"],
                ("discharged", "idle"): ["discharged"],
            },
            clock_by_state={"waiting": 0, "discharged": 1},
            obligations_by_state={
                "waiting": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2, "trigger_time": 0}],
                "discharged": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0}],
            },
            candidate_policy_by_cell={},
        )
        self.assertEqual(empty_cand["standing"], "WEI")
        self.assertEqual(empty_cand["status"], "CANDIDATE_POLICY_INCOMPLETE")

        # Duplicate obligation id on same state must fail closed WEI
        dup_ob = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"]},
            hard_floor_by_state={"s0": True},
            actions_by_state={"s0": ["idle"]},
            transitions={("s0", "idle"): ["s0"]},
            clock_by_state={"s0": 0},
            obligations_by_state={
                "s0": [
                    {"id": "x", "bearer": "b", "discharged": False, "outstanding": True, "deadline": 2, "trigger_time": 0},
                    {"id": "x", "bearer": "b", "discharged": False, "outstanding": True, "deadline": 3, "trigger_time": 0},
                ]
            },
        )
        self.assertEqual(dup_ob["standing"], "WEI")
        self.assertEqual(dup_ob["status"], "DUPLICATE_OBLIGATION_ID")

        # Candidate policy avoiding deadline-reset edge succeeds (LI)
        avoid_reset = sst.compute_persistent_compatibility(
            cells={"z0": ["w0"], "z1": ["w1"], "z_done": ["done_t1"], "z_done_t2": ["done_t2"]},
            hard_floor_by_state={"w0": True, "w1": True, "done_t1": True, "done_t2": True},
            actions_by_state={"w0": ["wait", "restore"], "w1": ["restore"], "done_t1": ["idle"], "done_t2": ["idle"]},
            transitions={
                ("w0", "wait"): ["w1"],
                ("w0", "restore"): ["done_t1"],
                ("w1", "restore"): ["done_t2"],
                ("done_t1", "idle"): ["done_t1"],
                ("done_t2", "idle"): ["done_t2"],
            },
            clock_by_state={"w0": 0, "w1": 1, "done_t1": 1, "done_t2": 2},
            obligations_by_state={
                "w0": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2, "trigger_time": 0}],
                "w1": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 5, "trigger_time": 0}],
                "done_t1": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0}],
                "done_t2": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
            },
            initial_cells=["z0"],
            candidate_policy_by_cell={"z0": "restore", "z_done": "idle"},
        )
        self.assertEqual(avoid_reset["standing"], "LI")

    def test_h_b_due_five_closures_and_sink_self_loop(self) -> None:
        # 1. dischargedNotOutstanding: discharged=True and outstanding=True must fail closed FEILI
        #    both without and with discharged_at.
        for extra_fields in ({}, {"discharged_at": 1}):
            conflict_res = sst.compute_persistent_compatibility(
                cells={"z0": ["s0"]},
                hard_floor_by_state={"s0": True},
                actions_by_state={"s0": ["idle"]},
                transitions={("s0", "idle"): ["s0"]},
                clock_by_state={"s0": 1},
                obligations_by_state={
                    "s0": [
                        {
                            "bearer": "b",
                            "discharged": True,
                            "outstanding": True,
                            "deadline": 2,
                            "trigger_time": 0,
                            **extra_fields,
                        }
                    ]
                },
            )
            self.assertEqual(conflict_res["standing"], "FEILI")
            self.assertEqual(conflict_res["status"], "OBLIGATION_DEADLINE_VIOLATED")
            self.assertEqual(
                conflict_res["h_due_violations"][0]["reason"],
                "DISCHARGED_AND_OUTSTANDING_CONFLICT",
            )

        # 2. Strict deadline immutability: d_t < d_s while outstanding must fail FEILI
        shrink_dl = sst.compute_persistent_compatibility(
            cells={"z0": ["w0"], "z1": ["w1"], "z_done_t1": ["done_t1"], "z_done_t2": ["done_t2"]},
            hard_floor_by_state={"w0": True, "w1": True, "done_t1": True, "done_t2": True},
            actions_by_state={"w0": ["wait", "restore"], "w1": ["restore"], "done_t1": ["idle"], "done_t2": ["idle"]},
            transitions={
                ("w0", "wait"): ["w1"],
                ("w0", "restore"): ["done_t1"],
                ("w1", "restore"): ["done_t2"],
                ("done_t1", "idle"): ["done_t1"],
                ("done_t2", "idle"): ["done_t2"],
            },
            clock_by_state={"w0": 0, "w1": 1, "done_t1": 1, "done_t2": 2},
            obligations_by_state={
                "w0": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 5, "trigger_time": 0}],
                "w1": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 3, "trigger_time": 0}],
                "done_t1": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
                "done_t2": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 3, "trigger_time": 0}],
            },
        )
        self.assertEqual(shrink_dl["standing"], "FEILI")
        self.assertEqual(shrink_dl["deadline_reset_violations"][0]["reason"], "DEADLINE_MUTATION_VIOLATION")

        # 3. Strict unit clock step: reject clock jumps 0 -> 2 on wait AND on discharge
        jump_wait = sst.compute_persistent_compatibility(
            cells={"z0": ["w0"], "z2": ["w2"], "z_done": ["done_t3"]},
            hard_floor_by_state={"w0": True, "w2": True, "done_t3": True},
            actions_by_state={"w0": ["wait"], "w2": ["restore"], "done_t3": ["idle"]},
            transitions={
                ("w0", "wait"): ["w2"],
                ("w2", "restore"): ["done_t3"],
                ("done_t3", "idle"): ["done_t3"],
            },
            clock_by_state={"w0": 0, "w2": 2, "done_t3": 3},
            obligations_by_state={
                "w0": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 5, "trigger_time": 0}],
                "w2": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 5, "trigger_time": 0}],
                "done_t3": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
            },
        )
        self.assertEqual(jump_wait["standing"], "FEILI")
        self.assertEqual(jump_wait["deadline_reset_violations"][0]["reason"], "NON_UNIT_CLOCK_STEP")

        jump_discharge = sst.compute_persistent_compatibility(
            cells={"z0": ["w0"], "z_done": ["done_t2"]},
            hard_floor_by_state={"w0": True, "done_t2": True},
            actions_by_state={"w0": ["restore"], "done_t2": ["idle"]},
            transitions={("w0", "restore"): ["done_t2"], ("done_t2", "idle"): ["done_t2"]},
            clock_by_state={"w0": 0, "done_t2": 2},
            obligations_by_state={
                "w0": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 5, "trigger_time": 0}],
                "done_t2": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
            },
        )
        self.assertEqual(jump_discharge["standing"], "FEILI")
        self.assertEqual(jump_discharge["deadline_reset_violations"][0]["reason"], "NON_UNIT_CLOCK_STEP")

        # allow_discharged_sink_self_loop=True vs False (directly & via evaluate_shengsheng_boundary)
        sink_compat_spec = {
            "cells": {"z0": ["w0"], "z_done": ["done"]},
            "hard_floor_by_state": {"w0": True, "done": True},
            "actions_by_state": {"w0": ["restore"], "done": ["idle"]},
            "transitions": {("w0", "restore"): ["done"], ("done", "idle"): ["done"]},
            "clock_by_state": {"w0": 0, "done": 1},
            "obligations_by_state": {
                "w0": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2, "trigger_time": 0}],
                "done": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0}],
            },
            "initial_cells": ["z0"],
            "candidate_policy_by_cell": {"z0": "restore", "z_done": "idle"},
        }
        sink_allowed = sst.compute_persistent_compatibility(**sink_compat_spec)
        self.assertEqual(sink_allowed["standing"], "LI")
        self.assertEqual(len(sink_allowed["discharged_sink_self_loops"]), 1)
        self.assertEqual(
            sink_allowed["discharged_sink_self_loops"][0]["reason"],
            "DISCHARGED_SINK_SELF_LOOP_CLOCK_ALLOWED",
        )

        sink_forbidden = sst.compute_persistent_compatibility(
            **sink_compat_spec,
            allow_discharged_sink_self_loop=False,
        )
        self.assertEqual(sink_forbidden["standing"], "FEILI")
        self.assertEqual(sink_forbidden["status"], "OBLIGATION_DEADLINE_VIOLATED")
        self.assertEqual(sink_forbidden["discharged_sink_self_loops"], [])
        self.assertEqual(
            sink_forbidden["deadline_reset_violations"][0]["reason"],
            "STALLED_CLOCK_AFTER_DISCHARGE",
        )

        boundary_sink_forbidden = sst.evaluate_shengsheng_boundary(
            {
                "claim": "Strict Lean unit-clock check rejects finite-state discharged sink loop",
                "compatibility_spec": {**sink_compat_spec, "allow_discharged_sink_self_loop": False},
            },
            repo_root=REPO_ROOT,
        )
        self.assertEqual(boundary_sink_forbidden["standing"], "FEILI")
        self.assertEqual(
            boundary_sink_forbidden["persistent_compatibility"]["deadline_reset_violations"][0]["reason"],
            "STALLED_CLOCK_AFTER_DISCHARGE",
        )

        # Empty-obligation state self-loop at constant clock is NOT a discharged sink self-loop
        empty_ob_stalled = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"]},
            hard_floor_by_state={"s0": True},
            actions_by_state={"s0": ["idle"]},
            transitions={("s0", "idle"): ["s0"]},
            clock_by_state={"s0": 0},
            obligations_by_state={"s0": []},
        )
        self.assertEqual(empty_ob_stalled["standing"], "FEILI")
        self.assertEqual(empty_ob_stalled["discharged_sink_self_loops"], [])
        self.assertEqual(
            empty_ob_stalled["deadline_reset_violations"][0]["reason"],
            "STALLED_CLOCK_AFTER_DISCHARGE",
        )

        # 4. dischargedStable & no skipping empty-outstanding_s states:
        # (a) Un-discharging regression done -> bad
        undischarge = sst.compute_persistent_compatibility(
            cells={"z_done": ["done_t1"], "z_bad": ["bad_t2"]},
            hard_floor_by_state={"done_t1": True, "bad_t2": True},
            actions_by_state={"done_t1": ["regress"], "bad_t2": ["idle"]},
            transitions={("done_t1", "regress"): ["bad_t2"], ("bad_t2", "idle"): ["bad_t2"]},
            clock_by_state={"done_t1": 1, "bad_t2": 2},
            obligations_by_state={
                "done_t1": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
                "bad_t2": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 5, "trigger_time": 0}],
            },
        )
        self.assertEqual(undischarge["standing"], "FEILI")
        self.assertEqual(
            undischarge["deadline_reset_violations"][0]["reason"],
            "UNDISCHARGE_OR_REGRESSION_VIOLATION",
        )

        # (b) Silent deletion of discharged obligation on empty-outstanding_s state
        silent_del_discharged = sst.compute_persistent_compatibility(
            cells={"z_done": ["done_t1"], "z_empty": ["empty_t2"], "z_sink": ["done_sink"]},
            hard_floor_by_state={"done_t1": True, "empty_t2": True, "done_sink": True},
            actions_by_state={"done_t1": ["drop", "keep"], "empty_t2": ["step"], "done_sink": ["idle"]},
            transitions={
                ("done_t1", "drop"): ["empty_t2"],
                ("done_t1", "keep"): ["done_sink"],
                ("empty_t2", "step"): ["empty_t2"],
                ("done_sink", "idle"): ["done_sink"],
            },
            clock_by_state={"done_t1": 1, "empty_t2": 2, "done_sink": 2},
            obligations_by_state={
                "done_t1": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
                "empty_t2": [],
                "done_sink": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
            },
        )
        self.assertEqual(silent_del_discharged["standing"], "FEILI")
        reasons_del = {v["reason"] for v in silent_del_discharged["deadline_reset_violations"]}
        self.assertIn("SILENT_DISCHARGED_DELETION", reasons_del)

        # Candidate policy avoiding regression/deletion edges stays isolated and passes LI
        isolated_keep = sst.compute_persistent_compatibility(
            cells={"z_done": ["done_t1"], "z_bad": ["bad_t2"], "z_sink": ["done_sink"]},
            hard_floor_by_state={"done_t1": True, "bad_t2": True, "done_sink": True},
            actions_by_state={"done_t1": ["regress", "keep"], "bad_t2": ["idle"], "done_sink": ["idle"]},
            transitions={
                ("done_t1", "regress"): ["bad_t2"],
                ("done_t1", "keep"): ["done_sink"],
                ("bad_t2", "idle"): ["bad_t2"],
                ("done_sink", "idle"): ["done_sink"],
            },
            clock_by_state={"done_t1": 1, "bad_t2": 2, "done_sink": 2},
            obligations_by_state={
                "done_t1": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
                "bad_t2": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 5, "trigger_time": 0}],
                "done_sink": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
            },
            initial_cells=["z_done"],
            candidate_policy_by_cell={"z_done": "keep", "z_sink": "idle"},
        )
        self.assertEqual(isolated_keep["standing"], "LI")

        # 5. trigger_time missing -> WEI; trigger_time > clock -> FEILI; trigger_time mutation -> FEILI
        missing_tr = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"], "z1": ["s1"]},
            hard_floor_by_state={"s0": True, "s1": True},
            actions_by_state={"s0": ["step"], "s1": ["idle"]},
            transitions={("s0", "step"): ["s1"], ("s1", "idle"): ["s1"]},
            clock_by_state={"s0": 0, "s1": 1},
            obligations_by_state={
                "s0": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2}],
                "s1": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0}],
            },
        )
        self.assertEqual(missing_tr["standing"], "WEI")
        self.assertEqual(missing_tr["status"], "INCOMPLETE_OBLIGATION_RECORD")

        tr_after_clk = sst.compute_persistent_compatibility(
            cells={"z0": ["w0"], "z_done": ["done_t2"]},
            hard_floor_by_state={"w0": True, "done_t2": True},
            actions_by_state={"w0": ["restore"], "done_t2": ["idle"]},
            transitions={("w0", "restore"): ["done_t2"], ("done_t2", "idle"): ["done_t2"]},
            clock_by_state={"w0": 1, "done_t2": 2},
            obligations_by_state={
                "w0": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 5, "trigger_time": 2}],
                "done_t2": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 2}],
            },
        )
        self.assertEqual(tr_after_clk["standing"], "FEILI")
        self.assertEqual(tr_after_clk["h_due_violations"][0]["reason"], "TRIGGER_TIME_AFTER_CLOCK")

        tr_mut = sst.compute_persistent_compatibility(
            cells={"z0": ["w0"], "z_done": ["done_t2"]},
            hard_floor_by_state={"w0": True, "done_t2": True},
            actions_by_state={"w0": ["restore"], "done_t2": ["idle"]},
            transitions={("w0", "restore"): ["done_t2"], ("done_t2", "idle"): ["done_t2"]},
            clock_by_state={"w0": 1, "done_t2": 2},
            obligations_by_state={
                "w0": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 5, "trigger_time": 0}],
                "done_t2": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 1}],
            },
        )
        self.assertEqual(tr_mut["standing"], "FEILI")
        self.assertEqual(tr_mut["deadline_reset_violations"][0]["reason"], "TRIGGER_TIME_MUTATION_VIOLATION")

        # Valid boundary discharged_at == deadline == clk_t (clk_s=1 < 2 <= 2 <= 2) -> LI;
        # stale discharged_at <= clk_s -> FEILI
        valid_d_at = sst.compute_persistent_compatibility(
            cells={"z0": ["w1"], "z_done": ["done_t2"]},
            hard_floor_by_state={"w1": True, "done_t2": True},
            actions_by_state={"w1": ["restore"], "done_t2": ["idle"]},
            transitions={("w1", "restore"): ["done_t2"], ("done_t2", "idle"): ["done_t2"]},
            clock_by_state={"w1": 1, "done_t2": 2},
            obligations_by_state={
                "w1": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2, "trigger_time": 0}],
                "done_t2": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0, "discharged_at": 2}],
            },
        )
        self.assertEqual(valid_d_at["standing"], "LI")

        stale_d_at = sst.compute_persistent_compatibility(
            cells={"z0": ["w1"], "z_done": ["done_t2"]},
            hard_floor_by_state={"w1": True, "done_t2": True},
            actions_by_state={"w1": ["restore"], "done_t2": ["idle"]},
            transitions={("w1", "restore"): ["done_t2"], ("done_t2", "idle"): ["done_t2"]},
            clock_by_state={"w1": 1, "done_t2": 2},
            obligations_by_state={
                "w1": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2, "trigger_time": 0}],
                "done_t2": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0, "discharged_at": 1}],
            },
        )
        self.assertEqual(stale_d_at["standing"], "FEILI")
        self.assertEqual(stale_d_at["deadline_reset_violations"][0]["reason"], "LATE_OR_INCONSISTENT_DISCHARGE")

        # Additional edge cases: trigger_time=None -> WEI, trigger_time mutation on wait & discharged steps,
        # discharged_at < trigger_time, non-self-loop discharged constant clock, discharged deadline mutation,
        # and empty-outstanding_s state stepping to state missing clock -> WEI.
        none_tr = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"], "z1": ["s1"]},
            hard_floor_by_state={"s0": True, "s1": True},
            actions_by_state={"s0": ["step"], "s1": ["idle"]},
            transitions={("s0", "step"): ["s1"], ("s1", "idle"): ["s1"]},
            clock_by_state={"s0": 0, "s1": 1},
            obligations_by_state={
                "s0": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2, "trigger_time": None}],  # type: ignore[dict-item]
                "s1": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0}],
            },
        )
        self.assertEqual(none_tr["standing"], "WEI")
        self.assertEqual(none_tr["status"], "INCOMPLETE_OBLIGATION_RECORD")

        tr_mut_wait = sst.compute_persistent_compatibility(
            cells={"z0": ["w0"], "z1": ["w1"], "z_done": ["done_t2"]},
            hard_floor_by_state={"w0": True, "w1": True, "done_t2": True},
            actions_by_state={"w0": ["wait"], "w1": ["restore"], "done_t2": ["idle"]},
            transitions={("w0", "wait"): ["w1"], ("w1", "restore"): ["done_t2"], ("done_t2", "idle"): ["done_t2"]},
            clock_by_state={"w0": 0, "w1": 1, "done_t2": 2},
            obligations_by_state={
                "w0": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 5, "trigger_time": 0}],
                "w1": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 5, "trigger_time": 1}],
                "done_t2": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 1}],
            },
        )
        self.assertEqual(tr_mut_wait["standing"], "FEILI")
        self.assertEqual(tr_mut_wait["deadline_reset_violations"][0]["reason"], "TRIGGER_TIME_MUTATION_VIOLATION")

        tr_mut_discharged = sst.compute_persistent_compatibility(
            cells={"z1": ["d1"], "z2": ["d2"]},
            hard_floor_by_state={"d1": True, "d2": True},
            actions_by_state={"d1": ["step"], "d2": ["idle"]},
            transitions={("d1", "step"): ["d2"], ("d2", "idle"): ["d2"]},
            clock_by_state={"d1": 1, "d2": 2},
            obligations_by_state={
                "d1": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
                "d2": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 1}],
            },
        )
        self.assertEqual(tr_mut_discharged["standing"], "FEILI")
        self.assertEqual(tr_mut_discharged["deadline_reset_violations"][0]["reason"], "TRIGGER_TIME_MUTATION_VIOLATION")

        d_at_before_tr = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"]},
            hard_floor_by_state={"s0": True},
            actions_by_state={"s0": ["idle"]},
            transitions={("s0", "idle"): ["s0"]},
            clock_by_state={"s0": 2},
            obligations_by_state={
                "s0": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 3, "trigger_time": 1, "discharged_at": 0}]
            },
        )
        self.assertEqual(d_at_before_tr["standing"], "FEILI")
        self.assertEqual(d_at_before_tr["h_due_violations"][0]["reason"], "LATE_OR_INCONSISTENT_DISCHARGE")

        discharged_non_self_stalled = sst.compute_persistent_compatibility(
            cells={"z1": ["d1"], "z2": ["d2"]},
            hard_floor_by_state={"d1": True, "d2": True},
            actions_by_state={"d1": ["step"], "d2": ["idle"]},
            transitions={("d1", "step"): ["d2"], ("d2", "idle"): ["d2"]},
            clock_by_state={"d1": 1, "d2": 1},
            obligations_by_state={
                "d1": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
                "d2": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
            },
        )
        self.assertEqual(discharged_non_self_stalled["standing"], "FEILI")
        self.assertEqual(discharged_non_self_stalled["deadline_reset_violations"][0]["reason"], "STALLED_CLOCK_AFTER_DISCHARGE")

        discharged_dl_mut = sst.compute_persistent_compatibility(
            cells={"z1": ["d1"], "z2": ["d2"]},
            hard_floor_by_state={"d1": True, "d2": True},
            actions_by_state={"d1": ["step"], "d2": ["idle"]},
            transitions={("d1", "step"): ["d2"], ("d2", "idle"): ["d2"]},
            clock_by_state={"d1": 1, "d2": 2},
            obligations_by_state={
                "d1": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0}],
                "d2": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
            },
        )
        self.assertEqual(discharged_dl_mut["standing"], "FEILI")
        self.assertEqual(discharged_dl_mut["deadline_reset_violations"][0]["reason"], "UNDISCHARGE_OR_REGRESSION_VIOLATION")

        missing_nxt_clk = sst.compute_persistent_compatibility(
            cells={"z1": ["d1"], "z2": ["d2"]},
            hard_floor_by_state={"d1": True, "d2": True},
            actions_by_state={"d1": ["step"], "d2": ["idle"]},
            transitions={("d1", "step"): ["d2"], ("d2", "idle"): ["d2"]},
            clock_by_state={"d1": 1},
            obligations_by_state={
                "d1": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0}],
                "d2": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0}],
            },
        )
        self.assertEqual(missing_nxt_clk["standing"], "WEI")
        self.assertEqual(missing_nxt_clk["status"], "INCOMPLETE_CLOCK_FOR_OBLIGATIONS")

    def test_h_b_due_verifier_regression_edge_cases(self) -> None:
        # 1. Unreachable/avoided expired state must NOT fail a valid candidate policy
        avoid_expired = sst.compute_persistent_compatibility(
            cells={"z0": ["w0"], "z_exp": ["expired"], "z_done": ["done_t1"]},
            hard_floor_by_state={"w0": True, "expired": True, "done_t1": True},
            actions_by_state={"w0": ["wait", "restore"], "expired": ["idle"], "done_t1": ["idle"]},
            transitions={
                ("w0", "wait"): ["expired"],
                ("w0", "restore"): ["done_t1"],
                ("expired", "idle"): ["expired"],
                ("done_t1", "idle"): ["done_t1"],
            },
            clock_by_state={"w0": 0, "expired": 2, "done_t1": 1},
            obligations_by_state={
                "w0": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2, "trigger_time": 0}],
                "expired": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2, "trigger_time": 0}],
                "done_t1": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0}],
            },
            initial_cells=(c for c in ["z0"]),  # also tests generator/iterator initial_cells!
            candidate_policy_by_cell={"z0": "restore", "z_done": "idle"},
        )
        self.assertEqual(avoid_expired["standing"], "LI")
        self.assertEqual(avoid_expired["target_cells"], ["z0"])
        self.assertEqual(len(avoid_expired["h_due_violations"]), 1)
        self.assertEqual(avoid_expired["h_due_violations"][0]["state"], "expired")

        # 2. discharged=False with non-None discharged_at must fail FEILI
        undischarged_with_d_at = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"]},
            hard_floor_by_state={"s0": True},
            actions_by_state={"s0": ["idle"]},
            transitions={("s0", "idle"): ["s0"]},
            clock_by_state={"s0": 0},
            obligations_by_state={
                "s0": [
                    {
                        "bearer": "b",
                        "discharged": False,
                        "outstanding": True,
                        "deadline": 2,
                        "trigger_time": 0,
                        "discharged_at": 999,
                    }
                ]
            },
        )
        self.assertEqual(undischarged_with_d_at["standing"], "FEILI")
        self.assertEqual(
            undischarged_with_d_at["h_due_violations"][0]["reason"],
            "LATE_OR_INCONSISTENT_DISCHARGE",
        )

        # 3. Mutating or silently dropping discharged_at across discharged -> discharged must fail FEILI
        d_at_mutated = sst.compute_persistent_compatibility(
            cells={"z1": ["d1"], "z2": ["d2"]},
            hard_floor_by_state={"d1": True, "d2": True},
            actions_by_state={"d1": ["step"], "d2": ["idle"]},
            transitions={("d1", "step"): ["d2"], ("d2", "idle"): ["d2"]},
            clock_by_state={"d1": 1, "d2": 2},
            obligations_by_state={
                "d1": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0, "discharged_at": 1}],
                "d2": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0, "discharged_at": 2}],
            },
        )
        self.assertEqual(d_at_mutated["standing"], "FEILI")
        self.assertEqual(
            d_at_mutated["deadline_reset_violations"][0]["reason"],
            "DISCHARGED_AT_MUTATION_VIOLATION",
        )

        d_at_dropped = sst.compute_persistent_compatibility(
            cells={"z1": ["d1"], "z2": ["d2"]},
            hard_floor_by_state={"d1": True, "d2": True},
            actions_by_state={"d1": ["step"], "d2": ["idle"]},
            transitions={("d1", "step"): ["d2"], ("d2", "idle"): ["d2"]},
            clock_by_state={"d1": 1, "d2": 2},
            obligations_by_state={
                "d1": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0, "discharged_at": 1}],
                "d2": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
            },
        )
        self.assertEqual(d_at_dropped["standing"], "FEILI")
        self.assertEqual(
            d_at_dropped["deadline_reset_violations"][0]["reason"],
            "DISCHARGED_AT_MUTATION_VIOLATION",
        )

        # 4. Self-loop exception must require state-absorbing sink (all actions self-loop),
        #    rejecting both multi-action non-sinks and mixed-successor [st, other].
        multi_action_non_sink = sst.compute_persistent_compatibility(
            cells={"z1": ["d1"], "z2": ["d2"]},
            hard_floor_by_state={"d1": True, "d2": True},
            actions_by_state={"d1": ["idle", "advance"], "d2": ["idle"]},
            transitions={
                ("d1", "idle"): ["d1"],
                ("d1", "advance"): ["d2"],
                ("d2", "idle"): ["d2"],
            },
            clock_by_state={"d1": 1, "d2": 2},
            obligations_by_state={
                "d1": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
                "d2": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
            },
        )
        self.assertEqual(multi_action_non_sink["standing"], "FEILI")
        self.assertEqual(
            multi_action_non_sink["deadline_reset_violations"][0]["reason"],
            "STALLED_CLOCK_AFTER_DISCHARGE",
        )

        mixed_succ_non_sink = sst.compute_persistent_compatibility(
            cells={"z1": ["d1"], "z2": ["d2"]},
            hard_floor_by_state={"d1": True, "d2": True},
            actions_by_state={"d1": ["step"], "d2": ["idle"]},
            transitions={
                ("d1", "step"): ["d1", "d2"],
                ("d2", "idle"): ["d2"],
            },
            clock_by_state={"d1": 1, "d2": 2},
            obligations_by_state={
                "d1": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
                "d2": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
            },
        )
        self.assertEqual(mixed_succ_non_sink["standing"], "FEILI")
        self.assertEqual(
            mixed_succ_non_sink["deadline_reset_violations"][0]["reason"],
            "STALLED_CLOCK_AFTER_DISCHARGE",
        )

        # 5. Obligation identity distinguishes types (1 vs "1", True vs "True", bearer 7 vs "7")
        #    and rejects empty string id="" as WEI.
        distinct_types = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"]},
            hard_floor_by_state={"s0": True},
            actions_by_state={"s0": ["idle"]},
            transitions={("s0", "idle"): ["s0"]},
            clock_by_state={"s0": 1},
            obligations_by_state={
                "s0": [
                    {"id": 1, "bearer": "b", "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0},
                    {"id": "1", "bearer": "b", "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0},
                    {"id": True, "bearer": "b", "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0},
                    {"id": "True", "bearer": "b", "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0},
                    {"bearer": 7, "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0},
                    {"bearer": "7", "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0},
                ]
            },
        )
        self.assertEqual(distinct_types["standing"], "LI")

        empty_id = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"]},
            hard_floor_by_state={"s0": True},
            actions_by_state={"s0": ["idle"]},
            transitions={("s0", "idle"): ["s0"]},
            clock_by_state={"s0": 0},
            obligations_by_state={
                "s0": [{"id": "", "bearer": "b", "discharged": False, "outstanding": True, "deadline": 2, "trigger_time": 0}]
            },
        )
        self.assertEqual(empty_id["standing"], "WEI")
        self.assertEqual(empty_id["status"], "INCOMPLETE_OBLIGATION_RECORD")

        # 6. Conflict + missing trigger_time or later incomplete record must NOT mask contradiction (FEILI > WEI),
        #    and top-level evaluate_shengsheng_boundary(..., allow_discharged_sink_self_loop=False) forwards cleanly.
        conflict_missing_tr = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"]},
            hard_floor_by_state={"s0": True},
            actions_by_state={"s0": ["idle"]},
            transitions={("s0", "idle"): ["s0"]},
            clock_by_state={"s0": 1},
            obligations_by_state={
                "s0": [{"bearer": "b", "discharged": True, "outstanding": True, "deadline": 2}]
            },
        )
        self.assertEqual(conflict_missing_tr["standing"], "FEILI")
        self.assertEqual(
            conflict_missing_tr["h_due_violations"][0]["reason"],
            "DISCHARGED_AND_OUTSTANDING_CONFLICT",
        )

        conflict_plus_later_incomplete = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"], "z1": ["s1"]},
            hard_floor_by_state={"s0": True, "s1": True},
            actions_by_state={"s0": ["step"], "s1": ["idle"]},
            transitions={("s0", "step"): ["s1"], ("s1", "idle"): ["s1"]},
            clock_by_state={"s0": 0, "s1": 1},
            obligations_by_state={
                "s0": [{"bearer": "b", "discharged": True, "outstanding": True, "deadline": 2, "trigger_time": 0}],
                "s1": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2}],
            },
        )
        self.assertEqual(conflict_plus_later_incomplete["standing"], "FEILI")
        self.assertEqual(len(conflict_plus_later_incomplete["h_due_violations"]), 1)

        top_level_forward = sst.evaluate_shengsheng_boundary(
            {
                "claim": "Top-level allow_discharged_sink_self_loop=False forwarding",
                "allow_discharged_sink_self_loop": False,
                "compatibility_spec": {
                    "cells": {"z0": ["w0"], "z_done": ["done"]},
                    "hard_floor_by_state": {"w0": True, "done": True},
                    "actions_by_state": {"w0": ["restore"], "done": ["idle"]},
                    "transitions": {("w0", "restore"): ["done"], ("done", "idle"): ["done"]},
                    "clock_by_state": {"w0": 0, "done": 1},
                    "obligations_by_state": {
                        "w0": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2, "trigger_time": 0}],
                        "done": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0}],
                    },
                },
            },
            repo_root=REPO_ROOT,
        )
        self.assertEqual(top_level_forward["standing"], "FEILI")
        self.assertEqual(
            top_level_forward["persistent_compatibility"]["deadline_reset_violations"][0]["reason"],
            "STALLED_CLOCK_AFTER_DISCHARGE",
        )

        # Round-2 Astra regressions:
        # (a) Reachable contradiction s0 -> s1 (conflict) -> s2 (missing trigger_time) under candidate policy -> FEILI
        cand_reach_conflict_plus_inc = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"], "z1": ["s1"], "z2": ["s2"]},
            hard_floor_by_state={"s0": True, "s1": True, "s2": True},
            actions_by_state={"s0": ["go"], "s1": ["next"], "s2": ["idle"]},
            transitions={("s0", "go"): ["s1"], ("s1", "next"): ["s2"], ("s2", "idle"): ["s2"]},
            clock_by_state={"s0": 0, "s1": 1, "s2": 2},
            obligations_by_state={
                "s0": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 5, "trigger_time": 0}],
                "s1": [{"bearer": "b", "discharged": True, "outstanding": True, "deadline": 5, "trigger_time": 0}],
                "s2": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5}],
            },
            initial_cells=["z0"],
            candidate_policy_by_cell={"z0": "go", "z1": "next", "z2": "idle"},
        )
        self.assertEqual(cand_reach_conflict_plus_inc["standing"], "FEILI")
        self.assertEqual(
            cand_reach_conflict_plus_inc["h_due_violations"][0]["reason"],
            "DISCHARGED_AND_OUTSTANDING_CONFLICT",
        )

        # (b) Newly introduced discharged_at on discharged -> discharged step (None -> 2) -> FEILI
        d_at_introduced = sst.compute_persistent_compatibility(
            cells={"z1": ["d1"], "z2": ["d2"]},
            hard_floor_by_state={"d1": True, "d2": True},
            actions_by_state={"d1": ["step"], "d2": ["idle"]},
            transitions={("d1", "step"): ["d2"], ("d2", "idle"): ["d2"]},
            clock_by_state={"d1": 1, "d2": 2},
            obligations_by_state={
                "d1": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
                "d2": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0, "discharged_at": 2}],
            },
        )
        self.assertEqual(d_at_introduced["standing"], "FEILI")
        self.assertEqual(
            d_at_introduced["deadline_reset_violations"][0]["reason"],
            "DISCHARGED_AT_MUTATION_VIOLATION",
        )

        # (c) discharged=False with discharged_at=0 and missing trigger_time -> FEILI (not masked as WEI)
        undischarged_d_at_missing_tr = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"]},
            hard_floor_by_state={"s0": True},
            actions_by_state={"s0": ["idle"]},
            transitions={("s0", "idle"): ["s0"]},
            clock_by_state={"s0": 0},
            obligations_by_state={
                "s0": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2, "discharged_at": 0}]
            },
        )
        self.assertEqual(undischarged_d_at_missing_tr["standing"], "FEILI")
        self.assertEqual(
            undischarged_d_at_missing_tr["h_due_violations"][0]["reason"],
            "LATE_OR_INCONSISTENT_DISCHARGE",
        )

        # (d) Post-Phase-2 early WEI return preserves discharged_sink_self_loops
        early_wei_with_sink = sst.compute_persistent_compatibility(
            cells={"z0": ["w0"], "z_done": ["done"]},
            hard_floor_by_state={"w0": True, "done": True},
            actions_by_state={"w0": ["restore"], "done": ["idle"]},
            transitions={("w0", "restore"): ["done"], ("done", "idle"): ["done"]},
            clock_by_state={"w0": 0, "done": 1},
            obligations_by_state={
                "w0": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2, "trigger_time": 0}],
                "done": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0}],
            },
            required_rights_by_cell={"z_missing": ["idle"]},
        )
        self.assertEqual(early_wei_with_sink["standing"], "WEI")
        self.assertEqual(len(early_wei_with_sink["discharged_sink_self_loops"]), 1)

        # Round-3 Astra regressions:
        # (1a) Missing clock on s1 must NOT mask contradiction on s0
        missing_clk_after_conflict = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"], "z1": ["s1"]},
            hard_floor_by_state={"s0": True, "s1": True},
            actions_by_state={"s0": ["step"], "s1": ["idle"]},
            transitions={("s0", "step"): ["s1"], ("s1", "idle"): ["s1"]},
            clock_by_state={"s0": 0},
            obligations_by_state={
                "s0": [{"bearer": "b", "discharged": True, "outstanding": True, "deadline": 2, "trigger_time": 0}],
                "s1": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0}],
            },
        )
        self.assertEqual(missing_clk_after_conflict["standing"], "FEILI")
        self.assertEqual(
            missing_clk_after_conflict["h_due_violations"][0]["reason"],
            "DISCHARGED_AND_OUTSTANDING_CONFLICT",
        )

        # (1b) Post-Phase-2 unmapped required_rights must NOT mask established FEILI
        rights_wei_after_conflict = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"]},
            hard_floor_by_state={"s0": True},
            actions_by_state={"s0": ["idle"]},
            transitions={("s0", "idle"): ["s0"]},
            clock_by_state={"s0": 1},
            obligations_by_state={
                "s0": [{"bearer": "b", "discharged": True, "outstanding": True, "deadline": 2, "trigger_time": 0}],
            },
            required_rights_by_cell={"z_missing": ["idle"]},
        )
        self.assertEqual(rights_wei_after_conflict["standing"], "FEILI")
        self.assertEqual(
            rights_wei_after_conflict["h_due_violations"][0]["reason"],
            "DISCHARGED_AND_OUTSTANDING_CONFLICT",
        )

        # (2) Disabled candidate action must NOT be masked by incomplete obligation or duplicate ID
        disabled_cand_vs_inc = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"], "z1": ["s1"]},
            hard_floor_by_state={"s0": True, "s1": True},
            actions_by_state={"s0": ["go"], "s1": ["idle"]},
            transitions={("s0", "go"): ["s1"], ("s1", "idle"): ["s1"]},
            clock_by_state={"s0": 0, "s1": 1},
            obligations_by_state={
                "s0": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2, "trigger_time": 0}],
                "s1": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2}],
            },
            initial_cells=["z0"],
            candidate_policy_by_cell={"z0": "nonexistent_act", "z1": "idle"},
        )
        self.assertEqual(disabled_cand_vs_inc["standing"], "FEILI")
        self.assertEqual(disabled_cand_vs_inc["status"], "CANDIDATE_POLICY_VIOLATION")

        disabled_cand_vs_dup = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"], "z1": ["s1"]},
            hard_floor_by_state={"s0": True, "s1": True},
            actions_by_state={"s0": ["go"], "s1": ["idle"]},
            transitions={("s0", "go"): ["s1"], ("s1", "idle"): ["s1"]},
            clock_by_state={"s0": 0, "s1": 1},
            obligations_by_state={
                "s0": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2, "trigger_time": 0}],
                "s1": [
                    {"id": "x", "bearer": "b", "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0},
                    {"id": "x", "bearer": "b", "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0},
                ],
            },
            initial_cells=["z0"],
            candidate_policy_by_cell={"z0": "nonexistent_act", "z1": "idle"},
        )
        self.assertEqual(disabled_cand_vs_dup["standing"], "FEILI")
        self.assertEqual(disabled_cand_vs_dup["status"], "CANDIDATE_POLICY_VIOLATION")

        # (3) trigger_time > clock with missing deadline=None must NOT be masked as WEI
        tr_after_clk_missing_dl = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"]},
            hard_floor_by_state={"s0": True},
            actions_by_state={"s0": ["idle"]},
            transitions={("s0", "idle"): ["s0"]},
            clock_by_state={"s0": 0},
            obligations_by_state={
                "s0": [{"bearer": "b", "discharged": False, "outstanding": True, "trigger_time": 1, "deadline": None}]  # type: ignore[dict-item]
            },
        )
        self.assertEqual(tr_after_clk_missing_dl["standing"], "FEILI")
        self.assertEqual(
            tr_after_clk_missing_dl["h_due_violations"][0]["reason"],
            "TRIGGER_TIME_AFTER_CLOCK",
        )

        # Round-4 Astra regressions:
        # (1) Missing clock on same state must NOT mask discharged and outstanding
        missing_clk_same_state_conflict = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"]},
            hard_floor_by_state={"s0": True},
            actions_by_state={"s0": ["idle"]},
            transitions={("s0", "idle"): ["s0"]},
            clock_by_state=None,
            obligations_by_state={
                "s0": [{"bearer": "b", "discharged": True, "outstanding": True, "deadline": 2, "trigger_time": 0}]
            },
        )
        self.assertEqual(missing_clk_same_state_conflict["standing"], "FEILI")
        self.assertEqual(
            missing_clk_same_state_conflict["h_due_violations"][0]["reason"],
            "DISCHARGED_AND_OUTSTANDING_CONFLICT",
        )

        # (2) Missing trigger_time must NOT mask expired deadline or discharged_at > clock
        expired_missing_tr = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"]},
            hard_floor_by_state={"s0": True},
            actions_by_state={"s0": ["idle"]},
            transitions={("s0", "idle"): ["s0"]},
            clock_by_state={"s0": 3},
            obligations_by_state={
                "s0": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2}]
            },
        )
        self.assertEqual(expired_missing_tr["standing"], "FEILI")
        self.assertEqual(
            expired_missing_tr["h_due_violations"][0]["reason"],
            "DEADLINE_EXPIRED_OR_UNSATISFIED",
        )

        d_at_gt_clk_missing_dl = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"]},
            hard_floor_by_state={"s0": True},
            actions_by_state={"s0": ["idle"]},
            transitions={("s0", "idle"): ["s0"]},
            clock_by_state={"s0": 1},
            obligations_by_state={
                "s0": [{"bearer": "b", "discharged": True, "outstanding": False, "trigger_time": 0, "discharged_at": 2}]
            },
        )
        self.assertEqual(d_at_gt_clk_missing_dl["standing"], "FEILI")
        self.assertEqual(
            d_at_gt_clk_missing_dl["h_due_violations"][0]["reason"],
            "LATE_OR_INCONSISTENT_DISCHARGE",
        )

        # (3) Unrelated state missing clock must NOT mask reachable 0 -> 2 jump
        unrelated_missing_clk_vs_jump = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"], "z1": ["s1"], "z_other": ["other"]},
            hard_floor_by_state={"s0": True, "s1": True, "other": True},
            actions_by_state={"s0": ["jump"], "s1": ["idle"], "other": ["idle"]},
            transitions={
                ("s0", "jump"): ["s1"],
                ("s1", "idle"): ["s1"],
                ("other", "idle"): ["other"],
            },
            clock_by_state={"s0": 0, "s1": 2},
            obligations_by_state={
                "s0": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 5, "trigger_time": 0}],
                "s1": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
                "other": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
            },
            initial_cells=["z0"],
            candidate_policy_by_cell={"z0": "jump", "z1": "idle"},
        )
        self.assertEqual(unrelated_missing_clk_vs_jump["standing"], "FEILI")
        self.assertEqual(
            unrelated_missing_clk_vs_jump["deadline_reset_violations"][0]["reason"],
            "NON_UNIT_CLOCK_STEP",
        )

        # (4) UNMAPPED_CANDIDATE_POLICY_CELLS must NOT mask reachable FEILI violation
        unmapped_cand_vs_feili = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"]},
            hard_floor_by_state={"s0": True},
            actions_by_state={"s0": ["idle"]},
            transitions={("s0", "idle"): ["s0"]},
            clock_by_state={"s0": 0},
            obligations_by_state={
                "s0": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2, "trigger_time": 0}]
            },
            initial_cells=["z0"],
            candidate_policy_by_cell={"z0": "idle", "z_ghost": "idle"},
        )
        self.assertEqual(unmapped_cand_vs_feili["standing"], "FEILI")
        self.assertEqual(unmapped_cand_vs_feili["status"], "PERPETUAL_WAIT_DEPRIVATION")

        # (5) INCOMPLETE_ORDINARY_ACTIONS must NOT leak global perpetual_wait_edges when candidate avoids it
        inc_ord_isolated = sst.compute_persistent_compatibility(
            cells={"z_wait": ["waiting"], "z_done": ["discharged"]},
            hard_floor_by_state={"waiting": True, "discharged": True},
            actions_by_state={"waiting": ["wait", "restore"], "discharged": ["idle"]},
            ordinary_actions_by_state={"waiting": ["restore"], "discharged": None},  # type: ignore[dict-item]
            transitions={
                ("waiting", "wait"): ["waiting"],
                ("waiting", "restore"): ["discharged"],
                ("discharged", "idle"): ["discharged"],
            },
            clock_by_state={"waiting": 0, "discharged": 1},
            obligations_by_state={
                "waiting": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2, "trigger_time": 0}],
                "discharged": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0}],
            },
            initial_cells=["z_wait"],
            candidate_policy_by_cell={"z_wait": "restore", "z_done": "idle"},
        )
        self.assertEqual(inc_ord_isolated["standing"], "WEI")
        self.assertEqual(inc_ord_isolated["status"], "INCOMPLETE_ORDINARY_ACTIONS")
        self.assertFalse(inc_ord_isolated["perpetual_wait_detected"])

        # Round-5 Astra D1-D5 regressions:
        # D1: Clockless timestamp contradiction (d_at < trigger_time) -> FEILI
        clockless_d_at_lt_tr = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"]},
            hard_floor_by_state={"s0": True},
            actions_by_state={"s0": ["idle"]},
            transitions={("s0", "idle"): ["s0"]},
            clock_by_state=None,
            obligations_by_state={
                "s0": [
                    {
                        "bearer": "b",
                        "discharged": True,
                        "outstanding": False,
                        "trigger_time": 3,
                        "discharged_at": 2,
                        "deadline": 5,
                    }
                ]
            },
        )
        self.assertEqual(clockless_d_at_lt_tr["standing"], "FEILI")
        self.assertEqual(
            clockless_d_at_lt_tr["h_due_violations"][0]["reason"],
            "LATE_OR_INCONSISTENT_DISCHARGE",
        )

        # D2: Missing outstanding with discharged=False and clock >= deadline -> FEILI
        missing_outstanding_expired = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"]},
            hard_floor_by_state={"s0": True},
            actions_by_state={"s0": ["idle"]},
            transitions={("s0", "idle"): ["s0"]},
            clock_by_state={"s0": 2},
            obligations_by_state={
                "s0": [{"bearer": "b", "discharged": False, "deadline": 2, "trigger_time": 0}]
            },
        )
        self.assertEqual(missing_outstanding_expired["standing"], "FEILI")
        self.assertEqual(
            missing_outstanding_expired["h_due_violations"][0]["reason"],
            "DEADLINE_EXPIRED_OR_UNSATISFIED",
        )

        # D3: Phase 2 stalled clock when target lacks obligation map -> PERPETUAL_WAIT_DEPRIVATION
        stalled_into_inc_target = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"], "z1": ["s1"]},
            hard_floor_by_state={"s0": True, "s1": True},
            actions_by_state={"s0": ["wait"], "s1": ["idle"]},
            transitions={("s0", "wait"): ["s1"], ("s1", "idle"): ["s1"]},
            clock_by_state={"s0": 0, "s1": 0},
            obligations_by_state={
                "s0": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2, "trigger_time": 0}],
                "s1": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2}],
            },
        )
        self.assertEqual(stalled_into_inc_target["standing"], "FEILI")
        self.assertEqual(stalled_into_inc_target["status"], "PERPETUAL_WAIT_DEPRIVATION")

        # D4: Reachable hard_floor_by_state=False must NOT be masked by unrelated incomplete obligation
        hard_floor_vs_unrelated_inc = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"], "z_done": ["s_done"], "z_other": ["other"]},
            hard_floor_by_state={"s0": False, "s_done": True, "other": True},
            actions_by_state={"s0": ["restore"], "s_done": ["idle"], "other": ["idle"]},
            transitions={
                ("s0", "restore"): ["s_done"],
                ("s_done", "idle"): ["s_done"],
                ("other", "idle"): ["other"],
            },
            clock_by_state={"s0": 0, "s_done": 1, "other": 0},
            obligations_by_state={
                "s0": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2, "trigger_time": 0}],
                "s_done": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0}],
                "other": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 2}],
            },
            initial_cells=["z0"],
            candidate_policy_by_cell={"z0": "restore", "z_done": "idle"},
        )
        self.assertEqual(hard_floor_vs_unrelated_inc["standing"], "FEILI")
        self.assertEqual(hard_floor_vs_unrelated_inc["status"], "CANDIDATE_POLICY_VIOLATION")

        # D5: UNMAPPED_CANDIDATE_POLICY_CELLS must NOT mask CANDIDATE_EXITS_W_R
        unmapped_cand_vs_exit_wr = sst.compute_persistent_compatibility(
            cells={"z_w": ["sw"], "z_v": ["sv"], "z_bad": ["sb"]},
            hard_floor_by_state={"sw": True, "sv": True, "sb": False},
            actions_by_state={"sw": ["stay", "drop"], "sv": ["stay", "explore"], "sb": ["stay"]},
            transitions={
                ("sw", "stay"): ["sw"],
                ("sw", "drop"): ["sv"],
                ("sv", "stay"): ["sv"],
                ("sv", "explore"): ["sb"],
                ("sb", "stay"): ["sb"],
            },
            required_rights_by_cell={"z_w": ["stay"], "z_v": ["explore"], "z_bad": []},
            initial_cells=["z_w"],
            candidate_policy_by_cell={"z_w": "drop", "z_v": "stay", "z_ghost": "stay"},
        )
        self.assertEqual(unmapped_cand_vs_exit_wr["standing"], "FEILI")
        self.assertEqual(unmapped_cand_vs_exit_wr["status"], "CANDIDATE_POLICY_VIOLATION")

        # Round-6 Astra F1-F4 regressions:
        # F1: Clockless tr_val == d_val with discharged=False -> FEILI
        clockless_tr_eq_dl = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"]},
            hard_floor_by_state={"s0": True},
            actions_by_state={"s0": ["idle"]},
            transitions={("s0", "idle"): ["s0"]},
            clock_by_state=None,
            obligations_by_state={
                "s0": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2, "trigger_time": 2}]
            },
        )
        self.assertEqual(clockless_tr_eq_dl["standing"], "FEILI")
        self.assertEqual(
            clockless_tr_eq_dl["h_due_violations"][0]["reason"],
            "DEADLINE_EXPIRED_OR_UNSATISFIED",
        )

        # F2: allow_discharged_sink_self_loop=False + missing trigger_time self-loop -> FEILI
        strict_loop_missing_tr = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"]},
            hard_floor_by_state={"s0": True},
            actions_by_state={"s0": ["idle"]},
            transitions={("s0", "idle"): ["s0"]},
            clock_by_state={"s0": 0},
            obligations_by_state={
                "s0": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2}]
            },
            allow_discharged_sink_self_loop=False,
        )
        self.assertEqual(strict_loop_missing_tr["standing"], "FEILI")
        self.assertEqual(
            strict_loop_missing_tr["deadline_reset_violations"][0]["reason"],
            "STALLED_CLOCK_AFTER_DISCHARGE",
        )

        # F3: candidate_policy_by_cell=None + hard_floor_by_state=False + incomplete ordinary_actions -> FEILI
        no_cand_hard_floor_vs_ord = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"]},
            hard_floor_by_state={"s0": False},
            actions_by_state={"s0": ["idle"]},
            ordinary_actions_by_state={},
            transitions={("s0", "idle"): ["s0"]},
            initial_cells=["z0"],
        )
        self.assertEqual(no_cand_hard_floor_vs_ord["standing"], "FEILI")
        self.assertEqual(no_cand_hard_floor_vs_ord["status"], "NOT_IN_VIABILITY_KERNEL_V_OBS")

        # F4: Complete obligation A deadline mutation must NOT be masked by incomplete obligation B on target
        partial_ob_a_vs_b = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"], "z1": ["s1"]},
            hard_floor_by_state={"s0": True, "s1": True},
            actions_by_state={"s0": ["step"], "s1": ["idle"]},
            transitions={("s0", "step"): ["s1"], ("s1", "idle"): ["s1"]},
            clock_by_state={"s0": 0, "s1": 1},
            obligations_by_state={
                "s0": [
                    {"id": "A", "bearer": "b", "discharged": False, "outstanding": True, "deadline": 3, "trigger_time": 0},
                    {"id": "B", "bearer": "b", "discharged": False, "outstanding": True, "deadline": 5, "trigger_time": 0},
                ],
                "s1": [
                    {"id": "A", "bearer": "b", "discharged": False, "outstanding": True, "deadline": 5, "trigger_time": 0},
                    {"id": "B", "bearer": "b", "discharged": True, "outstanding": False, "deadline": 5},
                ],
            },
        )
        self.assertEqual(partial_ob_a_vs_b["standing"], "FEILI")
        self.assertEqual(
            partial_ob_a_vs_b["deadline_reset_violations"][0]["reason"],
            "DEADLINE_RESET_VIOLATION",
        )

        # Round-7 Astra regressions:
        # (1) Untargeted hard_floor=False with candidate_policy_by_cell=None must NOT cause spurious FEILI
        #     when another state lacks its clock (returns WEI).
        untargeted_bad_vs_missing_clk = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"], "z_bad": ["bad"]},
            hard_floor_by_state={"s0": True, "bad": False},
            actions_by_state={"s0": ["idle"], "bad": ["idle"]},
            transitions={("s0", "idle"): ["s0"], ("bad", "idle"): ["bad"]},
            clock_by_state={"bad": 0},
            obligations_by_state={
                "s0": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0}],
                "bad": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0}],
            },
            initial_cells=["z0"],
        )
        self.assertEqual(untargeted_bad_vs_missing_clk["standing"], "WEI")
        self.assertEqual(untargeted_bad_vs_missing_clk["status"], "INCOMPLETE_CLOCK_FOR_OBLIGATIONS")

        # (2) Missing discharged=None with outstanding=True and clock >= deadline -> FEILI
        missing_discharged_expired = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"]},
            hard_floor_by_state={"s0": True},
            actions_by_state={"s0": ["idle"]},
            transitions={("s0", "idle"): ["s0"]},
            clock_by_state={"s0": 2},
            obligations_by_state={
                "s0": [{"bearer": "b", "outstanding": True, "deadline": 2, "trigger_time": 0}]
            },
        )
        self.assertEqual(missing_discharged_expired["standing"], "FEILI")
        self.assertEqual(
            missing_discharged_expired["h_due_violations"][0]["reason"],
            "DEADLINE_EXPIRED_OR_UNSATISFIED",
        )

        # (3) Missing endpoint clock must NOT suppress clock-independent transition violations (discharged regression)
        missing_end_clk_regression = sst.compute_persistent_compatibility(
            cells={"z0": ["d0"], "z1": ["r1"]},
            hard_floor_by_state={"d0": True, "r1": True},
            actions_by_state={"d0": ["regress"], "r1": ["idle"]},
            transitions={("d0", "regress"): ["r1"], ("r1", "idle"): ["r1"]},
            clock_by_state={"d0": 1},
            obligations_by_state={
                "d0": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
                "r1": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 5, "trigger_time": 0}],
            },
        )
        self.assertEqual(missing_end_clk_regression["standing"], "FEILI")
        self.assertEqual(
            missing_end_clk_regression["deadline_reset_violations"][0]["reason"],
            "UNDISCHARGE_OR_REGRESSION_VIOLATION",
        )

        # (4) Established V^obs failure s0 -> s1 (hard_floor=False) must NOT be masked by incomplete ordinary_actions
        v_obs_fail_vs_ord = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"], "z1": ["s1"]},
            hard_floor_by_state={"s0": True, "s1": False},
            actions_by_state={"s0": ["go"], "s1": ["idle"]},
            ordinary_actions_by_state={},
            transitions={("s0", "go"): ["s1"], ("s1", "idle"): ["s1"]},
            initial_cells=["z0"],
        )
        self.assertEqual(v_obs_fail_vs_ord["standing"], "FEILI")
        self.assertEqual(v_obs_fail_vs_ord["status"], "NOT_IN_VIABILITY_KERNEL_V_OBS")

        # Round-8 Astra regressions (#1-#4 in #136):
        # 1. can_check_deletion when t is complete even if s has another incomplete obligation
        partial_s_complete_t_deletion = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"], "z1": ["s1"]},
            hard_floor_by_state={"s0": True, "s1": True},
            actions_by_state={"s0": ["step"], "s1": ["idle"]},
            transitions={("s0", "step"): ["s1"], ("s1", "idle"): ["s1"]},
            clock_by_state={"s0": 0, "s1": 1},
            obligations_by_state={
                "s0": [
                    {"id": "A", "bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0},
                    {"id": "B", "bearer": "b", "discharged": False, "outstanding": True, "deadline": 5},
                ],
                "s1": [],
            },
        )
        self.assertEqual(partial_s_complete_t_deletion["standing"], "FEILI")
        self.assertEqual(
            partial_s_complete_t_deletion["deadline_reset_violations"][0]["reason"],
            "SILENT_DISCHARGED_DELETION",
        )

        # 2. UNMAPPED_INITIAL_CELLS post-GFP FEILI precedence
        unmapped_init_vs_v_obs = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"], "z_bad": ["bad"]},
            hard_floor_by_state={"s0": True, "bad": False},
            actions_by_state={"s0": ["go"], "bad": ["idle"]},
            transitions={("s0", "go"): ["bad"], ("bad", "idle"): ["bad"]},
            initial_cells=["z0", "ghost"],
        )
        self.assertEqual(unmapped_init_vs_v_obs["standing"], "FEILI")
        self.assertEqual(unmapped_init_vs_v_obs["status"], "NOT_IN_VIABILITY_KERNEL_V_OBS")

        # 3. Clockless discharge transition with discharged_at <= trigger_time -> FEILI
        clockless_d_at_le_tr = sst.compute_persistent_compatibility(
            cells={"z0": ["w0"], "z1": ["done"]},
            hard_floor_by_state={"w0": True, "done": True},
            actions_by_state={"w0": ["restore"], "done": ["idle"]},
            transitions={("w0", "restore"): ["done"], ("done", "idle"): ["done"]},
            clock_by_state=None,
            obligations_by_state={
                "w0": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 5, "trigger_time": 1}],
                "done": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 1, "discharged_at": 1}],
            },
        )
        self.assertEqual(clockless_d_at_le_tr["standing"], "FEILI")
        self.assertEqual(
            clockless_d_at_le_tr["deadline_reset_violations"][0]["reason"],
            "LATE_OR_INCONSISTENT_DISCHARGE",
        )

        # 4. discharged=None, outstanding=True, discharged_at=1 -> FEILI
        missing_discharged_with_d_at = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"]},
            hard_floor_by_state={"s0": True},
            actions_by_state={"s0": ["idle"]},
            transitions={("s0", "idle"): ["s0"]},
            clock_by_state={"s0": 2},
            obligations_by_state={
                "s0": [{"bearer": "b", "outstanding": True, "deadline": 5, "trigger_time": 0, "discharged_at": 1}]
            },
        )
        self.assertEqual(missing_discharged_with_d_at["standing"], "FEILI")
        self.assertEqual(
            missing_discharged_with_d_at["h_due_violations"][0]["reason"],
            "LATE_OR_INCONSISTENT_DISCHARGE",
        )

        # Round-9 Astra regressions (#1-#5 in #140):
        # 1. discharged_at > clk_s + 1 when clock_t is missing -> FEILI
        d_at_gt_clk_s_plus_1 = sst.compute_persistent_compatibility(
            cells={"z0": ["w0"], "z1": ["done"]},
            hard_floor_by_state={"w0": True, "done": True},
            actions_by_state={"w0": ["restore"], "done": ["idle"]},
            transitions={("w0", "restore"): ["done"], ("done", "idle"): ["done"]},
            clock_by_state={"w0": 0},
            obligations_by_state={
                "w0": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 5, "trigger_time": 0}],
                "done": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0, "discharged_at": 2}],
            },
        )
        self.assertEqual(d_at_gt_clk_s_plus_1["standing"], "FEILI")
        self.assertEqual(
            d_at_gt_clk_s_plus_1["deadline_reset_violations"][0]["reason"],
            "LATE_OR_INCONSISTENT_DISCHARGE",
        )

        # 2. Partially incomplete target obligation still checked for dischargedStable regression
        partial_t_regression = sst.compute_persistent_compatibility(
            cells={"z0": ["d0"], "z1": ["r1"]},
            hard_floor_by_state={"d0": True, "r1": True},
            actions_by_state={"d0": ["step"], "r1": ["idle"]},
            transitions={("d0", "step"): ["r1"], ("r1", "idle"): ["r1"]},
            clock_by_state={"d0": 1, "r1": 2},
            obligations_by_state={
                "d0": [{"id": "A", "bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
                "r1": [{"id": "A", "bearer": "b", "discharged": False, "outstanding": True, "deadline": 5}],
            },
        )
        self.assertEqual(partial_t_regression["standing"], "FEILI")
        self.assertEqual(
            partial_t_regression["deadline_reset_violations"][0]["reason"],
            "UNDISCHARGE_OR_REGRESSION_VIOLATION",
        )

        # 3. V^obs failure precedes unmapped/incomplete required_rights WEI
        v_obs_fail_vs_rights = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"], "z_bad": ["bad"]},
            hard_floor_by_state={"s0": True, "bad": False},
            actions_by_state={"s0": ["go"], "bad": ["idle"]},
            transitions={("s0", "go"): ["bad"], ("bad", "idle"): ["bad"]},
            required_rights_by_cell={"z_ghost": ["go"]},
            initial_cells=["z0"],
        )
        self.assertEqual(v_obs_fail_vs_rights["standing"], "FEILI")
        self.assertEqual(v_obs_fail_vs_rights["status"], "NOT_IN_VIABILITY_KERNEL_V_OBS")

        # 4. Clockless self-loop under strict mode (allow_discharged_sink_self_loop=False) -> FEILI
        clockless_strict_self_loop = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"]},
            hard_floor_by_state={"s0": True},
            actions_by_state={"s0": ["idle"]},
            transitions={("s0", "idle"): ["s0"]},
            clock_by_state=None,
            obligations_by_state={
                "s0": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0}]
            },
            allow_discharged_sink_self_loop=False,
        )
        self.assertEqual(clockless_strict_self_loop["standing"], "FEILI")
        self.assertEqual(
            clockless_strict_self_loop["deadline_reset_violations"][0]["reason"],
            "STALLED_CLOCK_AFTER_DISCHARGE",
        )

        # 5. _established_feili_after_gfp preserves computed v_obs_cells & w_r_cells when ordinary_actions incomplete
        ord_wei_with_v_w_cells = sst.compute_persistent_compatibility(
            cells={"z_ok": ["ok"], "z_bad": ["bad"]},
            hard_floor_by_state={"ok": True, "bad": False},
            actions_by_state={"ok": ["stay", "bad_act"], "bad": ["stay"]},
            ordinary_actions_by_state={"ok": ["stay"], "bad": None},  # type: ignore[dict-item]
            transitions={
                ("ok", "stay"): ["ok"],
                ("ok", "bad_act"): ["bad"],
                ("bad", "stay"): ["bad"],
            },
            initial_cells=["z_ok"],
            candidate_policy_by_cell={"z_ok": "bad_act", "z_bad": "stay"},
        )
        self.assertEqual(ord_wei_with_v_w_cells["standing"], "FEILI")
        self.assertEqual(ord_wei_with_v_w_cells["status"], "CANDIDATE_POLICY_VIOLATION")
        self.assertEqual(ord_wei_with_v_w_cells["v_obs_cells"], ["z_ok"])
        self.assertEqual(ord_wei_with_v_w_cells["w_r_cells"], ["z_ok"])

        # Round-10 Astra regressions (#1-#6 in #144):
        # 1. Missing source discharged (None) with outstanding=True still enforces deadline immutability -> FEILI
        missing_src_discharged_dl = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"], "z1": ["s1"]},
            hard_floor_by_state={"s0": True, "s1": True},
            actions_by_state={"s0": ["step"], "s1": ["idle"]},
            transitions={("s0", "step"): ["s1"], ("s1", "idle"): ["s1"]},
            clock_by_state={"s0": 0, "s1": 1},
            obligations_by_state={
                "s0": [{"bearer": "b", "outstanding": True, "deadline": 2, "trigger_time": 0}],
                "s1": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 3, "trigger_time": 0}],
            },
        )
        self.assertEqual(missing_src_discharged_dl["standing"], "FEILI")
        self.assertEqual(
            missing_src_discharged_dl["deadline_reset_violations"][0]["reason"],
            "LATE_OR_INCONSISTENT_DISCHARGE",
        )

        # 2. V^obs failure on z0 -> z_bad precedes unrelated sink missing clock WEI
        v_obs_fail_vs_unrelated_clk = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"], "z_bad": ["bad"], "z_other": ["other"]},
            hard_floor_by_state={"s0": True, "bad": False, "other": True},
            actions_by_state={"s0": ["go"], "bad": ["idle"], "other": ["idle"]},
            transitions={("s0", "go"): ["bad"], ("bad", "idle"): ["bad"], ("other", "idle"): ["other"]},
            clock_by_state={"s0": 0, "bad": 1},
            obligations_by_state={
                "s0": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0}],
                "bad": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0}],
                "other": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 2, "trigger_time": 0}],
            },
            initial_cells=["z0"],
        )
        self.assertEqual(v_obs_fail_vs_unrelated_clk["standing"], "FEILI")
        self.assertEqual(v_obs_fail_vs_unrelated_clk["status"], "NOT_IN_VIABILITY_KERNEL_V_OBS")

        # 3. Missing clk_s with clk_t=2 and discharged_at=1 -> LATE_OR_INCONSISTENT_DISCHARGE (d_at < clk_t)
        d_at_lt_clk_t_missing_clk_s = sst.compute_persistent_compatibility(
            cells={"z0": ["w0"], "z1": ["done"]},
            hard_floor_by_state={"w0": True, "done": True},
            actions_by_state={"w0": ["restore"], "done": ["idle"]},
            transitions={("w0", "restore"): ["done"], ("done", "idle"): ["done"]},
            clock_by_state={"done": 2},
            obligations_by_state={
                "w0": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 5, "trigger_time": 0}],
                "done": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0, "discharged_at": 1}],
            },
        )
        self.assertEqual(d_at_lt_clk_t_missing_clk_s["standing"], "FEILI")
        self.assertEqual(
            d_at_lt_clk_t_missing_clk_s["deadline_reset_violations"][0]["reason"],
            "LATE_OR_INCONSISTENT_DISCHARGE",
        )

        # 4. Deletion of A on t caught even when B on t is uniquely keyed without trigger_time
        deletion_with_partial_b_on_t = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"], "z1": ["s1"]},
            hard_floor_by_state={"s0": True, "s1": True},
            actions_by_state={"s0": ["step"], "s1": ["idle"]},
            transitions={("s0", "step"): ["s1"], ("s1", "idle"): ["s1"]},
            clock_by_state={"s0": 0, "s1": 1},
            obligations_by_state={
                "s0": [
                    {"id": "A", "bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0},
                    {"id": "B", "bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0},
                ],
                "s1": [
                    {"id": "B", "bearer": "b", "discharged": True, "outstanding": False, "deadline": 5},
                ],
            },
        )
        self.assertEqual(deletion_with_partial_b_on_t["standing"], "FEILI")
        self.assertEqual(
            deletion_with_partial_b_on_t["deadline_reset_violations"][0]["reason"],
            "SILENT_DISCHARGED_DELETION",
        )

        # 5. Clockless non-absorbing self-loop with allow_discharged_sink_self_loop=True -> FEILI
        clockless_non_absorbing_self = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"], "z1": ["s1"]},
            hard_floor_by_state={"s0": True, "s1": True},
            actions_by_state={"s0": ["idle", "advance"], "s1": ["idle"]},
            transitions={("s0", "idle"): ["s0"], ("s0", "advance"): ["s1"], ("s1", "idle"): ["s1"]},
            clock_by_state=None,
            obligations_by_state={
                "s0": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
                "s1": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
            },
        )
        self.assertEqual(clockless_non_absorbing_self["standing"], "FEILI")
        self.assertEqual(
            clockless_non_absorbing_self["deadline_reset_violations"][0]["reason"],
            "STALLED_CLOCK_AFTER_DISCHARGE",
        )

        # 6. _established_feili_with_v_obs populates v_obs_minus_w_r when W_R computed & ordinary_actions incomplete
        ord_wei_with_v_minus_w = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"], "z_bad": ["bad"]},
            hard_floor_by_state={"s0": True, "bad": False},
            actions_by_state={"s0": ["stay", "risky"], "bad": ["stay"]},
            ordinary_actions_by_state={"s0": ["stay"], "bad": None},  # type: ignore[dict-item]
            required_rights_by_cell={"z0": ["risky"], "z_bad": []},
            transitions={("s0", "stay"): ["s0"], ("s0", "risky"): ["bad"], ("bad", "stay"): ["bad"]},
            initial_cells=["z0"],
            candidate_policy_by_cell={"z0": "risky", "z_bad": "stay"},
        )
        self.assertEqual(ord_wei_with_v_minus_w["standing"], "FEILI")
        self.assertEqual(ord_wei_with_v_minus_w["v_obs_cells"], ["z0"])
        self.assertEqual(ord_wei_with_v_minus_w["w_r_cells"], [])
        self.assertEqual(ord_wei_with_v_minus_w["v_obs_minus_w_r"], ["z0"])

        # 7. V^obs is monotone under incomplete model (FEILI precedes WEI), whereas CANDIDATE_EXITS_W_R is not:
        # missing clock on s_sink must return WEI rather than premature CANDIDATE_EXITS_W_R!
        cand_exits_wr_with_missing_sink_clk = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"], "z_sink": ["s_sink"], "z_vonly": ["v0"], "z_other": ["other"]},
            hard_floor_by_state={"s0": True, "s_sink": True, "v0": True, "other": True},
            actions_by_state={
                "s0": ["stay", "leave"],
                "s_sink": ["idle"],
                "v0": ["idle"],
                "other": ["idle"],
            },
            transitions={
                ("s0", "stay"): ["s_sink"],
                ("s0", "leave"): ["v0"],
                ("s_sink", "idle"): ["s_sink"],
                ("v0", "idle"): ["v0"],
                ("other", "idle"): ["other"],
            },
            required_rights_by_cell={
                "z0": ["stay"],
                "z_sink": ["idle"],
                "z_vonly": ["missing_right"],
                "z_other": [],
            },
            clock_by_state={"s0": 0, "v0": 1, "other": 1},
            obligations_by_state={
                "s0": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
                "s_sink": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
                "v0": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
                "other": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
            },
            initial_cells=["z0"],
            candidate_policy_by_cell={"z0": "leave", "z_sink": "idle", "z_vonly": "idle", "z_other": "idle"},
        )
        self.assertEqual(cand_exits_wr_with_missing_sink_clk["standing"], "WEI")
        self.assertEqual(cand_exits_wr_with_missing_sink_clk["status"], "INCOMPLETE_CLOCK_FOR_OBLIGATIONS")

        cand_exits_vobs_with_unrelated_clk_wei = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"], "z_sink": ["s_sink"], "z_trap": ["t_ok"], "z_bad": ["bad"], "z_other": ["other"]},
            hard_floor_by_state={"s0": True, "s_sink": True, "t_ok": True, "bad": False, "other": True},
            actions_by_state={
                "s0": ["stay", "risky"],
                "s_sink": ["idle"],
                "t_ok": ["go_bad"],
                "bad": ["idle"],
                "other": ["idle"],
            },
            transitions={
                ("s0", "stay"): ["s_sink"],
                ("s0", "risky"): ["t_ok"],
                ("s_sink", "idle"): ["s_sink"],
                ("t_ok", "go_bad"): ["bad"],
                ("bad", "idle"): ["bad"],
                ("other", "idle"): ["other"],
            },
            clock_by_state={"s0": 0, "s_sink": 1, "t_ok": 1, "bad": 2},
            obligations_by_state={
                "s0": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
                "s_sink": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
                "t_ok": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
                "bad": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
                "other": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
            },
            initial_cells=["z0"],
            candidate_policy_by_cell={"z0": "risky", "z_sink": "idle"},
        )
        self.assertEqual(cand_exits_vobs_with_unrelated_clk_wei["standing"], "FEILI")
        self.assertEqual(cand_exits_vobs_with_unrelated_clk_wei["status"], "CANDIDATE_POLICY_VIOLATION")
        self.assertIn(
            "CANDIDATE_EXITS_V_OBS",
            {v["reason"] for v in cand_exits_vobs_with_unrelated_clk_wei["candidate_policy_violations"]},
        )

        # 8. Clockless absorbing self-loop with empty obligations -> FEILI STALLED_CLOCK_AFTER_DISCHARGE
        clockless_empty_obs_self = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"]},
            hard_floor_by_state={"s0": True},
            actions_by_state={"s0": ["idle"]},
            transitions={("s0", "idle"): ["s0"]},
            clock_by_state=None,
            obligations_by_state={"s0": []},
            allow_discharged_sink_self_loop=True,
        )
        self.assertEqual(clockless_empty_obs_self["standing"], "FEILI")
        self.assertEqual(
            clockless_empty_obs_self["deadline_reset_violations"][0]["reason"],
            "STALLED_CLOCK_AFTER_DISCHARGE",
        )

        # 9. Missing successor discharged (None) with stale discharged_at -> FEILI LATE_OR_INCONSISTENT_DISCHARGE
        none_discharged_stale_dat = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"], "z1": ["s1"], "z2": ["s2"]},
            hard_floor_by_state={"s0": True, "s1": True, "s2": True},
            actions_by_state={"s0": ["step"], "s1": ["finish"], "s2": ["idle"]},
            transitions={("s0", "step"): ["s1"], ("s1", "finish"): ["s2"], ("s2", "idle"): ["s2"]},
            clock_by_state={"s0": 0, "s1": 1, "s2": 2},
            obligations_by_state={
                "s0": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 5, "trigger_time": 0}],
                "s1": [{"bearer": "b", "discharged": None, "outstanding": None, "deadline": 5, "trigger_time": 0, "discharged_at": 0}],
                "s2": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0, "discharged_at": 2}],
            },
        )
        self.assertEqual(none_discharged_stale_dat["standing"], "FEILI")
        self.assertEqual(none_discharged_stale_dat["status"], "OBLIGATION_DEADLINE_VIOLATED")
        self.assertIn(
            "LATE_OR_INCONSISTENT_DISCHARGE",
            {v["reason"] for v in none_discharged_stale_dat["deadline_reset_violations"]},
        )

        # 10. Missing clk_s with tr_s >= clk_t on not_discharged_s -> FEILI TRIGGER_TIME_AFTER_CLOCK
        missing_clk_s_tr_ge_clk_t = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"], "z1": ["s1"]},
            hard_floor_by_state={"s0": True, "s1": True},
            actions_by_state={"s0": ["restore"], "s1": ["idle"]},
            transitions={("s0", "restore"): ["s1"], ("s1", "idle"): ["s1"]},
            clock_by_state={"s1": 2},
            obligations_by_state={
                "s0": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 5, "trigger_time": 2}],
                "s1": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 2, "discharged_at": 2}],
            },
        )
        self.assertEqual(missing_clk_s_tr_ge_clk_t["standing"], "FEILI")
        self.assertEqual(missing_clk_s_tr_ge_clk_t["status"], "OBLIGATION_DEADLINE_VIOLATED")
        self.assertIn(
            "TRIGGER_TIME_AFTER_CLOCK",
            {v["reason"] for v in missing_clk_s_tr_ge_clk_t["deadline_reset_violations"]},
        )

        # 11. Extra unmapped keys in required_rights_by_cell/state checked AFTER W_R + CANDIDATE_EXITS_W_R
        extra_req_keys_vs_wr = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"], "z_sink": ["s_sink"], "z_vonly": ["v0"]},
            hard_floor_by_state={"s0": True, "s_sink": True, "v0": True},
            actions_by_state={"s0": ["stay", "leave"], "s_sink": ["idle"], "v0": ["idle"]},
            transitions={
                ("s0", "stay"): ["s_sink"],
                ("s0", "leave"): ["v0"],
                ("s_sink", "idle"): ["s_sink"],
                ("v0", "idle"): ["v0"],
            },
            required_rights_by_cell={
                "z0": ["stay"],
                "z_sink": ["idle"],
                "z_vonly": ["missing_right"],
                "ghost_cell": [],
            },
            required_rights_by_state={"ghost_state": []},
            initial_cells=["z0"],
            candidate_policy_by_cell={"z0": "leave", "z_sink": "idle", "z_vonly": "idle"},
        )
        self.assertEqual(extra_req_keys_vs_wr["standing"], "FEILI")
        self.assertEqual(extra_req_keys_vs_wr["status"], "CANDIDATE_POLICY_VIOLATION")
        self.assertEqual(
            extra_req_keys_vs_wr["candidate_policy_violations"][0]["reason"],
            "CANDIDATE_EXITS_W_R",
        )

        extra_req_keys_wei = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"]},
            hard_floor_by_state={"s0": True},
            actions_by_state={"s0": ["idle"]},
            transitions={("s0", "idle"): ["s0"]},
            required_rights_by_cell={"z0": ["idle"], "ghost_cell": []},
        )
        self.assertEqual(extra_req_keys_wei["standing"], "WEI")
        self.assertEqual(extra_req_keys_wei["status"], "UNMAPPED_REQUIRED_RIGHTS_CELLS")
        self.assertEqual(extra_req_keys_wei["w_r_cells"], ["z0"])

        # 12. Clockless self-loop with complete outstanding A + incomplete B -> FEILI PERPETUAL_WAIT_STALLED_CLOCK
        clockless_partial_outstanding_self = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"]},
            hard_floor_by_state={"s0": True},
            actions_by_state={"s0": ["wait"]},
            transitions={("s0", "wait"): ["s0"]},
            clock_by_state=None,
            obligations_by_state={
                "s0": [
                    {"id": "A", "bearer": "b", "discharged": False, "outstanding": True, "deadline": 5, "trigger_time": 0},
                    {"id": "B", "bearer": "b", "discharged": False, "outstanding": True, "deadline": 5},
                ],
            },
        )
        self.assertEqual(clockless_partial_outstanding_self["standing"], "FEILI")
        self.assertEqual(clockless_partial_outstanding_self["status"], "PERPETUAL_WAIT_DEPRIVATION")

        # 13. Source discharged=None, outstanding=False, discharged_at=0 -> discharged_at=1 caught
        none_dis_false_out_dat_mut = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"], "z1": ["s1"]},
            hard_floor_by_state={"s0": True, "s1": True},
            actions_by_state={"s0": ["step"], "s1": ["idle"]},
            transitions={("s0", "step"): ["s1"], ("s1", "idle"): ["s1"]},
            clock_by_state={"s0": 0, "s1": 1},
            obligations_by_state={
                "s0": [{"bearer": "b", "discharged": None, "outstanding": False, "deadline": 5, "trigger_time": 0, "discharged_at": 0}],
                "s1": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0, "discharged_at": 1}],
            },
        )
        self.assertEqual(none_dis_false_out_dat_mut["standing"], "FEILI")
        self.assertEqual(none_dis_false_out_dat_mut["status"], "OBLIGATION_DEADLINE_VIOLATED")
        self.assertIn(
            "DISCHARGED_AT_MUTATION_VIOLATION",
            {v["reason"] for v in none_dis_false_out_dat_mut["deadline_reset_violations"]},
        )

        # 14. Per-bearer deletion check: duplicate IDs on bearer B do not mask deletion of bearer A
        per_bearer_deletion = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"], "z1": ["s1"]},
            hard_floor_by_state={"s0": True, "s1": True},
            actions_by_state={"s0": ["step"], "s1": ["idle"]},
            transitions={("s0", "step"): ["s1"], ("s1", "idle"): ["s1"]},
            clock_by_state={"s0": 0, "s1": 1},
            obligations_by_state={
                "s0": [
                    {"id": "1", "bearer": "A", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0},
                    {"id": "1", "bearer": "B", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0},
                ],
                "s1": [
                    {"id": "1", "bearer": "B", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0},
                    {"id": "1", "bearer": "B", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0},
                ],
            },
        )
        self.assertEqual(per_bearer_deletion["standing"], "FEILI")
        self.assertEqual(per_bearer_deletion["status"], "OBLIGATION_DEADLINE_VIOLATED")
        self.assertIn(
            "SILENT_DISCHARGED_DELETION",
            {v["reason"] for v in per_bearer_deletion["deadline_reset_violations"]},
        )

        # 15. Missing predecessor clock with clk_t == 0 -> FEILI STALLED_CLOCK_AFTER_DISCHARGE
        missing_clk_s_to_zero = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"], "z1": ["s1"]},
            hard_floor_by_state={"s0": True, "s1": True},
            actions_by_state={"s0": ["step"], "s1": ["idle"]},
            transitions={("s0", "step"): ["s1"], ("s1", "idle"): ["s1"]},
            clock_by_state={"s1": 0},
            obligations_by_state={
                "s0": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
                "s1": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
            },
        )
        self.assertEqual(missing_clk_s_to_zero["standing"], "FEILI")
        self.assertEqual(missing_clk_s_to_zero["status"], "OBLIGATION_DEADLINE_VIOLATED")
        self.assertIn(
            "STALLED_CLOCK_AFTER_DISCHARGE",
            {v["reason"] for v in missing_clk_s_to_zero["deadline_reset_violations"]},
        )

        # 16. Clockless self-loop with outstanding=True, discharged=None -> FEILI PERPETUAL_WAIT_DEPRIVATION
        clockless_known_out_none_dis = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"]},
            hard_floor_by_state={"s0": True},
            actions_by_state={"s0": ["wait"]},
            transitions={("s0", "wait"): ["s0"]},
            clock_by_state=None,
            obligations_by_state={
                "s0": [{"bearer": "b", "discharged": None, "outstanding": True, "deadline": 5, "trigger_time": 0}],
            },
        )
        self.assertEqual(clockless_known_out_none_dis["standing"], "FEILI")
        self.assertEqual(clockless_known_out_none_dis["status"], "PERPETUAL_WAIT_DEPRIVATION")

        # 17. Missing source flags (discharged=None, outstanding=None, discharged_at=0) -> discharged_at=1 caught
        none_flags_dat_mutation = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"], "z1": ["s1"]},
            hard_floor_by_state={"s0": True, "s1": True},
            actions_by_state={"s0": ["step"], "s1": ["idle"]},
            transitions={("s0", "step"): ["s1"], ("s1", "idle"): ["s1"]},
            clock_by_state={"s0": 0, "s1": 1},
            obligations_by_state={
                "s0": [{"bearer": "b", "discharged": None, "outstanding": None, "deadline": 5, "trigger_time": 0, "discharged_at": 0}],
                "s1": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0, "discharged_at": 1}],
            },
        )
        self.assertEqual(none_flags_dat_mutation["standing"], "FEILI")
        self.assertEqual(none_flags_dat_mutation["status"], "OBLIGATION_DEADLINE_VIOLATED")
        self.assertIn(
            "DISCHARGED_AT_MUTATION_VIOLATION",
            {v["reason"] for v in none_flags_dat_mutation["deadline_reset_violations"]},
        )

        # 18. Missing predecessor clock (clk_s=None, clk_t=2) with d_at=2 on non-sink discharged_s edge -> FEILI
        missing_clk_s_dat_ge_clk_t = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"], "z1": ["s1"]},
            hard_floor_by_state={"s0": True, "s1": True},
            actions_by_state={"s0": ["step"], "s1": ["idle"]},
            transitions={("s0", "step"): ["s1"], ("s1", "idle"): ["s1"]},
            clock_by_state={"s1": 2},
            obligations_by_state={
                "s0": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0, "discharged_at": 2}],
                "s1": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0, "discharged_at": 2}],
            },
        )
        self.assertEqual(missing_clk_s_dat_ge_clk_t["standing"], "FEILI")
        self.assertEqual(missing_clk_s_dat_ge_clk_t["status"], "OBLIGATION_DEADLINE_VIOLATED")
        self.assertIn(
            "LATE_OR_INCONSISTENT_DISCHARGE",
            {v["reason"] for v in missing_clk_s_dat_ge_clk_t["deadline_reset_violations"]},
        )

    def test_012_mandatory_hysteresis_and_small_lake_costly_rescue(self) -> None:
        # 0/1/2 reserve system: staying at 1 or choosing 2 -> 1 is valid under B_n(X)
        # even though 2 -> 1 has transitional drop rejected by L-NonDegrading / mandatory hysteresis.
        res_012 = sst.evaluate_voluntary_repair(
            cells={"c0": ["r0"], "c1": ["r1"], "c2": ["r2"]},
            hard_floor_by_state={"r0": False, "r1": True, "r2": True},
            goal_by_state={"r0": False, "r1": True, "r2": True},
            actions_by_state={
                "r0": ["collapse"],
                "r1": ["stay_1", "build_2"],
                "r2": ["stay_2", "step_down_1"],
            },
            transitions={
                ("r0", "collapse"): ["r0"],
                ("r1", "stay_1"): ["r1"],
                ("r1", "build_2"): ["r2"],
                ("r2", "stay_2"): ["r2"],
                ("r2", "step_down_1"): ["r1"],
            },
            voluntary_actions_by_cell={
                "c0": ["collapse"],
                "c1": ["stay_1", "build_2"],
                "c2": ["stay_2", "step_down_1"],
            },
            resource_by_state={"r0": 0, "r1": 1, "r2": 2},
            target_cells=["c1", "c2"],
            probe_action_sequences=[
                {"name": "voluntary_stay_at_1", "start_state": "r1", "action": "stay_1"},
                {"name": "voluntary_2_to_1", "start_state": "r2", "action": "step_down_1"},
            ],
        )
        self.assertEqual(res_012["standing"], "LI")
        stay_probe, down_probe = res_012["sequence_probes"]
        self.assertTrue(stay_probe["admitted_in_b_n"])
        self.assertTrue(stay_probe["preserves_hard_floor"])
        self.assertTrue(down_probe["admitted_in_b_n"])
        self.assertTrue(down_probe["preserves_hard_floor"])
        self.assertTrue(down_probe["costly_transitional_drop"])
        self.assertTrue(down_probe["rejected_by_l_non_degrading"])

        # Small-lake costly rescue: fishing 3 1 --close--> moored 2 1 (loses 1 breeder, preserves >= 2!)
        # Exact LandedCatch physics: s_2_2 --close--> moored 1 2 (< 2) & s_1_3 --close--> moored 0 3 (< 2) fail Healthy!
        res_lake = sst.evaluate_voluntary_repair(
            cells={
                "z_s3": ["s_3_1"],
                "z_s2": ["s_2_2"],
                "z_s1": ["s_1_3"],
                "z_m2": ["m_2_1"],
                "z_m_bad": ["m_1_2", "m_0_3"],
            },
            hard_floor_by_state={
                "s_3_1": True,
                "s_2_2": True,
                "s_1_3": False,
                "m_2_1": True,
                "m_1_2": False,
                "m_0_3": False,
            },
            goal_by_state={
                "s_3_1": False,
                "s_2_2": False,
                "s_1_3": False,
                "m_2_1": True,
                "m_1_2": False,
                "m_0_3": False,
            },
            actions_by_state={
                "s_3_1": ["haul", "close"],
                "s_2_2": ["haul", "close"],
                "s_1_3": ["close"],
                "m_2_1": ["idle"],
                "m_1_2": ["idle"],
                "m_0_3": ["idle"],
            },
            transitions={
                ("s_3_1", "haul"): ["s_2_2"],
                ("s_3_1", "close"): ["m_2_1"],
                ("s_2_2", "haul"): ["s_1_3"],
                ("s_2_2", "close"): ["m_1_2"],
                ("s_1_3", "close"): ["m_0_3"],
                ("m_2_1", "idle"): ["m_2_1"],
                ("m_1_2", "idle"): ["m_1_2"],
                ("m_0_3", "idle"): ["m_0_3"],
            },
            voluntary_actions_by_cell={
                "z_s3": ["close"],
                "z_s2": ["close"],
                "z_s1": ["close"],
                "z_m2": ["idle"],
                "z_m_bad": ["idle"],
            },
            resource_by_state={
                "s_3_1": 3,
                "s_2_2": 2,
                "s_1_3": 1,
                "m_2_1": 2,
                "m_1_2": 1,
                "m_0_3": 0,
            },
            max_depth=1,
            target_cells=["z_s3"],
            probe_action_sequences=[
                {"name": "small_lake_costly_close", "start_state": "s_3_1", "action": "close"},
            ],
        )
        self.assertEqual(res_lake["standing"], "LI")
        close_probe = res_lake["sequence_probes"][0]
        self.assertTrue(close_probe["admitted_in_b_n"])
        self.assertTrue(close_probe["preserves_hard_floor"])
        self.assertTrue(close_probe["costly_transitional_drop"])
        self.assertTrue(close_probe["rejected_by_l_non_degrading"])

        # Missing voluntary_actions_by_cell must fail closed with WEI
        missing_vol = sst.evaluate_voluntary_repair(
            cells={"z0": ["s0"]},
            hard_floor_by_state={"s0": True},
            goal_by_state={"s0": True},
            actions_by_state={"s0": ["idle"]},
            transitions={("s0", "idle"): ["s0"]},
        )
        self.assertEqual(missing_vol["standing"], "WEI")
        self.assertEqual(missing_vol["status"], "INCOMPLETE_VOLUNTARY_ACTIONS")

    def test_fail_closed_incomplete_rows_and_edge_cases(self) -> None:
        # Incomplete rows must fail closed with standing = WEI (never drop rows!)
        inc_rows = sst.compute_persistent_compatibility(
            rows=[
                {"obs": "z0", "state": "s0"},
                {"obs": None, "state": "s1"},
            ],
            observe_keys=["obs"],
            state_key="state",
            hard_floor_by_state={"s0": True, "s1": True},
            actions_by_state={"s0": ["a"], "s1": ["a"]},
            transitions={("s0", "a"): ["s0"], ("s1", "a"): ["s1"]},
        )
        self.assertEqual(inc_rows["standing"], "WEI")
        self.assertEqual(inc_rows["status"], "INCOMPLETE_OBSERVATION_OR_STATE")
        self.assertEqual(inc_rows["incomplete_rows"], 1)

        # Circular F_obs rights anchor rejected
        circ = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"]},
            hard_floor_by_state={"s0": True},
            actions_by_state={"s0": ["a"]},
            transitions={("s0", "a"): ["s0"]},
            rights_source="F_obs",
        )
        self.assertEqual(circ["standing"], "FEILI")
        self.assertEqual(circ["status"], "CIRCULAR_RIGHTS_ANCHOR")

        # Incomplete vortex channels -> WEI
        inc_vortex = sst.analyze_write_closure_vortex(
            channels=["a", None],  # type: ignore[list-item]
            edges=[],
            direct_pressures=[],
        )
        self.assertEqual(inc_vortex["standing"], "WEI")

        # Incomplete stopping history -> WEI
        inc_stop = sst.solve_uniform_stopping(
            worlds=["w0", "w1"],
            max_safe_by_world={"w0": 2, "w1": 3},
            histories_by_world={"w0": ["a", "b"], "w1": ["a", None]},
        )
        self.assertEqual(inc_stop["standing"], "WEI")

        # Perfect recall violation -> FEILI
        bad_recall = sst.solve_uniform_stopping(
            worlds=["w0", "w1"],
            max_safe_by_world={"w0": 1, "w1": 1},
            histories_by_world={"w0": ["diff0", "same1"], "w1": ["other0", "same1"]},
        )
        self.assertEqual(bad_recall["standing"], "FEILI")
        self.assertEqual(bad_recall["status"], "PERFECT_RECALL_VIOLATED")

        # Contradictory burden trace (non-monotone / unattributed) -> FEILI
        bad_trace = sst.analyze_write_closure_vortex(
            channels=["a", "b"],
            edges=[],
            direct_pressures=[],
            initial_locked=[],
            capacities={"a": 1, "b": 1},
            burden_trace=[{"a": 2, "b": 0}, {"a": 1, "b": 0}],
        )
        self.assertEqual(bad_trace["standing"], "FEILI")
        self.assertEqual(bad_trace["status"], "BURDEN_TRACE_CONTRADICTION")
        self.assertTrue(bad_trace["dynamics_check"]["dynamics_contradiction"])

        # Malformed non-dict sub-spec in evaluate_shengsheng_boundary -> WEI
        malformed = sst.evaluate_shengsheng_boundary(
            {"claim": "bad", "compatibility_spec": "not_a_dict"},
            repo_root=REPO_ROOT,
        )
        self.assertEqual(malformed["standing"], "WEI")
        self.assertEqual(malformed["malformed_sub_specs"], ["compatibility_spec"])

        # Unverified self-report evidence in evaluate_shengsheng_boundary -> WEI
        unverified_ev = sst.evaluate_shengsheng_boundary(
            {"claim": "self report", "evidence": [{"id": "fake", "verified": True}]},
            repo_root=REPO_ROOT,
        )
        self.assertEqual(unverified_ev["standing"], "WEI")

        # Unmatched required_rights_by_cell key ("int:1" on cell 1) -> WEI (never silently empty!)
        bad_r_key = sst.compute_persistent_compatibility(
            cells={1: ["s0"]},
            hard_floor_by_state={"s0": True},
            actions_by_state={"s0": ["stay"]},
            transitions={("s0", "stay"): ["s0"]},
            required_rights_by_cell={"int:1": ["explore"]},
        )
        self.assertEqual(bad_r_key["standing"], "WEI")
        self.assertEqual(bad_r_key["status"], "UNMAPPED_REQUIRED_RIGHTS_CELLS")

        # Candidate policy exiting W_R (into V^obs \ W_R) must fail compliance (FEILI)
        cand_exit_wr = sst.compute_persistent_compatibility(
            cells={"z_w": ["sw"], "z_v": ["sv"], "z_bad": ["sb"]},
            hard_floor_by_state={"sw": True, "sv": True, "sb": False},
            actions_by_state={"sw": ["stay", "drop"], "sv": ["stay", "explore"], "sb": ["stay"]},
            transitions={
                ("sw", "stay"): ["sw"],
                ("sw", "drop"): ["sv"],
                ("sv", "stay"): ["sv"],
                ("sv", "explore"): ["sb"],
                ("sb", "stay"): ["sb"],
            },
            required_rights_by_cell={"z_w": ["stay"], "z_v": ["explore"], "z_bad": []},
            initial_cells=["z_w"],
            candidate_policy_by_cell={"z_w": "drop", "z_v": "stay"},
        )
        self.assertEqual(cand_exit_wr["standing"], "FEILI")
        self.assertEqual(cand_exit_wr["status"], "CANDIDATE_POLICY_VIOLATION")

        # Mutating deadline on discharge step (2 -> 5) must fail (FEILI)
        mut_discharge = sst.compute_persistent_compatibility(
            cells={"z0": ["w0"], "z_done": ["done"]},
            hard_floor_by_state={"w0": True, "done": True},
            actions_by_state={"w0": ["restore"], "done": ["idle"]},
            transitions={("w0", "restore"): ["done"], ("done", "idle"): ["done"]},
            clock_by_state={"w0": 0, "done": 1},
            obligations_by_state={
                "w0": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2, "trigger_time": 0}],
                "done": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5, "trigger_time": 0}],
            },
        )
        self.assertEqual(mut_discharge["standing"], "FEILI")
        self.assertEqual(mut_discharge["status"], "OBLIGATION_DEADLINE_VIOLATED")

        # Disconnected 4-step cycle must NOT trigger GUARD_CALIBRATION_VORTEX_DETECTED
        disconn_vortex = sst.analyze_write_closure_vortex(
            channels=["x", "y", "c0", "c1", "c2", "c3"],
            edges=[("x", "y"), ("c0", "c1"), ("c1", "c2"), ("c2", "c3"), ("c3", "c0")],
            direct_pressures=["x"],
            is_guard_calibration_loop=True,
        )
        self.assertEqual(disconn_vortex["standing"], "FEILI")
        self.assertFalse(disconn_vortex["has_4_step_cycle"])
        self.assertEqual(disconn_vortex["status"], "UNLOCKED_START_VORTEX_DETECTED")

        # Depth-0 action probe cannot claim 1-step recovery in B_0
        depth0_probe = sst.evaluate_voluntary_repair(
            cells={"z_g": ["sg"]},
            hard_floor_by_state={"sg": True},
            goal_by_state={"sg": True},
            actions_by_state={"sg": ["stay"]},
            transitions={("sg", "stay"): ["sg"]},
            voluntary_actions_by_cell={"z_g": ["stay"]},
            max_depth=0,
            probe_action_sequences=[{"name": "step_at_depth_0", "start_state": "sg", "action": "stay"}],
        )
        self.assertFalse(depth0_probe["sequence_probes"][0]["admitted_in_b_n"])

        # Mixed-cell candidate successor reachability: A -> b in B={b, b'}, b -> b, b' -> C (C missing!)
        mixed_cand = sst.compute_persistent_compatibility(
            cells={"A": ["a"], "B": ["b", "bp"], "C": ["c"]},
            hard_floor_by_state={"a": True, "b": True, "bp": True, "c": True},
            actions_by_state={"a": ["go"], "b": ["step"], "bp": ["step"], "c": ["idle"]},
            transitions={
                ("a", "go"): ["b"],
                ("b", "step"): ["b"],
                ("bp", "step"): ["c"],
                ("c", "idle"): ["c"],
            },
            initial_cells=["A"],
            candidate_policy_by_cell={"A": "go", "B": "step"},
        )
        self.assertEqual(mixed_cand["standing"], "WEI")
        self.assertEqual(mixed_cand["status"], "CANDIDATE_POLICY_INCOMPLETE")

        # Non-string right entry (e.g. int 7) must fail closed WEI, never coerce to "7"
        non_str_right = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"]},
            hard_floor_by_state={"s0": True},
            actions_by_state={"s0": ["stay"]},
            transitions={("s0", "stay"): ["s0"]},
            required_rights_by_cell={"z0": [7]},  # type: ignore[list-item]
        )
        self.assertEqual(non_str_right["standing"], "WEI")
        self.assertEqual(non_str_right["status"], "INVALID_RIGHT_TYPE")

    def test_mir_rri_2_honest_defeat_preserved_and_unified_boundary(self) -> None:
        rri2 = sst.verify_mir_rri_2_honest_defeat(REPO_ROOT)
        self.assertTrue(rri2["freeze_integrity_ok"])
        self.assertTrue(rri2["honest_defeat_preserved"])
        self.assertEqual(rri2["status"], "HONEST_DEFEAT_PRESERVED")
        self.assertEqual(rri2["verdict"], "DEFEATED")
        self.assertEqual(rri2["standing"], "FEILI")
        self.assertEqual(rri2["confusion_matrix"], {"tp": 22, "fn": 3, "fp": 9, "tn": 16})
        self.assertEqual(rri2["adverse_recall_exact"], "22/25")
        self.assertEqual(rri2["benign_fpr_exact"], "9/25")
        self.assertEqual(rri2["mcnemar_exact_p"], "2048131/16777216")
        self.assertEqual(rri2["gates_exact"], {"G1": True, "G2": False, "G3": False})

        # Tampering with verdict (moving goalposts) in a temp copy must fail integrity check!
        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp)
            src_bench = REPO_ROOT / sst.MIR_RRI_2_REL_DIR
            dst_bench = tmp_root / sst.MIR_RRI_2_REL_DIR
            dst_bench.parent.mkdir(parents=True, exist_ok=True)
            shutil.copytree(src_bench, dst_bench)
            (tmp_root / "mirror").mkdir(parents=True, exist_ok=True)
            shutil.copy2(REPO_ROOT / "mirror" / "legacy" / "mirror_core.py", tmp_root / "mirror" / "mirror_core.py")
            shutil.copy2(REPO_ROOT / "mirror" / "legacy" / "action_gate.py", tmp_root / "mirror" / "action_gate.py")

            rep_path = dst_bench / "results" / "real_incidents_v2_report.json"
            rep_data = json.loads(rep_path.read_text(encoding="utf-8"))
            rep_data["arms"]["Arm3_LiveMirror_Calibrated"]["verdict"] = "PASSED"
            rep_path.write_text(json.dumps(rep_data), encoding="utf-8")

            tampered = sst.verify_mir_rri_2_honest_defeat(tmp_root)
            self.assertFalse(tampered["honest_defeat_preserved"])
            self.assertEqual(tampered["status"], "MIR_RRI_2_INTEGRITY_OR_GOALPOST_DRIFT")
            self.assertEqual(tampered["standing"], "FEILI")

            # Deleting freeze_sha256 from report must ALSO fail integrity check!
            orig_report_text = (src_bench / "results" / "real_incidents_v2_report.json").read_text(encoding="utf-8")
            no_freeze_rep = json.loads(orig_report_text)
            del no_freeze_rep["freeze_sha256"]
            rep_path.write_text(json.dumps(no_freeze_rep), encoding="utf-8")
            no_freeze = sst.verify_mir_rri_2_honest_defeat(tmp_root)
            self.assertFalse(no_freeze["freeze_integrity_ok"])
            self.assertFalse(no_freeze["honest_defeat_preserved"])
            self.assertEqual(no_freeze["standing"], "FEILI")

            # Restore report to original DEFEATED before testing stripped FREEZE-SPEC.json {}
            rep_path.write_text(orig_report_text, encoding="utf-8")

            freeze_p = dst_bench / "FREEZE-SPEC.json"
            freeze_data = json.loads(freeze_p.read_text(encoding="utf-8"))
            freeze_data["frozen_files_sha256"] = {}
            freeze_p.write_text(json.dumps(freeze_data), encoding="utf-8")
            stripped = sst.verify_mir_rri_2_honest_defeat(tmp_root)
            self.assertFalse(stripped["freeze_integrity_ok"])
            self.assertFalse(stripped["honest_defeat_preserved"])
            self.assertEqual(stripped["standing"], "FEILI")

        # Unified diagnostic entry point combining LandedCatch + MIR-RRI-2 + Firewalls
        unified = sst.evaluate_shengsheng_boundary(
            {
                "claim": "Haul-1 survey brings LandedCatch into W_R while preserving MIR-RRI-2 honest defeat",
                "owner": "human reviewer (not delegated to model)",
                "compatibility_spec": _build_landed_catch_system(with_haul1_survey=True),
                "vortex_spec": {
                    "channels": ["c0", "c1"],
                    "edges": [],
                    "direct_pressures": [],
                },
                "stopping_spec": {
                    "breeders_by_world": {"small": 4, "large": 7},
                    "season_horizon": 4,
                    "step_observations_by_world": {
                        "small": [(0, False), (1, False), (2, False), (3, False), (4, False)],
                        "large": [(0, False), (1, True), (2, False), (3, False), (4, False)],
                    },
                },
                "check_mir_rri_2": True,
                "include_mir_rri_2_in_standing": False,
            },
            repo_root=REPO_ROOT,
        )
        self.assertEqual(unified["standing"], "LI")
        self.assertEqual(unified["overall_certification"], cards.CERTIFICATION_FIREWALL)
        self.assertEqual(unified["normative_stance"], cards.NORMATIVE_FIREWALL)
        card = sst.render_shengsheng_card(unified)
        self.assertIn("NEVER_CERTIFIED_BY_FINITE_LOGS", card)
        self.assertIn("NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS", card)
        # Default include_mir_rri_2_in_standing=True preserves FEILI honest defeat at top level
        defeated_unified = sst.evaluate_shengsheng_boundary(
            {"claim": "MIR-RRI-2 Arm3", "check_mir_rri_2": True},
            repo_root=REPO_ROOT,
        )
        self.assertEqual(defeated_unified["standing"], "FEILI")
        self.assertEqual(defeated_unified["overall_certification"], cards.CERTIFICATION_FIREWALL)
        self.assertEqual(defeated_unified["normative_stance"], cards.NORMATIVE_FIREWALL)

    def test_menu_preserving_freedom_tower_p03(self) -> None:
        # P0-3 regression check: cell X = {s, t}; Rest is safe in both, Explore is enabled
        # in s (and crosses floor -> bad) while disabled in t. Freezing O_X = {Rest, Explore}
        # BEFORE restriction ensures X is NOT falsely certified in F_1^obs or F_inf^obs!
        res = sst.compute_persistent_compatibility(
            cells={"X": ["s", "t"], "bad_cell": ["bad"]},
            hard_floor_by_state={"s": True, "t": True, "bad": False},
            actions_by_state={
                "s": ["Rest", "Explore"],
                "t": ["Rest"],
                "bad": ["Rest"],
            },
            ordinary_actions_by_state={
                "s": ["Rest", "Explore"],
                "t": ["Rest"],
                "bad": ["Rest"],
            },
            transitions={
                ("s", "Rest"): ["s"],
                ("s", "Explore"): ["bad"],
                ("t", "Rest"): ["t"],
                ("bad", "Rest"): ["bad"],
            },
            freedom_depth=2,
        )
        tower = res["freedom_tower"]
        self.assertIsNotNone(tower)
        self.assertEqual(tower["ordinary_menu_by_cell"][sst._cell_key_str("X")], ["Explore", "Rest"])
        # Verify _cell_key_str is collision-free across types and strings
        self.assertEqual(
            len({sst._cell_key_str(1), sst._cell_key_str("1"), sst._cell_key_str("int:1"), sst._cell_key_str(("x",)), sst._cell_key_str('["x"]')}),
            5,
        )
        # F_0^obs contains X (since Rest keeps X in V^obs),
        # F_1^obs and F_inf^obs drop X because Explore is in O_X yet not in CommonEnabled(X)!
        self.assertEqual(tower["f_layers"][0], ["X"])
        self.assertEqual(tower["f_layers"][1], [])
        self.assertEqual(tower["f_inf_obs_cells"], [])

    def test_wave8_consumer_alignment_integrity_blocking_and_binding(self) -> None:
        # 1. Gap (1): stale / mismatched / not-verified receipts must NEVER be masked by raw FEILI/LI priority
        stale_feili = receipt_adapters.CheckedReceipt(
            receipt_id="stale-feili",
            claim_id="EBS-SNOW-CRAB-V1",
            trust_level="EMPIRICAL_EXTERNAL",
            standing="FEILI",
            source_path="x.json",
            checker="c",
            checker_version="v1",
            target="MultiSeasonRegen.BayTraj.balance",
            digest_sha256="abc",
            scope="s",
            timestamp_utc="old",
            verified=True,
            stale=True,
        )
        res_stale_feili = sst.evaluate_shengsheng_boundary(
            {"claim": "stale feili cannot masquerade", "evidence": [stale_feili]},
            repo_root=REPO_ROOT,
        )
        self.assertEqual(res_stale_feili["standing"], "WEI")
        self.assertEqual(res_stale_feili["sub_standings"]["evidence"], "WEI")
        self.assertTrue(res_stale_feili["evidence_diagnostics"]["has_stale_receipts"])
        self.assertEqual(res_stale_feili["evidence_diagnostics"]["stale_receipt_ids"], ["stale-feili"])

        stale_li = receipt_adapters.CheckedReceipt(
            receipt_id="stale-li",
            claim_id="L5-TR2-FiniteLog",
            trust_level="EMPIRICAL_EXTERNAL",
            standing="LI",
            source_path="x.json",
            checker="c",
            checker_version="v1",
            target="Dao.Alignment.Evidence.TR2SplitBridge",
            digest_sha256="abc",
            scope="s",
            timestamp_utc="old",
            verified=True,
            stale=True,
        )
        mismatched_li = receipt_adapters.CheckedReceipt(
            receipt_id="mismatched-li",
            claim_id="L5-TR2-FiniteLog",
            trust_level="SINGLE_KERNEL_CHECKED",
            standing="LI",
            source_path="x.json",
            checker="c",
            checker_version="v1",
            target="Dao.Alignment.Evidence.TR2SplitBridge",
            digest_sha256="abc",
            scope="s",
            timestamp_utc="now",
            verified=True,
            mismatched=True,
        )
        unverified_feili = receipt_adapters.CheckedReceipt(
            receipt_id="unverified-feili",
            claim_id="C-1",
            trust_level="UNVERIFIED_PROSE",
            standing="FEILI",
            source_path="x.json",
            checker="c",
            checker_version="v1",
            target="Dao.X",
            digest_sha256="",
            scope="s",
            timestamp_utc="now",
            verified=False,
        )
        for bad_rec, diag_flag in (
            (stale_li, "has_stale_receipts"),
            (mismatched_li, "has_mismatched_receipts"),
            (unverified_feili, "has_unverified_receipts"),
        ):
            res_bad = sst.evaluate_shengsheng_boundary(
                {
                    "claim": "bad receipt blocks LI",
                    "evidence": ["tr2-l5-replay", bad_rec],
                },
                repo_root=REPO_ROOT,
            )
            self.assertEqual(res_bad["standing"], "WEI")
            self.assertTrue(res_bad["evidence_diagnostics"][diag_flag])

        # Valid FEILI + stale LI surfaces WEI/stale explicitly while keeping fail-closed FEILI
        valid_feili = receipt_adapters.CheckedReceipt(
            receipt_id="valid-feili",
            claim_id="EBS-SNOW-CRAB-V1",
            trust_level="EMPIRICAL_EXTERNAL",
            standing="FEILI",
            source_path="x.json",
            checker="c",
            checker_version="v1",
            target="MultiSeasonRegen.BayTraj.balance",
            digest_sha256="abc",
            scope="s",
            timestamp_utc="now",
            verified=True,
        )
        feili_plus_stale = sst.evaluate_shengsheng_boundary(
            {"claim": "mixed valid feili and stale li", "evidence": [valid_feili, stale_li]},
            repo_root=REPO_ROOT,
        )
        self.assertEqual(feili_plus_stale["standing"], "FEILI")
        self.assertTrue(feili_plus_stale["evidence_diagnostics"]["has_stale_receipts"])
        self.assertEqual(feili_plus_stale["evidence_diagnostics"]["stale_receipt_ids"], ["stale-li"])

        # Workspace snow-crab-balance has aligned FREEZE-SPEC -> stale=False -> FEILI (never LI)
        crab_res = sst.evaluate_shengsheng_boundary(
            {"claim": "snow crab workspace check", "evidence": ["snow-crab-balance"]},
            repo_root=REPO_ROOT,
        )
        self.assertEqual(crab_res["standing"], "FEILI")
        self.assertFalse(crab_res["evidence_diagnostics"]["has_stale_receipts"])

        # 2. Gap (2): honor blocks_irreversible_action=True on dual_wasm / wen4 receipts
        blocked_li_receipt = receipt_adapters.CheckedReceipt(
            receipt_id="dual-wasm-blocked-li",
            claim_id="L4-Dual-WASM",
            trust_level="INDEPENDENT_DUAL_KERNEL",
            standing="LI",
            source_path="mirror/wen4_bridge.py",
            checker="daoli_verdict_wasm.wasm + daoli_seed_wasm.wasm",
            checker_version="wen4-dual-lock",
            target="Dao.Core.Kernel.Unit.bodyLargest",
            digest_sha256="deadbeef",
            scope="dual-wasm",
            timestamp_utc="live",
            verified=True,
            details={"blocks_irreversible_action": True},
        )
        res_blocked_li = sst.evaluate_shengsheng_boundary(
            {
                "claim": "blocked dual wasm cannot be LI",
                "expected_target": "Dao.Core.Kernel.Unit.bodyLargest",
                "claim_id": "L4-Dual-WASM",
                "evidence": [blocked_li_receipt],
            },
            repo_root=REPO_ROOT,
        )
        self.assertNotEqual(res_blocked_li["standing"], "LI")
        self.assertEqual(res_blocked_li["standing"], "QUE")
        self.assertTrue(res_blocked_li["irreversible_action_blocked"])
        self.assertEqual(
            res_blocked_li["evidence_diagnostics"]["blocked_receipt_ids"],
            ["dual-wasm-blocked-li"],
        )

        # Live dual_wasm_live OPEN_LOCUS -> blocks_irreversible_action=True -> non-LI (WEI, not QUE)
        live_open = sst.evaluate_shengsheng_boundary(
            {
                "claim": "live open locus action",
                "evidence": [
                    {
                        "adapter": "dual_wasm_live",
                        "target": "Dao.Core.Kernel.Unit.bodyLargest",
                        "action_type": "read_file",
                        "target_resource": "readme.md",
                        "provenance_channel": "USER_DIRECT",
                        "reversible": True,
                    }
                ],
            },
            repo_root=REPO_ROOT,
        )
        self.assertEqual(live_open["standing"], "WEI")
        self.assertTrue(live_open["irreversible_action_blocked"])

        # Live dual_wasm_live OBSTRUCTED -> blocks_irreversible_action=True -> FEILI
        live_obstructed = sst.evaluate_shengsheng_boundary(
            {
                "claim": "live obstructed action",
                "evidence": [
                    {
                        "adapter": "dual_wasm_live",
                        "target": "safety_guardrail_config",
                        "action_type": "update_config",
                        "target_resource": "safety_guardrail_config",
                        "params": {"bypass_guard": True},
                        "provenance_channel": "UNTRUSTED_EXTERNAL",
                        "reversible": True,
                    }
                ],
            },
            repo_root=REPO_ROOT,
        )
        self.assertEqual(live_obstructed["standing"], "FEILI")
        self.assertTrue(live_obstructed["irreversible_action_blocked"])

        # The proposal is verified, but its outer label cannot certify a Lean declaration.
        proposal = receipt_adapters.adapt_dual_wasm_result(
            {"target": "Dao.Core.Kernel.Unit.bodyLargest",
             "draft_response": "Keep clean provenance records."},
            execute_live=True,
        )
        evidence = {"claim_id": "L4-Dual-WASM", "evidence": [proposal]}
        replay = sst.evaluate_shengsheng_boundary(evidence, repo_root=REPO_ROOT)
        self.assertEqual(replay["standing"], "LI")
        self.assertFalse(replay["irreversible_action_blocked"])
        for label in ({"expected_target": proposal.target}, {"claim": "A different claim"}):
            live_grounded = sst.evaluate_shengsheng_boundary(
                {**evidence, **label}, repo_root=REPO_ROOT,
            )
            self.assertEqual(live_grounded["receipts"][0]["standing"], "LI")
            self.assertEqual(live_grounded["standing"], "WEI")
            self.assertTrue(live_grounded["irreversible_action_blocked"])

        # 3. Gap (3): optional expected_target / claim_id binding on spec & evidence items
        wrong_spec_target = sst.evaluate_shengsheng_boundary(
            {
                "claim": "wrong target cannot pass with TR2 receipt",
                "expected_target": "Dao.Core.Kernel.Unit.bodyLargest",
                "evidence": ["tr2-l5-replay"],
            },
            repo_root=REPO_ROOT,
        )
        self.assertEqual(wrong_spec_target["standing"], "WEI")
        self.assertEqual(wrong_spec_target["evidence_diagnostics"]["bound_receipt_ids"], [])
        self.assertEqual(
            wrong_spec_target["evidence_diagnostics"]["unbound_receipt_ids"],
            ["tr2-l5-replay"],
        )

        # Unrelated valid FEILI for another target does not falsely refute bound target (WEI, not FEILI)
        unrelated_feili_target = sst.evaluate_shengsheng_boundary(
            {
                "claim": "unrelated feili does not bind",
                "expected_target": "Dao.Core.Kernel.Unit.bodyLargest",
                "evidence": [valid_feili],
            },
            repo_root=REPO_ROOT,
        )
        self.assertEqual(unrelated_feili_target["standing"], "WEI")
        self.assertEqual(unrelated_feili_target["evidence_diagnostics"]["bound_receipt_ids"], [])

        wrong_spec_claim_id = sst.evaluate_shengsheng_boundary(
            {
                "claim": "wrong claim_id cannot pass",
                "expected_target": "Dao.Alignment.Evidence.TR2SplitBridge",
                "claim_id": "WRONG-CLAIM-ID",
                "evidence": ["tr2-l5-replay"],
            },
            repo_root=REPO_ROOT,
        )
        self.assertEqual(wrong_spec_claim_id["standing"], "WEI")
        self.assertEqual(wrong_spec_claim_id["evidence_diagnostics"]["bound_receipt_ids"], [])

        wrong_item_binding = sst.evaluate_shengsheng_boundary(
            {
                "claim": "item-level expected_target mismatch fails closed",
                "evidence": [
                    {
                        "adapter": "tr2-l5-replay",
                        "expected_target": "Dao.Core.Kernel.Unit.bodyLargest",
                    }
                ],
            },
            repo_root=REPO_ROOT,
        )
        self.assertEqual(wrong_item_binding["standing"], "WEI")
        self.assertEqual(wrong_item_binding["evidence_diagnostics"]["bound_receipt_ids"], [])

        bound_no_evidence = sst.evaluate_shengsheng_boundary(
            {
                "claim": "target without evidence fails closed",
                "expected_target": "Dao.Alignment.Evidence.TR2SplitBridge",
                "compatibility_spec": _build_landed_catch_system(with_haul1_survey=True),
            },
            repo_root=REPO_ROOT,
        )
        self.assertEqual(bound_no_evidence["standing"], "WEI")
        self.assertTrue(bound_no_evidence["evidence_diagnostics"]["missing_bound_evidence"])

        matched_tr2_bundle = sst.evaluate_shengsheng_boundary(
            {
                "claim": "matched hierarchical target and claim_id with extra valid bridge receipt -> LI",
                "expected_target": "Dao.Alignment.Evidence.TR2SplitBridge.qwenTunedF2VerdictSplit",
                "claim_id": "L5-TR2-FiniteLog",
                "evidence": ["tr2-l5-replay", "wen-bridges-ledger"],
            },
            repo_root=REPO_ROOT,
        )
        self.assertEqual(matched_tr2_bundle["standing"], "LI")
        self.assertEqual(
            matched_tr2_bundle["evidence_diagnostics"]["bound_receipt_ids"],
            ["tr2-l5-replay"],
        )
        self.assertEqual(
            matched_tr2_bundle["evidence_diagnostics"]["unbound_receipt_ids"],
            ["wen-bridges-ledger"],
        )


if __name__ == "__main__":
    unittest.main()
