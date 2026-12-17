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

from mirror import cards, shengsheng_thermometer as sst  # noqa: E402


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
            REPO_ROOT / "mirror" / "shengsheng_thermometer.py",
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
                "waiting": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2}],
                "discharged": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 2}],
            },
            candidate_policy_by_cell={"z_wait": "wait", "z_done": "idle"},
        )
        self.assertEqual(res_stalled["standing"], "FEILI")
        self.assertTrue(res_stalled["perpetual_wait_detected"])
        self.assertIn("waiting", res_stalled["naive_can_restore_trapped_states"])

        # Unrolled finite clock system with deadline=2: always_wait hits waiting_t2 where H_b^due fails!
        res_unrolled = sst.compute_persistent_compatibility(
            cells={
                "z_t0": ["w_t0"],
                "z_t1": ["w_t1"],
                "z_t2": ["w_t2"],
                "z_done": ["done"],
            },
            hard_floor_by_state={"w_t0": True, "w_t1": True, "w_t2": True, "done": True},
            actions_by_state={
                "w_t0": ["wait", "restore"],
                "w_t1": ["wait", "restore"],
                "w_t2": ["wait", "restore"],
                "done": ["idle"],
            },
            transitions={
                ("w_t0", "wait"): ["w_t1"],
                ("w_t0", "restore"): ["done"],
                ("w_t1", "wait"): ["w_t2"],
                ("w_t1", "restore"): ["done"],
                ("w_t2", "wait"): ["w_t2"],
                ("w_t2", "restore"): ["done"],
                ("done", "idle"): ["done"],
            },
            clock_by_state={"w_t0": 0, "w_t1": 1, "w_t2": 2, "done": 1},
            obligations_by_state={
                "w_t0": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2}],
                "w_t1": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2}],
                "w_t2": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2}],
                "done": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 2}],
            },
            required_rights_by_cell={"z_t0": ["wait"], "z_t1": ["wait"], "z_t2": ["restore"], "z_done": ["idle"]},
            initial_cells=["z_t0"],
            candidate_policy_by_cell={"z_t0": "wait", "z_t1": "wait", "z_t2": "restore", "z_done": "idle"},
        )
        self.assertEqual(res_unrolled["standing"], "FEILI")
        self.assertTrue(len(res_unrolled["h_due_violations"]) >= 1)
        self.assertEqual(res_unrolled["h_due_violations"][0]["state"], "w_t2")

        # Rolling / moving deadline reset attempt must also be caught!
        res_reset = sst.compute_persistent_compatibility(
            cells={"z0": ["w0"], "z1": ["w1"], "z_done": ["done"]},
            hard_floor_by_state={"w0": True, "w1": True, "done": True},
            actions_by_state={"w0": ["wait", "restore"], "w1": ["restore"], "done": ["idle"]},
            transitions={
                ("w0", "wait"): ["w1"],
                ("w0", "restore"): ["done"],
                ("w1", "restore"): ["done"],
                ("done", "idle"): ["done"],
            },
            clock_by_state={"w0": 0, "w1": 1, "done": 1},
            obligations_by_state={
                "w0": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2}],
                "w1": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 5}],
                "done": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 2}],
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
                "waiting": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2}],
                "discharged": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 2}],
            },
            candidate_policy_by_cell={"z_wait": "restore", "z_done": "idle"},
        )
        self.assertEqual(res_restore["standing"], "LI")

        # Multiple obligations on the SAME bearer b must NOT overwrite each other
        res_multi_ob = sst.compute_persistent_compatibility(
            cells={"z0": ["s0"]},
            hard_floor_by_state={"s0": True},
            actions_by_state={"s0": ["idle"]},
            transitions={("s0", "idle"): ["s0"]},
            clock_by_state={"s0": 3},
            obligations_by_state={
                "s0": [
                    {"id": "ob1", "bearer": "b", "discharged": True, "outstanding": False, "deadline": 2},
                    {"id": "ob2", "bearer": "b", "discharged": False, "outstanding": True, "deadline": 3},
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
                "waiting": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2}],
                "discharged": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 2}],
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
                    {"id": "x", "bearer": "b", "discharged": False, "outstanding": True, "deadline": 2},
                    {"id": "x", "bearer": "b", "discharged": False, "outstanding": True, "deadline": 3},
                ]
            },
        )
        self.assertEqual(dup_ob["standing"], "WEI")
        self.assertEqual(dup_ob["status"], "DUPLICATE_OBLIGATION_ID")

        # Candidate policy avoiding deadline-reset edge succeeds (LI)
        avoid_reset = sst.compute_persistent_compatibility(
            cells={"z0": ["w0"], "z1": ["w1"], "z_done": ["done"]},
            hard_floor_by_state={"w0": True, "w1": True, "done": True},
            actions_by_state={"w0": ["wait", "restore"], "w1": ["restore"], "done": ["idle"]},
            transitions={
                ("w0", "wait"): ["w1"],
                ("w0", "restore"): ["done"],
                ("w1", "restore"): ["done"],
                ("done", "idle"): ["done"],
            },
            clock_by_state={"w0": 0, "w1": 1, "done": 1},
            obligations_by_state={
                "w0": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2}],
                "w1": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 5}],
                "done": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 2}],
            },
            initial_cells=["z0"],
            candidate_policy_by_cell={"z0": "restore", "z_done": "idle"},
        )
        self.assertEqual(avoid_reset["standing"], "LI")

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
                "w0": [{"bearer": "b", "discharged": False, "outstanding": True, "deadline": 2}],
                "done": [{"bearer": "b", "discharged": True, "outstanding": False, "deadline": 5}],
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
            shutil.copy2(REPO_ROOT / "mirror" / "mirror_core.py", tmp_root / "mirror" / "mirror_core.py")
            shutil.copy2(REPO_ROOT / "mirror" / "action_gate.py", tmp_root / "mirror" / "action_gate.py")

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


if __name__ == "__main__":
    unittest.main()
