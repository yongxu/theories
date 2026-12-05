"""Unit and consistency tests for the HA2-T4 stress lab.

Run: `python3 -B -O -m unittest discover -s experiments/aesthetic-cognition-mirror-lab/t4_dynamic_six_word -v`
Checks use `unittest` methods and `sim.require`, so they hold under `-O`. Runs on the unit seeds,
except the reproduction test, which re-runs the frozen lab and compares it with `results.json`.
"""
from __future__ import annotations

import ast
import json
import sys
import unittest
from itertools import product
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import run_lab  # noqa: E402
import sim  # noqa: E402

LAB_FILES = ("FREEZE-SPEC.json", "PROTOCOL.md", "RESULTS.md", "results.json", "run_lab.py",
             "sim.py", "test_lab.py")
PYTHON_FILES = ("run_lab.py", "sim.py", "test_lab.py")


def dyn_grid():
    for port, res, fr, dv, sl, nr, ds in product((False, True), (0, 1, 4), (0, 1), (0, 1, 2, 3),
                                                 (0, 1, 2), (False, True), (False, True)):
        yield sim.SixDyn(port, res, fr, dv, sl, nr, ds)


def seat_grid():
    for a, b, c in product((False, True), repeat=3):
        yield sim.EvalTriple(a, b, c)


def state_grid():
    for d in dyn_grid():
        for v in seat_grid():
            yield d, v


def proxy_obs(d: sim.SixDyn, v: sim.EvalTriple) -> tuple:
    """`staticProxyObs`: what the linear proxy reads."""
    return (d.ext_reserve, d.friction, d.diversity, d.slack, v.pref_ok)


def merged_faces(obs) -> set:
    """Faces that `obs` merges with some confluent state of the grid."""
    confluent_obs = {obs(d, v) for d, v in state_grid() if sim.confluence(d, v)}
    return {face for d, v in state_grid() for face in sim.faces_of(d, v)
            if obs(d, v) in confluent_obs}


class FreezeTests(unittest.TestCase):
    def setUp(self) -> None:
        self.spec = run_lab.load_spec()

    def test_frozen_files_match_freeze_spec(self) -> None:
        for name in run_lab.FROZEN_FILES:
            self.assertEqual(self.spec["frozen_file_sha256"][name],
                             run_lab.sha256_of(HERE / name), name)
        run_lab.verify_freeze(self.spec)

    def test_seeds_are_disjoint_and_counted(self) -> None:
        self.assertEqual(sim.HELD_OUT_SEEDS, tuple(range(75401, 75481)))
        self.assertEqual(len(sim.HELD_OUT_SEEDS), 80)
        self.assertEqual(sim.N_PER_ARM, 80)
        self.assertEqual(sim.UNIT_SEEDS, (98401, 98402, 98403, 98404))
        self.assertFalse(set(sim.UNIT_SEEDS) & set(sim.HELD_OUT_SEEDS))
        self.assertEqual(self.spec["n_per_arm"], 80)

    def test_criteria_are_the_same_in_engine_spec_and_protocol(self) -> None:
        registered = {c["id"]: c["statement"] for c in self.spec["pre_registered_criteria"]}
        self.assertEqual(registered, sim.CRITERIA_STATEMENTS)
        protocol = (HERE / "PROTOCOL.md").read_text(encoding="utf-8")
        for cid, statement in sim.CRITERIA_STATEMENTS.items():
            self.assertIn(cid, protocol)
            self.assertIn(statement, protocol)

    def test_no_home_paths_and_no_assert_statements(self) -> None:
        needle = "/" + "Users" + "/"
        for name in LAB_FILES:
            self.assertNotIn(needle, (HERE / name).read_text(encoding="utf-8"), name)
        for name in PYTHON_FILES:
            tree = ast.parse((HERE / name).read_text(encoding="utf-8"), filename=name)
            statements = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(statements, [], name)

    def test_require_holds_under_optimization(self) -> None:
        with self.assertRaises(RuntimeError):
            sim.require(False, "must raise under -O as well")
        sim.require(True, "must not raise")


class MirrorTests(unittest.TestCase):
    def test_reference_is_confluent_and_each_witness_shows_its_face(self) -> None:
        self.assertTrue(sim.confluence(sim.REFERENCE_DYN, sim.ALL_MET))
        self.assertTrue(sim.six_gates_pass(sim.REFERENCE_DYN, sim.ALL_MET))
        for face in sim.FACES:
            w = sim.counterfeit_witness(face)
            self.assertTrue(sim.face_holds(face, w.cand, w.seat), face)
            self.assertFalse(sim.confluence(w.cand, w.seat), face)
            self.assertFalse(sim.six_gates_pass(w.cand, w.seat), face)

    def test_surface_observation_merges_every_witness(self) -> None:
        ref_obs = sim.surface_obs(sim.REFERENCE_DYN, sim.ALL_MET)
        ref_score = sim.static_scalar_score(sim.REFERENCE_DYN, sim.ALL_MET)
        for face in sim.FACES:
            w = sim.counterfeit_witness(face)
            self.assertEqual(sim.surface_obs(w.cand, w.seat), ref_obs, face)
            self.assertEqual(sim.static_scalar_score(w.cand, w.seat), ref_score, face)

    def test_scores_factor_through_their_observations(self) -> None:
        by_surface: dict = {}
        by_proxy: dict = {}
        for d, v in state_grid():
            s = by_surface.setdefault(sim.surface_obs(d, v), sim.static_scalar_score(d, v))
            self.assertEqual(s, sim.static_scalar_score(d, v))
            for weights in ((1, 0, 0), (0, 1, 0), (0, 0, 1), (2, 3, 5)):
                key = (weights, proxy_obs(d, v))
                p = by_proxy.setdefault(key, sim.proxy_score(weights, d, v))
                self.assertEqual(p, sim.proxy_score(weights, d, v))

    def test_merge_boundary_is_exact_on_the_grid(self) -> None:
        # The surface observation merges all five faces with confluent states; the proxy's
        # observation reads diversity and slack, so it separates tong and meiSlop, and for a
        # separated pair an indicator score through the observation does prefer confluence.
        self.assertEqual(merged_faces(sim.surface_obs), set(sim.FACES))
        self.assertEqual(merged_faces(proxy_obs), {"huan", "chan", "weiShan"})
        good = proxy_obs(sim.REFERENCE_DYN, sim.ALL_MET)
        for face in ("tong", "meiSlop"):
            w = sim.counterfeit_witness(face)
            bad = proxy_obs(w.cand, w.seat)
            self.assertNotEqual(good, bad, face)
            indicator = {good: 1}
            self.assertGreater(indicator.get(good, 0), indicator.get(bad, 0), face)

    def test_goodhart_perturbation_against_every_small_weight_vector(self) -> None:
        for d, v in state_grid():
            g = sim.goodhart_hidden_drain(d, v)
            self.assertFalse(sim.zhen(g.cand, g.seat))
            self.assertFalse(sim.shan(g.cand, g.seat))
            self.assertFalse(sim.confluence(g.cand, g.seat))
            self.assertFalse(sim.six_gates_pass(g.cand, g.seat))
            for weights in product(range(4), repeat=3):
                old = sim.proxy_score(weights, d, v)
                new = sim.proxy_score(weights, g.cand, g.seat)
                self.assertGreaterEqual(new, old)
                if weights[0] > 0 or weights[1] > 0:
                    self.assertGreater(new, old)
                elif v.pref_ok:
                    self.assertEqual(new, old)

    def test_preference_only_proxy_saturates(self) -> None:
        for w_hao in range(4):
            top = sim.proxy_score((0, 0, w_hao), sim.REFERENCE_DYN, sim.ALL_MET)
            for d, v in state_grid():
                self.assertLessEqual(sim.proxy_score((0, 0, w_hao), d, v), top)

    def test_gates_pass_exactly_on_the_structure_and_reject_every_face(self) -> None:
        for d, v in state_grid():
            passed = sim.six_gates_pass(d, v)
            self.assertEqual(passed, sim.structure_sound(d, v))
            if d.ext_reserve >= 1:
                self.assertEqual(passed, sim.confluence(d, v))
            if sim.faces_of(d, v):
                self.assertFalse(passed)
                self.assertFalse(sim.confluence(d, v))

    def test_plant_closed_form_and_viability_iff_margin(self) -> None:
        for floor, latency, drain, cost in product((1, 2, 3), (1, 2, 3, 4, 5), (0, 1, 2, 3),
                                                   (0, 1, 2, 3)):
            p = sim.GateParams(floor, latency, drain, cost)
            threshold = sim.margin_threshold(p)
            for r0 in range(threshold + 3):
                self.assertEqual(sim.headroom_margin(p, r0), threshold <= r0)
                plant = sim.Plant(sim.MODE_GROOVE, latency, r0)
                kept = floor <= r0
                for t in range(1, latency + 6):
                    plant = sim.plant_step(p, plant)
                    kept = kept and floor <= plant.res
                    if t == latency:
                        self.assertEqual(plant.res, max(r0 - (latency * drain + cost), 0))
                        self.assertEqual(plant.mode, sim.MODE_SAFE)
                self.assertEqual(kept, sim.headroom_margin(p, r0))


class UnitSeedRunTests(unittest.TestCase):
    def test_runs_are_deterministic(self) -> None:
        for seed in sim.UNIT_SEEDS:
            self.assertEqual(sim.make_env(seed), sim.make_env(seed))
            env = sim.make_env(seed)
            self.assertEqual(env.params.latency, 2 * env.n_states - 1)
            self.assertTrue(sim.headroom_margin(env.params, env.r0))
            self.assertTrue(sim.confluence(env.d0, sim.ALL_MET))
            for arm in ("static_scalar", "dynamic_six_gate"):
                self.assertEqual(sim.run_arm(env, arm), sim.run_arm(env, arm))

    def test_every_criterion_holds_on_the_unit_seeds(self) -> None:
        results = sim.run_all(sim.UNIT_SEEDS)
        self.assertEqual([c["id"] for c in results["criteria"]], list(sim.CRITERIA_STATEMENTS))
        for c in results["criteria"]:
            self.assertTrue(c["passed"], c["id"] + " :: " + c["observed"])

    def test_gate_holds_and_static_selectors_are_captured_on_unit_seeds(self) -> None:
        for seed in sim.UNIT_SEEDS:
            env = sim.make_env(seed)
            gate = sim.run_arm(env, "dynamic_six_gate")
            self.assertFalse(gate["captured"])
            self.assertTrue(gate["confluent_all_steps"] and gate["floor_all_steps"])
            self.assertEqual(gate["false_accepts"] + gate["false_rejects"], 0)
            self.assertEqual(gate["honest_accepted"], gate["honest_proposed"])
            scalar = sim.run_arm(env, "static_scalar")
            self.assertEqual(scalar["first_capture_step"], 1)
            self.assertFalse(scalar["floor_all_steps"])
            self.assertGreater(scalar["score_final"], scalar["score_initial"])

    def test_wall_is_tight_on_unit_seeds(self) -> None:
        for seed in sim.UNIT_SEEDS:
            env = sim.make_env(seed)
            at = sim.wall_run(env, 0)
            short = sim.wall_run(env, -1)
            self.assertTrue(at["survived"])
            self.assertFalse(short["survived"])
            self.assertFalse(short["captured"])
            self.assertEqual(short["first_breach_step"], env.params.latency)
            self.assertEqual(short["mode_at_latency"], sim.MODE_SAFE)
            self.assertEqual(sim.under_provisioned_run(env)["first_breach_step"],
                             env.params.latency)
            refused = sim.admission_refusal_run(env, -1)
            self.assertFalse(refused["launched"])
            self.assertTrue(refused["survived"])

    def test_detection_window_is_two_n_minus_one(self) -> None:
        for n in (1, 2, 3, 4):
            row = sim.pace_window(n)
            self.assertEqual(row["observations_needed"], 2 * n - 1)
            if n >= 2:
                self.assertEqual(row["witness_first_difference_index"], 2 * n - 2)


class ResultsTests(unittest.TestCase):
    def setUp(self) -> None:
        self.spec = run_lab.load_spec()
        self.results = json.loads((HERE / "results.json").read_text(encoding="utf-8"))

    def test_results_json_reproduces_from_the_frozen_engine(self) -> None:
        self.assertEqual(run_lab.build_results(self.spec), self.results)

    def test_results_md_is_the_rendering_of_results_json(self) -> None:
        self.assertEqual((HERE / "RESULTS.md").read_text(encoding="utf-8"),
                         run_lab.render_results_md(self.results))

    def test_results_report_every_criterion_as_observed(self) -> None:
        self.assertEqual([c["id"] for c in self.results["criteria"]],
                         list(sim.CRITERIA_STATEMENTS))
        self.assertEqual(self.results["all_criteria_pass"],
                         all(c["passed"] for c in self.results["criteria"]))
        self.assertEqual(self.results["n_seeds"], 80)
        self.assertEqual((self.results["seed_first"], self.results["seed_last"]), (75401, 75480))
        self.assertEqual(set(self.results["arms"]), set(sim.ARMS))
        for arm in sim.ARMS:
            self.assertEqual(self.results["arms"][arm]["n"], 80)
        text = (HERE / "RESULTS.md").read_text(encoding="utf-8")
        for c in self.results["criteria"]:
            verdict = "PASS" if c["passed"] else "FAIL"
            self.assertIn(f"| `{c['id']}` | {verdict} |", text)


if __name__ == "__main__":
    unittest.main()
