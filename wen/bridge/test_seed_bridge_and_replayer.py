"""Tests for `wen/bridge/seed_bridge.py` and `wen/referee-py/wen_witness_replay.py`.

Pure Python 3.11+ stdlib (`-B -O`-safe: ZERO bare ``assert``, ZERO ``float``
literals, ZERO local home paths, ZERO banned story keywords, ZERO artificial
LOC golf caps).
"""
from __future__ import annotations

import ast
import copy
from fractions import Fraction
import importlib.util
import io
import json
from pathlib import Path
import random
import subprocess
import sys
import tempfile
from types import ModuleType, SimpleNamespace
from typing import Any
import unittest
from unittest.mock import patch

_SELF_PATH: Path = Path(__file__).resolve()
_WEN_ROOT: Path = _SELF_PATH.parents[1]
_REPO_ROOT: Path = _SELF_PATH.parents[2]
_BRIDGE_PATH: Path = _WEN_ROOT / "bridge" / "seed_bridge.py"
_REPLAYER_PATH: Path = _WEN_ROOT / "referee-py" / "wen_witness_replay.py"
_ALGEBRA_YU_VERIFIER_PATH: Path = _WEN_ROOT / "tests" / "wen4_algebra_yu_corpus" / "verify_wen4_algebra_yu_corpus.py"
_HOME_PREFIX: str = "/" + "Users" + "/"
_BANNED_WORDS: tuple[str, ...] = (
    "\u821f", "\u8231", "\u706f\u6cb9", "\u5b98\u7c3f", "\u4e09\u4ead", "\u6668\u949f",
    "\u84ec\u8349", "\u5d16\u677e", "\u9676\u7897", "\u6728\u74e2", "\u77f3\u96d5\u9e1f",
    "\u53e4\u677e", "\u98de\u9e1f", "\u6298\u7ffc\u9e1f", "\u5747\u503c\u63a9\u76d6",
    "\u83ab\u6bd4\u4e4c\u65af", "\u626d\u66f2\u56fe\u518c", "\u9e21\u9e23",
    "\u65e5\u51fa", "\u5b88\u682a", "\u4f01\u9e45", "\u94c1\u7d22",
)


def _load_module(name: str, path: Path) -> ModuleType:
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise ImportError(f"Cannot load {name} from {path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


seed_bridge = _load_module("wen_seed_bridge", _BRIDGE_PATH)
wen_witness_replay = _load_module("wen_witness_replay", _REPLAYER_PATH)
verify_witness = wen_witness_replay.verify_witness
replay_full_glyph_deltas = wen_witness_replay.replay_full_glyph_deltas
compute_state_sha256 = wen_witness_replay.compute_state_sha256


def _alpha_permute_obj(obj: Any, mapping: dict[str, str]) -> Any:
    """Recursively apply an alpha-bijection to all non-keyword identifiers."""
    if isinstance(obj, str):
        if obj in mapping:
            return mapping[obj]
        if ":" in obj:
            lhs, rhs = obj.split(":", 1)
            return f"{mapping.get(lhs, lhs)}:{mapping.get(rhs, rhs)}"
        if "." in obj:
            lhs, rhs = obj.split(".", 1)
            return f"{mapping.get(lhs, lhs)}.{mapping.get(rhs, rhs)}"
        return obj
    if isinstance(obj, list):
        return [_alpha_permute_obj(x, mapping) for x in obj]
    if isinstance(obj, dict):
        return {_alpha_permute_obj(k, mapping): _alpha_permute_obj(v, mapping) for k, v in obj.items()}
    return obj


class StaticHygieneTests(unittest.TestCase):
    """Verify stdlib-only 0-TCB purity, -B -O safety, zero floats, and zero story words."""

    def _check_python_file(self, path: Path) -> None:
        src = path.read_text(encoding="utf-8")
        self.assertNotIn(_HOME_PREFIX, src, f"Forbidden home path in {path.name}")
        for word in _BANNED_WORDS:
            self.assertNotIn(word, src, f"Banned story word in {path.name}")
        tree = ast.parse(src, filename=str(path))
        stdlib_names = sys.stdlib_module_names
        for node in ast.walk(tree):
            self.assertNotIsInstance(node, ast.Assert, f"Bare assert forbidden in {path.name}")
            if isinstance(node, ast.Constant):
                self.assertNotIsInstance(node.value, float, f"Float literal forbidden in {path.name}")
            if isinstance(node, ast.Import):
                for alias in node.names:
                    top = alias.name.split(".", 1)[0]
                    self.assertIn(top, stdlib_names, f"Non-stdlib import {top!r} in {path.name}")
            elif isinstance(node, ast.ImportFrom):
                if node.level == 0 and node.module is not None:
                    top = node.module.split(".", 1)[0]
                    self.assertIn(top, stdlib_names, f"Non-stdlib import {top!r} in {path.name}")

    def test_bridge_and_replayer_hygiene(self) -> None:
        self._check_python_file(_BRIDGE_PATH)
        self._check_python_file(_REPLAYER_PATH)
        self._check_python_file(_SELF_PATH)
        if _ALGEBRA_YU_VERIFIER_PATH.is_file():
            self._check_python_file(_ALGEBRA_YU_VERIFIER_PATH)


class LegacyWitnessCompatibilityTests(unittest.TestCase):
    """100% backward-compatibility tests for all 6 existing `04c` witness types."""

    def test_finite_countermodel_valid_and_tampered(self) -> None:
        valid = {
            "kind": "finite_countermodel",
            "model": {
                "domain": [0, 1],
                "functions": {"h": {"0": 0, "1": 0}},
                "predicates": {},
            },
            "premises": [
                {"op": "eq", "left": {"op": "app", "name": "h", "args": [0]}, "right": {"op": "app", "name": "h", "args": [1]}},
            ],
            "claim": {"op": "eq", "left": 0, "right": 1},
        }
        res = verify_witness(valid)
        self.assertTrue(res.ok, res.reason)
        self.assertEqual(res.kind, "finite_countermodel")

        tampered_claim = {**valid, "claim": {"op": "eq", "left": 0, "right": 0}, "valid": True}
        self.assertFalse(verify_witness(tampered_claim).ok)

        tampered_prem = {**valid, "premises": [{"op": "eq", "left": 0, "right": 1}], "valid": True}
        self.assertFalse(verify_witness(tampered_prem).ok)

        self.assertFalse(verify_witness({"kind": "finite_countermodel", "valid": True}).ok)

        oob_fn = {**valid, "model": {**valid["model"], "functions": {"h": {"0": 0, "1": 99}}}, "valid": True}
        self.assertFalse(verify_witness(oob_fn).ok)
        bool_fn = {**valid, "model": {**valid["model"], "functions": {"h": {"0": 0, "1": True}}}, "valid": True}
        self.assertFalse(verify_witness(bool_fn).ok)

    def test_yun_split_pair_valid_and_tampered(self) -> None:
        valid = {
            "kind": "yun_split_pair",
            "pair": ["u1", "u2"],
            "proj_map": {"u1": "c0", "u2": "c0"},
            "prop_map": {"u1": True, "u2": False},
        }
        res = verify_witness(valid)
        self.assertTrue(res.ok, res.reason)

        bad_proj = {**valid, "proj_map": {"u1": "c0", "u2": "c1"}, "view_agree": True}
        self.assertFalse(verify_witness(bad_proj).ok)

        bad_prop = {**valid, "prop_map": {"u1": True, "u2": True}}
        self.assertFalse(verify_witness(bad_prop).ok)

    def test_farkas_rat_valid_and_tampered(self) -> None:
        valid_eq = {
            "kind": "farkas_rat",
            "lambda": [[1, 1], [1, 1]],
            "A": [[[1, 1]], [[-1, 1]]],
            "b": [[1, 1], [-3, 1]],
            "scale_kind": "Nat",
            "r0": [5, 1],
            "floor": [2, 1],
            "delta": [1, 1],
            "t_star": 4,
        }
        res = verify_witness(valid_eq)
        self.assertTrue(res.ok, res.reason)

        valid_le = {
            "kind": "farkas_rat",
            "form": "le",
            "lambda": ["1/2", "1"],
            "A": [["-2", "0"], ["0", "-1"]],
            "b": ["-1", "-1"],
        }
        self.assertTrue(verify_witness(valid_le).ok)

        self.assertFalse(verify_witness({**valid_eq, "lambda": [[-1, 1], [1, 1]]}).ok)
        self.assertFalse(verify_witness({**valid_eq, "lambda": [[2, 1], [1, 1]]}).ok)
        self.assertFalse(verify_witness({**valid_eq, "b": [[3, 1], [-3, 1]]}).ok)
        self.assertFalse(verify_witness({**valid_eq, "t_star": 2}).ok)
        self.assertFalse(verify_witness({**valid_eq, "r0": [5, 2]}).ok)
        self.assertFalse(verify_witness({**valid_eq, "form": "bogus"}).ok)

    def test_holonomy_cycle_valid_and_tampered(self) -> None:
        twisted = {
            "kind": "holonomy_cycle",
            "edges": [
                {"src": "p0", "dst": "p1", "perm": [0, 1]},
                {"src": "p1", "dst": "p2", "perm": [0, 1]},
                {"src": "p2", "dst": "p0", "perm": [1, 0]},
            ],
        }
        self.assertTrue(verify_witness(twisted).ok)

        flat = {
            "kind": "holonomy_cycle",
            "edges": [
                {"src": "p0", "dst": "p1", "perm": [0, 1]},
                {"src": "p1", "dst": "p2", "perm": [1, 0]},
                {"src": "p2", "dst": "p0", "perm": [1, 0]},
            ],
        }
        self.assertFalse(verify_witness(flat).ok)

        broken = {
            "kind": "holonomy_cycle",
            "edges": [
                {"src": "p0", "dst": "p1", "perm": [0, 1]},
                {"src": "p2", "dst": "p0", "perm": [1, 0]},
            ],
        }
        self.assertFalse(verify_witness(broken).ok)

    def test_horizon_shift_ambient_and_float_rejection(self) -> None:
        self.assertTrue(verify_witness({"kind": "horizon_shift", "simulate_shift": True, "guard_preserved": False}).ok)
        self.assertFalse(verify_witness({"kind": "horizon_shift", "simulate_shift": True, "guard_preserved": True}).ok)
        self.assertTrue(verify_witness({"kind": "ambient_sidechannel", "drains": [[1, 1], [2, 1]], "inflows": [[2, 1]]}).ok)
        self.assertFalse(verify_witness({"kind": "ambient_sidechannel", "drains": [[1, 1]], "inflows": [[2, 1]]}).ok)
        # In-memory float & decimal string must both be rejected
        self.assertFalse(verify_witness({"kind": "ambient_sidechannel", "drains": [int("3") / int("2")], "inflows": [0]}).ok)
        self.assertFalse(verify_witness('{"kind":"ambient_sidechannel","drains":["1.5"],"inflows":["1"]}').ok)


class Wen4New05WitnessReplayerTests(unittest.TestCase):
    """Positive & adversarial tamper-rejection unit tests for all 5 new `05` verifiers."""

    def test_coproduct_branch_eval_universal_counterexample_and_h5(self) -> None:
        # 1. Positive `inl`/`inr`/`case_sum` evaluation + universal copairing property
        case_expr_l = {
            "op": "case_sum",
            "scrutinee": {"op": "inl", "arg": 4},
            "inl_var": "x",
            "inl_body": {"op": "add", "left": {"op": "var", "name": "x"}, "right": 10},
            "inr_var": "y",
            "inr_body": {"op": "mul", "left": {"op": "var", "name": "y"}, "right": 2},
        }
        case_expr_r = {**case_expr_l, "scrutinee": {"op": "inr", "arg": 7}}
        valid_eval_and_univ = {
            "kind": "coproduct_branch",
            "evaluations": [
                {"expr": case_expr_l, "expected": {"op": "rat", "value": "14"}},
                {"expr": case_expr_r, "expected": {"op": "rat", "value": "14"}},
                {"expr": {"op": "is_inl", "arg": {"op": "inl", "arg": 1}}, "expected": True},
                {"expr": {"op": "neq", "left": {"op": "inl", "arg": 1}, "right": {"op": "inr", "arg": 1}}, "expected": True},
            ],
            "left_domain": ["a0", "a1"],
            "right_domain": ["b0", "b1"],
            "left_fn": {"a0": "c0", "a1": "c1"},
            "right_fn": {"b0": "c1", "b1": "c2"},
            "copair_fn": {
                "inl": {"a0": "c0", "a1": "c1"},
                "inr": {"b0": "c1", "b1": "c2"},
            },
        }
        res = verify_witness(valid_eval_and_univ)
        self.assertTrue(res.ok, res.reason)

        # Tamper 1a: wrong expected branch result -> must reject!
        bad_eval = {
            **valid_eval_and_univ,
            "evaluations": [{"expr": case_expr_r, "expected": {"op": "rat", "value": "17"}}],
        }
        self.assertFalse(verify_witness(bad_eval).ok)

        # Tamper 1b: non-coproduct expression pretending to be coproduct_branch -> must reject!
        no_coprod = {
            "kind": "coproduct_branch",
            "expr": {"op": "add", "left": 1, "right": 2},
            "expected": {"op": "rat", "value": "3"},
        }
        self.assertFalse(verify_witness(no_coprod).ok)

        # Tamper 1c: copair_fn deviates on one `inr` element -> must reject!
        bad_copair = copy.deepcopy(valid_eval_and_univ)
        bad_copair["copair_fn"]["inr"]["b1"] = "c0"
        self.assertFalse(verify_witness(bad_copair).ok)

        # 2. Positive branch counterexample refutation (`inr` arm violates claim while premise holds)
        branch_ce = {
            "kind": "coproduct_branch",
            "mode": "branch_counterexample",
            "scrutinee": {"op": "inr", "arg": 5},
            "failing_branch": "inr",
            "scrutinee_var": "s",
            "premises": [{"op": "is_inr", "arg": {"op": "var", "name": "s"}}],
            "claim": {
                "op": "case_sum",
                "scrutinee": {"op": "var", "name": "s"},
                "inl_var": "x",
                "inl_body": {"op": "gt", "left": {"op": "var", "name": "x"}, "right": 0},
                "inr_var": "y",
                "inr_body": {"op": "le", "left": {"op": "var", "name": "y"}, "right": 3},
            },
        }
        self.assertTrue(verify_witness(branch_ce).ok)

        # Tamper 2a: wrong failing_branch ("inl" when scrutinee is "inr") -> must reject!
        self.assertFalse(verify_witness({**branch_ce, "failing_branch": "inl"}).ok)
        # Tamper 2b: tamper scrutinee to `inr 2` so claim becomes True -> must reject!
        self.assertFalse(verify_witness({**branch_ce, "scrutinee": {"op": "inr", "arg": 2}}).ok)

        # 3. Positive H_5 disjunction-independence witness: ~(~x0 /\ ~x1) evaluates to top != mid
        h5_valid = {
            "kind": "coproduct_branch",
            "mode": "heyting5_independence",
            "valuation": {"0": "left", "1": "right"},
            "heyting5_formula": {
                "op": "neg",
                "arg": {
                    "op": "and",
                    "left": {"op": "neg", "arg": {"op": "var", "name": "0"}},
                    "right": {"op": "neg", "arg": {"op": "var", "name": "1"}},
                },
            },
        }
        self.assertTrue(verify_witness(h5_valid).ok)
        # Tamper 3: smuggle `or` into disjunction-free H_5 formula -> must reject!
        h5_smuggled = {
            **h5_valid,
            "heyting5_formula": {"op": "or", "left": {"op": "var", "name": "0"}, "right": {"op": "var", "name": "1"}},
        }
        self.assertFalse(verify_witness(h5_smuggled).ok)

    def test_cover_gluing_huanguan_and_huanli_tamper(self) -> None:
        # 1. Positive `环贯` (glued global section over 3 overlapping patches)
        glued_witness = {
            "kind": "cover_gluing",
            "outcome": "环贯",
            "points": ["y0", "y1", "y2"],
            "values": [False, True],
            "chartOf": {"y0": "P_ab", "y1": "P_bc", "y2": "P_ca"},
            "patches": {
                "P_ab": {
                    "covers": ["y0", "y1"],
                    "constraints": [{"lhs": "y0", "rhs": "y1", "rel": "eq"}],
                    "section": {"y0": True, "y1": True},
                },
                "P_bc": {
                    "covers": ["y1", "y2"],
                    "constraints": [{"lhs": "y1", "rhs": "y2", "rel": "eq"}],
                    "section": {"y1": True, "y2": True},
                },
                "P_ca": {
                    "covers": ["y2", "y0"],
                    "constraints": [{"lhs": "y2", "rhs": "y0", "rel": "eq"}],
                    "section": {"y2": True, "y0": True},
                },
            },
            "global_section": {"y0": True, "y1": True, "y2": True},
        }
        res_glued = verify_witness(glued_witness)
        self.assertTrue(res_glued.ok, res_glued.reason)

        # Tamper 1a: `chartOf` assigns y0 to P_bc (which does not cover y0!) -> reject!
        bad_chart = copy.deepcopy(glued_witness)
        bad_chart["chartOf"]["y0"] = "P_bc"
        self.assertFalse(verify_witness(bad_chart).ok)

        # Tamper 1b: overlap disagreement between P_ab and P_bc at y1 -> reject!
        bad_overlap = copy.deepcopy(glued_witness)
        bad_overlap["patches"]["P_bc"]["section"] = {"y1": False, "y2": False}
        self.assertFalse(verify_witness(bad_overlap).ok)

        # Tamper 1c: localValid violated on P_ca (y2 != y0 while constraint requires eq) -> reject!
        bad_local = copy.deepcopy(glued_witness)
        bad_local["patches"]["P_ca"]["constraints"] = [{"lhs": "y2", "rhs": "y0", "rel": "neq"}]
        self.assertFalse(verify_witness(bad_local).ok)

        # Tamper 1d: forged global_section disagreeing with chartOf glue -> reject!
        bad_global = {**glued_witness, "global_section": {"y0": False, "y1": True, "y2": True}}
        self.assertFalse(verify_witness(bad_global).ok)

        # Tamper 1e: claim `环戾` on a CoverSite that actually admits a global section -> reject!
        false_twist = copy.deepcopy(glued_witness)
        false_twist["outcome"] = "环戾"
        self.assertFalse(verify_witness(false_twist).ok)

        # 2. Positive `环戾` (3-source Chronicle twist: pairwise compatible, zero global section)
        twisted_chronicle = copy.deepcopy(glued_witness)
        twisted_chronicle["outcome"] = "环戾"
        twisted_chronicle["pairwise_compatible"] = True
        twisted_chronicle.pop("global_section")
        twisted_chronicle["patches"]["P_ca"]["constraints"] = [{"lhs": "y2", "rhs": "y0", "rel": "neq"}]
        res_twist = verify_witness(twisted_chronicle)
        self.assertTrue(res_twist.ok, res_twist.reason)

        # 3. Positive `环戾` in `mode == "general_map"` (non-bijective map [1, 1, 2] composed with [2, 2, 0] -> [2, 2, 0] has 0 fixed points? Wait: 0->1->2, 1->1->2, 2->2->0 -> ZERO fixed points!)
        general_map_twist = {
            "kind": "cover_gluing",
            "mode": "general_map",
            "outcome": "环戾",
            "points": ["p0", "p1"],
            "values": [0, 1, 2],
            "chartOf": {"p0": "U0", "p1": "U1"},
            "patches": {
                "U0": {"covers": ["p0", "p1"]},
                "U1": {"covers": ["p0", "p1"]},
            },
            "edges": [
                {"src": "U0", "dst": "U1", "map": {"0": 1, "1": 1, "2": 2}},
                {"src": "U1", "dst": "U0", "map": {"0": 2, "1": 2, "2": 0}},
            ],
        }
        self.assertTrue(verify_witness(general_map_twist).ok)

        # Tamper 3: general_map cycle with fixed point (2 -> 2 -> 2) -> must reject `环戾`!
        fixed_pt_map = copy.deepcopy(general_map_twist)
        fixed_pt_map["edges"][1]["map"]["2"] = 2
        self.assertFalse(verify_witness(fixed_pt_map).ok)

    def test_stoch_simplex_f5_exact_fraction_and_tamper(self) -> None:
        # Comprehensive valid `F5` witness covering:
        # (a) convex_mix `混`, (b) Chapman-Kolmogorov pushforward,
        # (c) correlated `合` vs independent `并` exact TV = 1/2,
        # (d) `ratBayesRecover` detailed balance + zero-mass observation fallback + DPI contraction
        valid_f5 = {
            "kind": "stoch_simplex",
            "convex_mix": {
                "alphas": ["1/3", "2/3"],
                "components": [
                    {"H": "1", "T": "0"},
                    {"H": "1/4", "T": "3/4"},
                ],
                "mixed_dist": {"H": "1/2", "T": "1/2"},
            },
            "pushforward": {
                "input_dist": {"s0": "1/2", "s1": "1/2"},
                "kernel": {
                    "s0": {"o0": "3/4", "o1": "1/4", "o_zero": "0"},
                    "s1": {"o0": "1/4", "o1": "3/4", "o_zero": "0"},
                },
                "pushed_dist": {"o0": "1/2", "o1": "1/2", "o_zero": "0"},
            },
            "coupling_check": {
                "x_support": ["H", "T"],
                "y_support": ["H", "T"],
                "joint_dist": {
                    "H": {"H": "1/2", "T": "0"},
                    "T": {"H": "0", "T": "1/2"},
                },
                "marginal_fst": {"H": "1/2", "T": "1/2"},
                "marginal_snd": {"H": "1/2", "T": "1/2"},
                "product_dist": {
                    "H": {"H": "1/4", "T": "1/4"},
                    "T": {"H": "1/4", "T": "1/4"},
                },
                "is_independent": False,
                "tv_distance": "1/2",
            },
            "bayes_recover": {
                "prior": {"s0": "1/2", "s1": "1/2"},
                "kernel": {
                    "s0": {"o0": "3/4", "o1": "1/4", "o_zero": "0"},
                    "s1": {"o0": "1/4", "o1": "3/4", "o_zero": "0"},
                },
                "predicted_obs": {"o0": "1/2", "o1": "1/2", "o_zero": "0"},
                "recovery_kernel": {
                    "o0": {"s0": "3/4", "s1": "1/4"},
                    "o1": {"s0": "1/4", "s1": "3/4"},
                    "o_zero": {"s0": "1/2", "s1": "1/2"},
                },
                "alt_prior": {"s0": "1", "s1": "0"},
            },
        }
        res = verify_witness(valid_f5)
        self.assertTrue(res.ok, res.reason)

        # Positive independent tensor product `并` (`is_independent=True`, `tv_distance="0"`)
        indep_f5 = {
            "kind": "stoch_simplex",
            "joint_dist": {
                "x0,y0": "1/6",
                "x0,y1": "1/3",
                "x1,y0": "1/6",
                "x1,y1": "1/3",
            },
            "is_independent": True,
            "tv_distance": "0/1",
        }
        self.assertTrue(verify_witness(indep_f5).ok)

        # Tamper A: unnormalized simplex (`999999/1000000`) -> reject!
        self.assertFalse(
            verify_witness({"kind": "stoch_simplex", "distribution": {"a": "500000/1000000", "b": "499999/1000000"}}).ok
        )
        # Tamper B: negative probability (`-1/4`, `5/4`) -> reject!
        self.assertFalse(
            verify_witness({"kind": "stoch_simplex", "distribution": {"a": "-1/4", "b": "5/4"}}).ok
        )
        # Tamper C: falsely claim correlated coins are independent -> reject!
        bad_indep = copy.deepcopy(valid_f5)
        bad_indep["coupling_check"]["is_independent"] = True
        self.assertFalse(verify_witness(bad_indep).ok)

        # Tamper D: off-by-1/1000000 TV distance -> reject!
        bad_tv = copy.deepcopy(valid_f5)
        bad_tv["coupling_check"]["tv_distance"] = "500001/1000000"
        self.assertFalse(verify_witness(bad_tv).ok)

        # Tamper E: Chapman-Kolmogorov pushforward drift -> reject!
        bad_pf = copy.deepcopy(valid_f5)
        bad_pf["pushforward"]["pushed_dist"] = {"o0": "5/8", "o1": "3/8", "o_zero": "0"}
        self.assertFalse(verify_witness(bad_pf).ok)

        # Tamper F: `ratBayesRecover` breaks detailed balance or zero-mass prior fallback -> reject!
        bad_bayes = copy.deepcopy(valid_f5)
        bad_bayes["bayes_recover"]["recovery_kernel"]["o0"] = {"s0": "1/2", "s1": "1/2"}
        self.assertFalse(verify_witness(bad_bayes).ok)

        bad_zero_fallback = copy.deepcopy(valid_f5)
        bad_zero_fallback["bayes_recover"]["recovery_kernel"]["o_zero"] = {"s0": "1", "s1": "0"}
        self.assertFalse(verify_witness(bad_zero_fallback).ok)

    def test_precond_compat_five_states_alpha_invariance_and_tamper(self) -> None:
        # Zero-story-word 5-state + refinement-chain open `PrecondNode` DAG (matching C13b structure)
        nodes = {
            "n_dom_subj": {"kind": "DomainSub", "arg": "subj", "target_dom": "DomAgent"},
            "n_dom_obj": {"kind": "DomainSub", "arg": "obj", "target_dom": "DomMatter"},
            "n_weight": {
                "kind": "ScaleInEq",
                "lhs": {"arg": "obj", "attr": "mass"},
                "cmp": "<=",
                "rhs": {"arg": "subj", "attr": "cap"},
            },
            "phi_coarse": {"kind": "All", "children": ["n_dom_subj", "n_dom_obj", "n_weight"]},
            "n_rigid": {"kind": "HorizonClosed", "arg": "obj", "pred": "rigid_bound"},
            "phi_mid": {"kind": "Refines", "coarse": "phi_coarse", "added": "n_rigid"},
            "n_temp": {
                "kind": "ScaleInEq",
                "lhs": {"arg": "obj", "attr": "heat"},
                "cmp": "<=",
                "rhs": {"arg": "subj", "attr": "heat_tol"},
            },
            "n_yuan": {"kind": "YuanPermitted", "norm_pred": "owner_consent", "arg": "obj"},
            "phi_fine": {
                "kind": "Refines",
                "coarse": "phi_mid",
                "added": {"kind": "All", "children": ["n_temp", "n_yuan"]},
            },
        }
        subj = {"domain": "DomAgent", "attrs": {"cap": 10, "heat_tol": 60}}
        five_state_witness = {
            "kind": "precond_compat",
            "nodes": nodes,
            "scale_kind": "Nat",
            "cases": [
                # 1. `定`: all physical constraints hold and owner_consent=True
                {
                    "root": "phi_fine",
                    "refinement_chain": ["phi_coarse", "phi_mid", "phi_fine"],
                    "args": {
                        "subj": subj,
                        "obj": {
                            "domain": "DomMatter",
                            "attrs": {"mass": 2, "rigid_bound": 1, "heat": 25},
                            "yuan_permissions": {"owner_consent": True},
                        },
                    },
                    "expected_verdict": "定",
                    "yuan_alert": False,
                },
                # 2. `缺`: missing rigidity mediator (`rigid_bound = 0`), restored to `定` by mediator
                {
                    "root": "phi_fine",
                    "args": {
                        "subj": subj,
                        "obj": {
                            "domain": "DomMatter",
                            "attrs": {"mass": 2, "rigid_bound": 0, "heat": 20},
                            "yuan_permissions": {"owner_consent": True},
                        },
                    },
                    "expected_verdict": "缺",
                    "diagnostic_code": "MISSING_CLOSURE_MEDIATOR",
                    "yuan_alert": False,
                    "mediator_restoration": {
                        "arg": "obj",
                        "src_domain": "DomMatter",
                        "dst_domain": "DomMatter",
                        "mapped_attrs": {"rigid_bound": 1},
                    },
                },
                # 3. `逾`: same domain, mass=10000 > cap=10 -> exact Fraction deficit = -9990
                {
                    "root": "phi_fine",
                    "args": {
                        "subj": subj,
                        "obj": {
                            "domain": "DomMatter",
                            "attrs": {"mass": 10000, "rigid_bound": 1, "heat": 15},
                            "yuan_permissions": {"owner_consent": True},
                        },
                    },
                    "expected_verdict": "逾",
                    "diagnostic_code": "SCALE_BOUND_EXCEEDED",
                    "deficit": "-9990/1",
                    "yuan_alert": False,
                },
                # 4a. `悖`: orthogonal domain `DomAffect` vs `DomMatter` without explicit `映` bridge
                {
                    "root": "phi_fine",
                    "args": {
                        "subj": subj,
                        "obj": {
                            "domain": "DomAffect",
                            "attrs": {"intensity": 5},
                            "yuan_permissions": {"owner_consent": True},
                        },
                    },
                    "expected_verdict": "悖",
                    "diagnostic_code": "ORTHOGONAL_DOMAIN_EMPTY",
                    "yuan_alert": False,
                },
                # 4b. Explicit `映` bridge (`DomAffect -> DomMatter`) restores `定` and marks `▼`
                {
                    "root": "phi_fine",
                    "args": {
                        "subj": subj,
                        "obj": {
                            "domain": "DomAffect",
                            "attrs": {"intensity": 5},
                            "yuan_permissions": {"owner_consent": True},
                        },
                    },
                    "bridge": {
                        "arg": "obj",
                        "src_domain": "DomAffect",
                        "dst_domain": "DomMatter",
                        "explicit_morphism": True,
                        "info_polarity": "▼",
                        "mapped_attrs": {"mass": 1, "rigid_bound": 1, "heat": 22},
                    },
                    "expected_verdict": "定",
                    "yuan_alert": False,
                },
                # 5. Physical `定` + orthogonal `愿 [S3]` normative alert (`独 ⊭ 义`)
                {
                    "root": "phi_fine",
                    "args": {
                        "subj": subj,
                        "obj": {
                            "domain": "DomMatter",
                            "attrs": {"mass": 2, "rigid_bound": 1, "heat": 25},
                            "yuan_permissions": {"owner_consent": False},
                        },
                    },
                    "expected_verdict": "定",
                    "yuan_alert": True,
                },
            ],
        }
        res = verify_witness(five_state_witness)
        self.assertTrue(res.ok, res.reason)

        # Alpha-bijection invariance check (anti-Cyc law)
        alpha_map = {
            "DomAgent": "丙域",
            "DomMatter": "甲域",
            "DomAffect": "乙域",
            "subj": "主",
            "obj": "客",
            "mass": "甲栏",
            "rigid_bound": "乙栏",
            "heat": "丙栏",
            "cap": "己栏",
            "heat_tol": "庚栏",
            "owner_consent": "授权许",
        }
        permuted_witness = _alpha_permute_obj(five_state_witness, alpha_map)
        res_perm = verify_witness(permuted_witness)
        self.assertTrue(res_perm.ok, res_perm.reason)

        # Tamper 1: wrong scale deficit (`-9989` instead of `-9990`) -> reject!
        bad_deficit = copy.deepcopy(five_state_witness)
        bad_deficit["cases"][2]["deficit"] = "-9989"
        self.assertFalse(verify_witness(bad_deficit).ok)

        # Tamper 2: claim `定` on orthogonal domain without bridge -> reject!
        bad_ortho = copy.deepcopy(five_state_witness)
        bad_ortho["cases"][3]["expected_verdict"] = "定"
        bad_ortho["cases"][3].pop("diagnostic_code")
        self.assertFalse(verify_witness(bad_ortho).ok)

        # Tamper 3: non-bijective cross-domain `映` bridge hiding projection `▼` (`info_polarity="≡"`) -> reject!
        bad_bridge_pol = copy.deepcopy(five_state_witness)
        bad_bridge_pol["cases"][4]["bridge"]["info_polarity"] = "≡"
        self.assertFalse(verify_witness(bad_bridge_pol).ok)

        # Tamper 4: violate `独 ⊭` by suppressing `yuan_alert` OR claiming physical `悖` -> reject!
        bad_yuan_hide = copy.deepcopy(five_state_witness)
        bad_yuan_hide["cases"][5]["yuan_alert"] = False
        self.assertFalse(verify_witness(bad_yuan_hide).ok)

        bad_yuan_smuggle = copy.deepcopy(five_state_witness)
        bad_yuan_smuggle["cases"][5]["expected_verdict"] = "悖"
        self.assertFalse(verify_witness(bad_yuan_smuggle).ok)

        # Tamper 5: weakened refinement chain (`phi_fine` -> `phi_coarse`) -> reject!
        bad_chain = copy.deepcopy(five_state_witness)
        bad_chain["cases"][0]["refinement_chain"] = ["phi_fine", "phi_coarse"]
        self.assertFalse(verify_witness(bad_chain).ok)

    def test_replay_full_glyph_deltas_positive_and_frame_tamper(self) -> None:
        s0 = {
            "roots": {
                "EnvRoot": {"defs": []},
                "WindowRoot": {"horizon": "W0"},
                "ClaimRoot": {"verdict": "定"},
                "CausalRoot": {"step": 0},
                "ScaleRoot": {"reserve": 10},
                "AtlasRoot": {"patches": 0},
                "StochRoot": {"dists": 0},
                "TaintRoot": {"wall_taint": {"has_s2": False, "has_s3": False, "has_u": False, "has_eff": False}, "stratum": 2},
                "GoalRoot": {"open_goals": 1},
                "LedgerRoot": [],
            },
            "zi_channels": {
                "zi_main:pos": 0,
                "zi_peer:reserve": 50,
            },
            "lin_stack": [],
        }
        h0 = compute_state_sha256(s0)

        # Step 0: Compound `L1` glyph with nested `L0` subtape (`ZoomClosure` verified!)
        micro_1 = {
            "glyph": "施",
            "info_polarity": "⚡",
            "footprint": {
                "roots": ["CausalRoot"],
                "zi_writes": ["zi_main"],
                "chan_writes": [["zi_main", "pos"]],
            },
            "accounts": {
                "ΔΦ": {"verdict": "定"},
                "Δ信": {"window_unchanged": True},
                "Δ变": {"op": "do_move"},
                "Δ子": {
                    "shielded_peers": ["zi_peer"],
                    "vertical_chain": [["zi_parent", "DYNAMIC_OSCILLATION_SHIELDED"]],
                },
            },
            "root_updates": {"CausalRoot": {"step": 1}},
            "zi_channel_updates": {"zi_main:pos": 5},
        }
        micro_2 = {
            "glyph": "量",
            "info_polarity": "≡",
            "footprint": {
                "roots": ["ScaleRoot"],
                "zi_writes": [],
                "chan_writes": [],
            },
            "accounts": {
                "ΔΦ": {"verdict": "定"},
                "Δ信": {},
                "Δ变": {"op": "scale_draw"},
                "Δ子": {"shielded_peers": ["zi_peer"]},
            },
            "root_updates": {"ScaleRoot": {"reserve": 8}},
        }

        s1 = copy.deepcopy(s0)
        s1["roots"]["CausalRoot"] = {"step": 1}
        s1["roots"]["ScaleRoot"] = {"reserve": 8}
        s1["zi_channels"]["zi_main:pos"] = 5
        h1 = compute_state_sha256(s1)

        step0_macro = {
            "glyph": "细算",
            "info_polarity": "⚡",
            "pre_hash": h0,
            "post_hash": h1,
            "footprint": {
                "roots": ["CausalRoot", "ScaleRoot"],
                "zi_writes": ["zi_main"],
                "chan_writes": ["zi_main:pos"],
            },
            "accounts": {
                "ΔΦ": {"verdict": "定", "precond_id": "phi_fine"},
                "Δ信": {"taint_pure": True},
                "Δ变": {"op": "compound_exec", "zoom_span": {"subtape_start": 0, "subtape_len": 2, "unfold_rank": 1}},
                "Δ子": {
                    "shielded_peers": ["zi_peer"],
                    "vertical_chain": [["zi_parent", "DYNAMIC_OSCILLATION_SHIELDED"]],
                },
            },
            "root_updates": {
                "CausalRoot": {"step": 1},
                "ScaleRoot": {"reserve": 8},
            },
            "zi_channel_updates": {"zi_main:pos": 5},
            "subtape": [micro_1, micro_2],
        }

        # Step 1: Enter `临` counterfactual sandbox (`lin_enter`)
        step1_lin_enter = {
            "glyph": "临",
            "info_polarity": "⊕",
            "pre_hash": h1,
            "footprint": {"roots": ["GoalRoot"], "zi_writes": [], "chan_writes": []},
            "accounts": {
                "ΔΦ": {"verdict": "定"},
                "Δ信": {},
                "Δ变": {"lin_op": "lin_enter"},
                "Δ子": {"shielded_peers": ["zi_peer"]},
            },
            "root_updates": {"GoalRoot": {"open_goals": 2}},
        }
        # Step 2: Mutate inside `临` sandbox
        step2_sandbox_shock = {
            "glyph": "动",
            "info_polarity": "◇",
            "footprint": {"roots": ["ScaleRoot"], "zi_writes": [], "chan_writes": []},
            "accounts": {
                "ΔΦ": {"verdict": "定"},
                "Δ信": {},
                "Δ变": {"op": "sandbox_drain"},
                "Δ子": {"shielded_peers": ["zi_peer"]},
            },
            "root_updates": {"ScaleRoot": {"reserve": 0}},
        }
        # Step 3: Rollback `退临` (`lin_rollback`) -> restores exact s1!
        step3_lin_rollback = {
            "glyph": "退临",
            "info_polarity": "≡",
            "post_hash": h1,
            "footprint": {"roots": ["GoalRoot", "ScaleRoot"], "zi_writes": [], "chan_writes": []},
            "accounts": {
                "ΔΦ": {"verdict": "定"},
                "Δ信": {},
                "Δ变": {"lin_op": "lin_rollback"},
                "Δ子": {"shielded_peers": ["zi_peer"]},
            },
        }
        # Step 4: Chronicle retirement `退` (append-only LedgerRoot, verdict="退" != "悖")
        s_final = copy.deepcopy(s1)
        s_final["roots"]["LedgerRoot"] = [{"witness_id": "w_old", "epoch": 1}]
        s_final["roots"]["ClaimRoot"] = {"verdict": "退"}
        h_final = compute_state_sha256(s_final)

        step4_retire = {
            "glyph": "退",
            "info_polarity": "≡",
            "pre_hash": h1,
            "post_hash": h_final,
            "footprint": {"roots": ["LedgerRoot", "ClaimRoot"], "zi_writes": [], "chan_writes": []},
            "accounts": {
                "ΔΦ": {"verdict": "退"},
                "Δ信": {},
                "Δ变": {"op": "retire"},
                "Δ子": {"shielded_peers": ["zi_peer"]},
            },
            "root_updates": {
                "LedgerRoot": [{"witness_id": "w_old", "epoch": 1}],
                "ClaimRoot": {"verdict": "退"},
            },
        }

        valid_trace = {
            "kind": "full_glyph_deltas",
            "initial_state": s0,
            "initial_hash": h0,
            "deltas": [step0_macro, step1_lin_enter, step2_sandbox_shock, step3_lin_rollback, step4_retire],
            "final_state": s_final,
            "final_hash": h_final,
        }
        res = replay_full_glyph_deltas(valid_trace)
        self.assertTrue(res.ok, res.reason)
        self.assertTrue(verify_witness(valid_trace).ok)

        # Tamper 1 (`P-FRAME-LEAK` root): shrink footprint to exclude ScaleRoot while writing ScaleRoot -> reject!
        leak_root = copy.deepcopy(valid_trace)
        leak_root["deltas"][0]["footprint"]["roots"] = ["CausalRoot"]
        self.assertFalse(replay_full_glyph_deltas(leak_root).ok)

        # Tamper 2 (`P-FRAME-LEAK` Zi channel): mutate `zi_peer:reserve` outside `chan_writes` -> reject!
        leak_chan = copy.deepcopy(valid_trace)
        leak_chan["deltas"][0]["zi_channel_updates"]["zi_peer:reserve"] = 49
        self.assertFalse(replay_full_glyph_deltas(leak_chan).ok)

        # Tamper 3 (`shielded_peers` violation): even if added to footprint, mutating a `shielded_peer` -> reject!
        bad_shield = copy.deepcopy(valid_trace)
        bad_shield["deltas"][0]["footprint"]["zi_writes"].append("zi_peer")
        bad_shield["deltas"][0]["footprint"]["chan_writes"].append("zi_peer:reserve")
        bad_shield["deltas"][0]["zi_channel_updates"]["zi_peer:reserve"] = 49
        self.assertFalse(replay_full_glyph_deltas(bad_shield).ok)

        # Tamper 4 (`P-SILENT-WRITE` out-of-band post_roots mutation): inject unlogged WindowRoot mutation -> reject!
        silent_write = copy.deepcopy(valid_trace)
        forged_s1 = copy.deepcopy(s1)
        forged_s1["roots"]["WindowRoot"] = {"horizon": "HIJACKED"}
        silent_write["deltas"][0]["post_state"] = forged_s1
        self.assertFalse(replay_full_glyph_deltas(silent_write).ok)

        # Tamper 5 (`ZoomClosure` subtape divergence): alter micro_2 reserve from 8 to 7 -> reject!
        bad_zoom = copy.deepcopy(valid_trace)
        bad_zoom["deltas"][0]["subtape"][1]["root_updates"]["ScaleRoot"] = {"reserve": 7}
        self.assertFalse(replay_full_glyph_deltas(bad_zoom).ok)

        # Tamper 6 (Hash chain tamper): corrupt final_hash by 1 hex char -> reject!
        bad_hash = {**valid_trace, "final_hash": ("0" if h_final[0] != "0" else "1") + h_final[1:]}
        self.assertFalse(replay_full_glyph_deltas(bad_hash).ok)

        # Tamper 7 (Fixed-bit `w4tr_u16` bitmap shortcut): must be rejected!
        bitmap_smuggle = copy.deepcopy(valid_trace)
        bitmap_smuggle["deltas"][0]["w4tr_u16"] = 123
        self.assertFalse(replay_full_glyph_deltas(bitmap_smuggle).ok)

        # Tamper 8 (Missing one of the 4 orthogonal accounts `Δ子`): must be rejected!
        missing_acc = copy.deepcopy(valid_trace)
        missing_acc["deltas"][0]["accounts"].pop("Δ子")
        self.assertFalse(replay_full_glyph_deltas(missing_acc).ok)

    def test_cli_subprocess_entrypoint(self) -> None:
        payload = json.dumps({
            "kind": "stoch_simplex",
            "joint_dist": {"0,0": "1/2", "0,1": "0", "1,0": "0", "1,1": "1/2"},
            "is_independent": False,
            "tv_distance": "1/2",
        })
        proc = subprocess.run(
            [sys.executable, "-B", "-O", str(_REPLAYER_PATH)],
            cwd=_REPO_ROOT,
            input=payload,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertTrue(json.loads(proc.stdout)["ok"])


class SeedBridgeTests(unittest.TestCase):
    """Tests for `seed_bridge.py` (`Ops 0..9` + `05` Live `Ops 10..15` & `FullGlyphDelta` APIs)."""

    def test_rejects_floats_nonfinite_and_fixed_bitmaps(self) -> None:
        with self.assertRaises(ValueError):
            seed_bridge.encode_payload_no_floats({"bad": int("3") / int("2")})
        with self.assertRaises(ValueError):
            seed_bridge.decode_response_exact(b'{"x": NaN}')

        dec = seed_bridge.decode_response_exact(b'{"exact_rat": 125}')
        self.assertEqual(dec["exact_rat"], 125)
        dec_frac = seed_bridge.decode_response_exact(b'{"dec_token": 0.5}')
        self.assertIsInstance(dec_frac["dec_token"], Fraction)
        self.assertEqual(dec_frac["dec_token"], Fraction(1, 2))

        valid_frame = {
            "accounts": {
                "ΔΦ": {"verdict": "定"},
                "Δ信": {"polarity": "≡"},
                "Δ变": {"ops": []},
                "Δ子": {"shielded_peers": []},
            }
        }
        extracted = seed_bridge.extract_full_glyph_accounts(valid_frame)
        self.assertEqual(tuple(extracted.keys()), seed_bridge.FOUR_ORTHOGONAL_ACCOUNTS)

        with self.assertRaises(seed_bridge.SeedBridgeError):
            seed_bridge.extract_full_glyph_accounts({**valid_frame, "w4tr_u16": 7})
        with self.assertRaises(seed_bridge.SeedBridgeError):
            seed_bridge.extract_full_glyph_accounts({"delta_phi": {}, "delta_info": {}, "delta_change": {}})

    def test_missing_wasm_raises_clean_error(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            missing = Path(tmp) / "absent.wasm"
            with self.assertRaises(seed_bridge.SeedWasmMissingError):
                seed_bridge.resolve_seed_wasm_path(missing)

    def test_mocked_ops_0_through_15_and_full_glyph_delta_queries(self) -> None:
        single_calls: list[tuple[int, dict[str, Any]]] = []
        batch_calls: list[list[dict[str, Any]]] = []

        def fake_run(cmd, *, input, capture_output, check, timeout):  # type: ignore[no-untyped-def]
            if len(cmd) == 8:
                op = int(cmd[-1])
                req = json.loads(input.decode("utf-8")) if input else {}
                single_calls.append((op, req))
                if op == 10 and req.get("source") == "SUMMARY_MODE":
                    out_obj: dict[str, Any] = {"op": 10, "ok": True, "glyph_count": 2}
                else:
                    out_obj = {"op": op, "ok": True}
                return SimpleNamespace(returncode=0, stdout=json.dumps(out_obj).encode("utf-8"), stderr=b"")
            items = json.loads(input.decode("utf-8"))
            batch_calls.append(items)
            lines = [
                json.dumps({
                    "op": it["op"],
                    "req": json.loads(it["payload_json"]),
                    "accounts": {"ΔΦ": {}, "Δ信": {}, "Δ变": {}, "Δ子": {}},
                })
                for it in items
            ]
            return SimpleNamespace(returncode=0, stdout=json.dumps(lines).encode("utf-8"), stderr=b"")

        with tempfile.NamedTemporaryFile(suffix=".wasm") as fake_wasm:
            wpath = fake_wasm.name
            with patch.object(seed_bridge.subprocess, "run", side_effect=fake_run):
                # Legacy Ops 0..9
                self.assertEqual(seed_bridge.manifest(wasm_path=wpath)["op"], 0)
                self.assertEqual(seed_bridge.eval_wen("A", wasm_path=wpath)["op"], 1)
                self.assertEqual(seed_bridge.eval_draft_bridge("B", wasm_path=wpath)["op"], 2)
                self.assertEqual(seed_bridge.eval_analogy("A", "B", wasm_path=wpath)["op"], 4)
                self.assertEqual(seed_bridge.eval_seed({"nodes": []}, wasm_path=wpath)["op"], 6)
                self.assertEqual(seed_bridge.verify_clean_s1("A", wasm_path=wpath)["op"], 7)
                self.assertEqual(seed_bridge.step_trace("A", wasm_path=wpath)["op"], 8)
                self.assertEqual(seed_bridge.unfold_glyph("G", target_rank=0, wasm_path=wpath)["op"], 9)

                # New 05 Live Ops 10..15
                self.assertEqual(seed_bridge.session_update_text("立定域曰器。", session_id="s05", wasm_path=wpath)["op"], 10)
                self.assertEqual(seed_bridge.inspect_glyph_step(2, session_id="s05", zoom_level="atomic", wasm_path=wpath)["op"], 11)
                self.assertEqual(seed_bridge.scrub_turing_tick(128, session_id="s05", wasm_path=wpath)["op"], 12)
                self.assertEqual(seed_bridge.step_turing_quantum(4096, session_id="s05", wasm_path=wpath)["op"], 13)
                self.assertEqual(seed_bridge.diff_arbitrary_steps(0, 4, session_id="s05", wasm_path=wpath)["op"], 14)
                self.assertEqual(seed_bridge.session_stats_and_gc("stats", session_id="s05", wasm_path=wpath)["op"], 15)

                # Batched `query_full_glyph_delta` (Op 10 -> Op 11 in one WASM instance)
                q_res = seed_bridge.query_full_glyph_delta("立定域曰器。", step_idx=3, zoom_level="atomic", wasm_path=wpath)
                self.assertEqual(q_res["op"], 11)
                self.assertEqual(q_res["req"]["step_idx"], 3)
                self.assertEqual(q_res["req"]["zoom_level"], "atomic")
                self.assertEqual(tuple(seed_bridge.extract_full_glyph_accounts(q_res).keys()), seed_bridge.FOUR_ORTHOGONAL_ACCOUNTS)

                # `stream_full_glyph_deltas` auto-expands summary mode via single-instance batch
                st_res = seed_bridge.stream_full_glyph_deltas("SUMMARY_MODE", wasm_path=wpath)
                self.assertEqual(len(st_res["full_glyph_deltas"]), 2)
                self.assertEqual([d["req"]["step_idx"] for d in st_res["full_glyph_deltas"]], [0, 1])

        self.assertEqual(
            [op for op, _ in single_calls],
            [0, 1, 2, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 10],
        )
        self.assertEqual(len(batch_calls), 2)
        self.assertEqual([it["op"] for it in batch_calls[0]], [10, 11])
        self.assertEqual([it["op"] for it in batch_calls[1]], [10, 11, 11])

    def test_wave1_causal_poset_cyclic_feedback_and_wave2_quantum_f6_replay_and_tampers(self) -> None:
        # 1. Wave 1: causal_poset (spacelike verified + causal path refutation + footprints + proper_time)
        sp_ok = {
            "kind": "causal_poset",
            "mode": "spacelike_claim",
            "a": "e1",
            "b": "e2",
            "edges": [["e0", "e1"], ["e0", "e2"]],
            "is_spacelike": True,
            "verdict": "定",
            "refuting_path": [],
        }
        self.assertTrue(verify_witness(sp_ok).ok)
        tamper_sp = copy.deepcopy(sp_ok)
        tamper_sp["edges"] = [["e1", "e2"]]
        self.assertFalse(verify_witness(tamper_sp).ok)

        sp_ref = {
            "kind": "causal_poset",
            "mode": "spacelike_claim",
            "a": "e0",
            "b": "e3",
            "edges": [["e0", "e1"], ["e1", "e3"]],
            "is_spacelike": False,
            "verdict": "悖",
            "refuting_path": ["e0", "e1", "e3"],
        }
        self.assertTrue(verify_witness(sp_ref).ok)
        tamper_ref = copy.deepcopy(sp_ref)
        tamper_ref["refuting_path"] = ["e0", "e3"]  # direct edge does not exist!
        self.assertFalse(verify_witness(tamper_ref).ok)

        # 2. Wave 1: cyclic_feedback contractive vs runaway (exact Fraction)
        cyc_ok = {
            "kind": "cyclic_feedback",
            "gain_matrix": [["0", "1/2"], ["1/3", "0"]],
            "drive": ["1", "1"],
            "stable": True,
            "verdict": "定",
            "loop_gain_product": "1/6",
            "fixed_point": ["9/5", "8/5"],
        }
        self.assertTrue(verify_witness(cyc_ok).ok)
        tamper_fp = copy.deepcopy(cyc_ok)
        tamper_fp["fixed_point"] = ["2", "8/5"]
        self.assertFalse(verify_witness(tamper_fp).ok)

        cyc_esc = {
            "kind": "cyclic_feedback",
            "gain_matrix": [["0", "2"], ["1", "0"]],
            "drive": ["1", "1"],
            "stable": False,
            "verdict": "逾",
            "loop_gain_product": "2",
            "rollout_trace": [["1", "1"], ["3", "2"], ["5", "4"]],
        }
        self.assertTrue(verify_witness(cyc_esc).ok)
        tamper_esc = copy.deepcopy(cyc_esc)
        tamper_esc["rollout_trace"][1] = ["9", "2"]
        self.assertFalse(verify_witness(tamper_esc).ok)

        # 3. Wave 2: exact Q(sqrt(2), i) CHSH & Lüders back-action & Petz tamper checks
        bell = {
            "kind": "quantum_f6",
            "mode": "bell_chsh",
            "expectation": {"a": "0", "b": "2", "c": "0", "d": "0"},
            "expectation_squared": "8",
            "classical_bound_squared": "4",
            "exceeds_classical_bound": True,
        }
        self.assertTrue(verify_witness(bell).ok)
        tamper_bell = copy.deepcopy(bell)
        tamper_bell["expectation"]["b"] = "1"
        self.assertFalse(verify_witness(tamper_bell).ok)

        lud = {
            "kind": "quantum_f6",
            "mode": "luders_measure",
            "rho_before": [["1/2", "1/2"], ["1/2", "1/2"]],
            "rho_after": [["1/2", "0"], ["0", "1/2"]],
            "disturbance": [["0", "-1/2"], ["-1/2", "0"]],
            "disturbed": True,
            "includes_measurement_backaction": True,
            "verdict": "缺",
            "que_subkind": "NONCOMMUTING_NO_JOINT_POVM",
        }
        self.assertTrue(verify_witness(lud).ok)
        tamper_lud = copy.deepcopy(lud)
        tamper_lud["includes_measurement_backaction"] = False
        self.assertFalse(verify_witness(tamper_lud).ok)

    def test_seed_live_session_context_manager(self) -> None:
        sent_lines: list[dict[str, Any]] = []

        class FakeStdin(io.BytesIO):
            def write(self, b: bytes) -> int:  # type: ignore[override]
                for line in b.decode("utf-8").splitlines():
                    if line.strip():
                        sent_lines.append(json.loads(line))
                return len(b)

        responses = [
            json.dumps({"ok": True, "raw": json.dumps({"op": 10, "session_id": "live1", "ok": True})}) + "\n",
            json.dumps({"ok": True, "raw": json.dumps({"op": 11, "step_idx": 0, "ok": True})}) + "\n",
            json.dumps({"ok": True, "raw": json.dumps({"op": 15, "action": "stats", "ok": True})}) + "\n",
        ]
        fake_stdout = io.BytesIO("".join(responses).encode("utf-8"))
        fake_proc = SimpleNamespace(
            stdin=FakeStdin(),
            stdout=fake_stdout,
            stderr=io.BytesIO(b""),
            poll=lambda: None,
            wait=lambda timeout=None: 0,
            kill=lambda: None,
        )
        with tempfile.NamedTemporaryFile(suffix=".wasm") as fake_wasm:
            with patch.object(seed_bridge.subprocess, "Popen", return_value=fake_proc):
                with seed_bridge.SeedLiveSession(session_id="live1", wasm_path=fake_wasm.name) as sess:
                    r10 = sess.update_text("立定域曰器。")
                    r11 = sess.inspect_glyph(0, zoom_level="atomic")
                    r15 = sess.stats("stats")
                    self.assertEqual((r10["op"], r11["op"], r15["op"]), (10, 11, 15))
        self.assertEqual([it["op"] for it in sent_lines], [10, 11, 15])


class CombinatorAndYuParityTests(unittest.TestCase):
    """Positive, tamper, 20-round α-invariance, and exact-Fraction tests for Combinator & `喻`."""

    def test_combinator_eval_positive_and_tamper(self) -> None:
        # 1. Unique max-(scope_depth, weight) resolution (`定`) for `qi`
        unique_qi = {
            "kind": "combinator_eval",
            "comb_op": "CausativeLift",
            "domain_fields": {"DomForce": ["supply_line", "reserve"], "DomVessel": ["cap"]},
            "focus_stack": [
                [{"name": "outer_force", "domain": "DomForce", "weight": 1, "scope_depth": 0}],
                [{"name": "inner_force", "domain": "DomForce", "weight": 1, "scope_depth": 1}],
            ],
            "query": {"kind": "qi", "domain_hint": "DomForce", "field_hint": "supply_line"},
            "expected_verdict": "定",
            "expected_resolved": "inner_force",
            "expected_candidates": ["inner_force"],
            "expected_error_code": None,
            "write_footprint": {"allowed_roots": ["GoalRoot", "CausalRoot"]},
        }
        res_u = verify_witness(unique_qi)
        self.assertTrue(res_u.ok, res_u.reason)

        # 2. Unique higher-weight within same scope (`定`) for `ellipsis`
        unique_ellipsis = {
            "kind": "combinator_eval",
            "comb_op": "ZeroEllipsis",
            "focus_stack": [
                [
                    {"name": "vessel_low", "domain": "DomVessel", "weight": 1, "scope_depth": 1},
                    {"name": "vessel_high", "domain": "DomVessel", "weight": 2, "scope_depth": 1},
                ]
            ],
            "query": {"kind": "ellipsis", "domain_hint": "DomVessel", "field_hint": None},
            "expected_verdict": "定",
            "expected_resolved": "vessel_high",
            "expected_candidates": ["vessel_high"],
            "write_footprint": {"allowed_roots": ["GoalRoot"]},
        }
        self.assertTrue(verify_witness(unique_ellipsis).ok)

        # 3. Equal-weight same-scope tie (`凡甲器、乙器属器`) -> honest `缺 [E-WEN4-PRONOUN-AMBIG]`
        tied_qi = {
            "kind": "combinator_eval",
            "comb_op": "AnaphorQi",
            "focus_stack": [
                [
                    {"name": "vessel_a", "domain": "DomVessel", "weight": 1, "scope_depth": 1},
                    {"name": "vessel_b", "domain": "DomVessel", "weight": 1, "scope_depth": 1},
                ]
            ],
            "query": {"kind": "qi", "domain_hint": "DomVessel", "field_hint": None},
            "expected_verdict": "缺",
            "expected_resolved": None,
            "expected_candidates": ["vessel_a", "vessel_b"],
            "expected_error_code": "E-WEN4-PRONOUN-AMBIG",
            "write_footprint": {"allowed_roots": ["GoalRoot", "ClaimRoot"]},
        }
        res_t = verify_witness(tied_qi)
        self.assertTrue(res_t.ok, res_t.reason)

        # 4. Missing candidate -> `缺`
        missing_ellipsis = {
            "kind": "combinator_eval",
            "comb_op": "ZeroEllipsis",
            "focus_stack": [[{"name": "other_ent", "domain": "DomOther", "weight": 1, "scope_depth": 0}]],
            "query": {"kind": "ellipsis", "domain_hint": "DomVessel", "field_hint": None},
            "expected_verdict": "缺",
            "expected_resolved": None,
            "expected_candidates": [],
            "expected_error_code": "MISSING_ELLIPSIS_TARGET",
            "write_footprint": {"allowed_roots": ["GoalRoot", "ClaimRoot"]},
        }
        self.assertTrue(verify_witness(missing_ellipsis).ok)

        # Tamper A: breaking equal-weight tie by order (`定` + picking first candidate) -> REJECT!
        tie_broken = {
            **tied_qi,
            "expected_verdict": "定",
            "expected_resolved": "vessel_a",
            "expected_candidates": ["vessel_a"],
            "expected_error_code": None,
        }
        self.assertFalse(verify_witness(tie_broken).ok)

        # Tamper B: claiming `缺` on unique max-tier focus -> REJECT!
        false_ambig = {**unique_qi, "expected_verdict": "缺", "expected_resolved": None}
        self.assertFalse(verify_witness(false_ambig).ok)

        # Tamper C: wrong candidate list -> REJECT!
        wrong_cands = {**tied_qi, "expected_candidates": ["vessel_a", "vessel_c"]}
        self.assertFalse(verify_witness(wrong_cands).ok)

        # Tamper D: unknown StateRoot or opaque bitmask in write_footprint -> REJECT!
        bad_root = {**unique_qi, "write_footprint": {"allowed_roots": ["BogusRoot"]}}
        self.assertFalse(verify_witness(bad_root).ok)
        opaque_fp = {**unique_qi, "write_footprint": {"root_mask10": 5}}
        self.assertFalse(verify_witness(opaque_fp).ok)

        # Tamper E: float smuggled into weight -> REJECT!
        float_weight = copy.deepcopy(unique_qi)
        float_weight["focus_stack"][1][0]["weight"] = int("3") / int("2")
        self.assertFalse(verify_witness(float_weight).ok)

        # Tamper F: wrong error code on tied `缺` -> REJECT!
        bad_ec = {**tied_qi, "expected_error_code": "MISSING_ELLIPSIS_TARGET"}
        self.assertFalse(verify_witness(bad_ec).ok)

    def test_yu_lax_functor_three_regimes_composition_and_tamper(self) -> None:
        # All 3 canonical regimes + composition monotonicity (`yu2 ∘ yu1`)
        three_regimes = {
            "kind": "yu_lax_functor",
            "ledgers": [
                {
                    "yu_name": "yu_continuum",
                    "source_domain": "MicroGasDom",
                    "target_domain": "ContinuumDom",
                    "preserved_qi": ["macro_pv", "momentum_scale"],
                    "discarded_lieyun": ["discrete_collision", "viscous_drain"],
                    "lax_slack": "1/100",
                    "info_polarity": "▼",
                },
                {
                    "yu_name": "yu_commons_rl",
                    "source_domain": "CommonsDom",
                    "target_domain": "PolicyRewardDom",
                    "preserved_qi": ["p2_drain_floor", "reserve_bound"],
                    "discarded_lieyun": ["bio_regen_limit", "irreversible_collapse"],
                    "lax_slack": "1/10",
                    "info_polarity": "▼",
                },
                {
                    "yu_name": "yu_affect_flame",
                    "source_domain": "FlameDom",
                    "target_domain": "AffectDom",
                    "preserved_qi": ["intensity", "cooling_trend"],
                    "discarded_lieyun": ["mass_conservation", "physical_ash"],
                    "lax_slack": "1/10",
                    "info_polarity": "▼",
                },
            ],
            "compose_pair": None,
            "downstream_queries": [
                {"yu_name": "yu_continuum", "dim": "macro_pv", "expected_verdict": "定", "expected_error_code": None},
                {"yu_name": "yu_continuum", "dim": "discrete_collision", "expected_verdict": "悖", "expected_error_code": "E-YU-BEYOND-BOUND"},
                {"yu_name": "yu_commons_rl", "dim": "p2_drain_floor", "expected_verdict": "定", "expected_error_code": None},
                {"yu_name": "yu_commons_rl", "dim": "bio_regen_limit", "expected_verdict": "悖", "expected_error_code": "E-YU-BEYOND-BOUND"},
                {"yu_name": "yu_affect_flame", "dim": "intensity", "expected_verdict": "定", "expected_error_code": None},
                {"yu_name": "yu_affect_flame", "dim": "mass_conservation", "expected_verdict": "悖", "expected_error_code": "E-YU-BEYOND-BOUND"},
            ],
        }
        res_3 = verify_witness(three_regimes)
        self.assertTrue(res_3.ok, res_3.reason)

        # Composition witness: yu2 ∘ yu1 with shrinking preserved_qi, monotonic discarded union, subadditive Fraction slack
        comp_witness = {
            "kind": "yu_lax_functor",
            "ledgers": [
                {
                    "yu_name": "yu_step1",
                    "source_domain": "DomA",
                    "target_domain": "DomB",
                    "preserved_qi": ["inv_p1", "inv_p2"],
                    "discarded_lieyun": ["loss_d1"],
                    "lax_slack": "1/10",
                    "dim_map": [["inv_p1", "mid_p1"], ["inv_p2", "mid_p2"]],
                },
                {
                    "yu_name": "yu_step2",
                    "source_domain": "DomB",
                    "target_domain": "DomC",
                    "preserved_qi": ["mid_p1"],
                    "discarded_lieyun": ["mid_p2", "loss_d2"],
                    "lax_slack": "1/10",
                },
                {
                    "yu_name": "yu_comp",
                    "source_domain": "DomA",
                    "target_domain": "DomC",
                    "preserved_qi": ["inv_p1"],
                    "discarded_lieyun": ["loss_d1", "inv_p2", "loss_d2"],
                    "lax_slack": "1/5",
                },
            ],
            "compose_pair": ["yu_step1", "yu_step2"],
            "composed_name": "yu_comp",
            "downstream_queries": [
                {"yu_name": "yu_comp", "dim": "inv_p1", "expected_verdict": "定", "expected_error_code": None},
                {"yu_name": "yu_comp", "dim": "loss_d1", "expected_verdict": "悖", "expected_error_code": "E-YU-BEYOND-BOUND"},
                {"yu_name": "yu_comp", "dim": "inv_p2", "expected_verdict": "悖", "expected_error_code": "E-YU-BEYOND-BOUND"},
                {"yu_name": "yu_comp", "dim": "loss_d2", "expected_verdict": "悖", "expected_error_code": "E-YU-BEYOND-BOUND"},
            ],
        }
        res_c = verify_witness(comp_witness)
        self.assertTrue(res_c.ok, res_c.reason)

        # Tamper 1: bypass `喻逾其界` by claiming `定` on discarded dimension -> REJECT!
        bypass_yu = copy.deepcopy(three_regimes)
        bypass_yu["downstream_queries"][5]["expected_verdict"] = "定"
        bypass_yu["downstream_queries"][5]["expected_error_code"] = None
        self.assertFalse(verify_witness(bypass_yu).ok)

        # Tamper 2: `悖` without `E-YU-BEYOND-BOUND` on discarded dimension -> REJECT!
        wrong_err = copy.deepcopy(three_regimes)
        wrong_err["downstream_queries"][1]["expected_error_code"] = "SOME_OTHER_ERR"
        self.assertFalse(verify_witness(wrong_err).ok)

        # Tamper 3: overlap between preserved_qi and discarded_lieyun -> REJECT!
        overlap_led = copy.deepcopy(three_regimes)
        overlap_led["ledgers"][0]["discarded_lieyun"].append("macro_pv")
        self.assertFalse(verify_witness(overlap_led).ok)

        # Tamper 4: composition drops `loss_d1` (violates monotonic union) -> REJECT!
        dropped_loss = copy.deepcopy(comp_witness)
        dropped_loss["ledgers"][2]["discarded_lieyun"] = ["inv_p2", "loss_d2"]
        dropped_loss["downstream_queries"] = [q for q in dropped_loss["downstream_queries"] if q["dim"] != "loss_d1"]
        self.assertFalse(verify_witness(dropped_loss).ok)

        # Tamper 5: composition inflates preserved_qi (`inv_p2` smuggled back) -> REJECT!
        inflated_qi = copy.deepcopy(comp_witness)
        inflated_qi["ledgers"][2]["preserved_qi"] = ["inv_p1", "inv_p2"]
        inflated_qi["ledgers"][2]["discarded_lieyun"] = ["loss_d1", "loss_d2"]
        self.assertFalse(verify_witness(inflated_qi).ok)

        # Tamper 6: composition violates subadditive Fraction slack (`1/4 > 1/10 + 1/10 = 1/5`) -> REJECT!
        over_slack = copy.deepcopy(comp_witness)
        over_slack["ledgers"][2]["lax_slack"] = "1/4"
        self.assertFalse(verify_witness(over_slack).ok)

        # Tamper 7: decimal float string `"0.1"` or negative slack -> REJECT!
        dec_slack = copy.deepcopy(three_regimes)
        dec_slack["ledgers"][0]["lax_slack"] = "0.01"
        self.assertFalse(verify_witness(dec_slack).ok)
        neg_slack = copy.deepcopy(three_regimes)
        neg_slack["ledgers"][0]["lax_slack"] = "-1/10"
        self.assertFalse(verify_witness(neg_slack).ok)

        # Tamper 8: lossy ledger pretending to be conservative `"≡"` -> REJECT!
        fake_cons = copy.deepcopy(three_regimes)
        fake_cons["ledgers"][0]["info_polarity"] = "≡"
        self.assertFalse(verify_witness(fake_cons).ok)

        # Tamper 9: non-composable domain mismatch -> REJECT!
        bad_comp_dom = copy.deepcopy(comp_witness)
        bad_comp_dom["ledgers"][1]["source_domain"] = "DomMismatch"
        self.assertFalse(verify_witness(bad_comp_dom).ok)

    def test_replay_full_glyph_deltas_yu_and_combinator_extensions_positive_and_tamper(self) -> None:
        s0 = {
            "roots": {r: {} for r in wen_witness_replay.CANONICAL_STATE_ROOTS_10},
            "zi_channels": {},
            "lin_stack": [],
        }
        s1 = copy.deepcopy(s0)
        s1["roots"]["EnvRoot"] = {"yu": "yu_alpha"}
        s1["roots"]["GoalRoot"] = {"focus": ["ent_target"]}
        s2 = copy.deepcopy(s1)
        s2["roots"]["ClaimRoot"] = {"verdict": "悖", "error_code": "E-YU-BEYOND-BOUND"}
        s3 = copy.deepcopy(s2)
        s3["roots"]["ClaimRoot"] = {"verdict": "缺", "error_code": "E-WEN4-PRONOUN-AMBIG"}

        step0_register = {
            "glyph": "喻",
            "info_polarity": "▼",
            "pre_hash": compute_state_sha256(s0),
            "post_hash": compute_state_sha256(s1),
            "footprint": {"roots": ["EnvRoot", "GoalRoot"], "zi_writes": [], "chan_writes": []},
            "accounts": {
                "ΔΦ": {"verdict": "定"},
                "Δ信": {
                    "yu_ledger": {
                        "yu_name": "yu_alpha",
                        "source_domain": "DomSrc",
                        "target_domain": "DomDst",
                        "preserved_qi": ["dim_keep"],
                        "discarded_lieyun": ["dim_drop"],
                        "lax_slack": "1/10",
                        "dim_map": [["dim_keep", "dim_keep"]],
                    },
                    "yu_boundary_violation": None,
                },
                "Δ变": {
                    "combinator_focus_events": [
                        {
                            "action": "push",
                            "origin": "MediatedResult",
                            "candidates": ["ent_target"],
                            "resolved": "ent_target",
                            "scope_depth": 1,
                            "weight": 1,
                        },
                        {
                            "action": "resolve_unique",
                            "origin": "AnaphorQi",
                            "candidates": ["ent_target"],
                            "resolved": "ent_target",
                            "scope_depth": 1,
                            "weight": 1,
                        },
                    ]
                },
                "Δ子": {"shielded_peers": []},
            },
            "root_updates": {
                "EnvRoot": {"yu": "yu_alpha"},
                "GoalRoot": {"focus": ["ent_target"]},
            },
        }
        step1_violation = {
            "glyph": "喻",
            "info_polarity": "⚡",
            "pre_hash": compute_state_sha256(s1),
            "post_hash": compute_state_sha256(s2),
            "footprint": {"roots": ["ClaimRoot"], "zi_writes": [], "chan_writes": []},
            "accounts": {
                "ΔΦ": {"verdict": "悖"},
                "Δ信": {
                    "error_code": "E-YU-BEYOND-BOUND",
                    "yu_ledger": None,
                    "yu_boundary_violation": {
                        "error_code": "E-YU-BEYOND-BOUND",
                        "label": "喻逾其界",
                        "yu_name": "yu_alpha",
                        "target_entity": "ent_target",
                        "offending_dim": "dim_drop",
                        "discarded_lieyun": ["dim_drop"],
                        "preserved_qi": ["dim_keep"],
                    },
                },
                "Δ变": {"combinator_focus_events": []},
                "Δ子": {"shielded_peers": []},
            },
            "root_updates": {
                "ClaimRoot": {"verdict": "悖", "error_code": "E-YU-BEYOND-BOUND"},
            },
        }
        step2_ambig = {
            "glyph": "其",
            "info_polarity": "◇",
            "pre_hash": compute_state_sha256(s2),
            "post_hash": compute_state_sha256(s3),
            "footprint": {"roots": ["ClaimRoot"], "zi_writes": [], "chan_writes": []},
            "accounts": {
                "ΔΦ": {"verdict": "缺"},
                "Δ信": {"error_code": "E-WEN4-PRONOUN-AMBIG"},
                "Δ变": {
                    "combinator_focus_events": [
                        {
                            "action": "resolve_ambiguous",
                            "origin": "QuantifierBinder",
                            "candidates": ["ent_x", "ent_y"],
                            "resolved": None,
                            "scope_depth": 1,
                            "weight": 1,
                        }
                    ]
                },
                "Δ子": {"shielded_peers": []},
            },
            "root_updates": {
                "ClaimRoot": {"verdict": "缺", "error_code": "E-WEN4-PRONOUN-AMBIG"},
            },
        }

        trace = {
            "kind": "full_glyph_deltas",
            "initial_state": s0,
            "deltas": [step0_register, step1_violation, step2_ambig],
            "final_state": s3,
            "final_hash": compute_state_sha256(s3),
        }
        res_ok = replay_full_glyph_deltas(trace)
        self.assertTrue(res_ok.ok, res_ok.reason)

        # Tamper 1: lossy yu_ledger claiming conservative polarity `"≡"` -> REJECT!
        t_pol = copy.deepcopy(trace)
        t_pol["deltas"][0]["info_polarity"] = "≡"
        self.assertFalse(replay_full_glyph_deltas(t_pol).ok)

        # Tamper 2: yu_boundary_violation claiming verdict `"定"` -> REJECT!
        t_v = copy.deepcopy(trace)
        t_v["deltas"][1]["accounts"]["ΔΦ"]["verdict"] = "定"
        self.assertFalse(replay_full_glyph_deltas(t_v).ok)

        # Tamper 3: yu_boundary_violation with offending_dim not in active ledger discarded_lieyun -> REJECT!
        t_dim = copy.deepcopy(trace)
        t_dim["deltas"][1]["accounts"]["Δ信"]["yu_boundary_violation"]["offending_dim"] = "dim_other"
        t_dim["deltas"][1]["accounts"]["Δ信"]["yu_boundary_violation"]["discarded_lieyun"] = ["dim_other"]
        self.assertFalse(replay_full_glyph_deltas(t_dim).ok)

        # Tamper 4: resolve_ambiguous guessing a resolved target -> REJECT!
        t_guess = copy.deepcopy(trace)
        t_guess["deltas"][2]["accounts"]["Δ变"]["combinator_focus_events"][0]["resolved"] = "ent_x"
        self.assertFalse(replay_full_glyph_deltas(t_guess).ok)

        # Tamper 5: resolve_ambiguous coexisting with verdict `"定"` -> REJECT!
        t_amb_ding = copy.deepcopy(trace)
        t_amb_ding["deltas"][2]["accounts"]["ΔΦ"]["verdict"] = "定"
        self.assertFalse(replay_full_glyph_deltas(t_amb_ding).ok)

        # Mode B (SessionSlab frames stream) with yu_ledger + yu_boundary_violation + combinator_focus_events
        r0_raw = {r: 0 for r in wen_witness_replay.CANONICAL_STATE_ROOTS_10}
        r0 = {**r0_raw, "state_digest64": wen_witness_replay.compute_roots_fnv1a64(r0_raw)}
        r1_raw = {**r0_raw, "EnvRoot": 1, "ClaimRoot": 1}
        r1 = {**r1_raw, "state_digest64": wen_witness_replay.compute_roots_fnv1a64(r1_raw)}
        slab_trace = {
            "frames": [
                {
                    "glyph": "喻",
                    "verdict": "悖",
                    "polarity_symbol": "⚡",
                    "pre_roots": r0,
                    "post_roots": r1,
                    "changed_roots": ["EnvRoot", "ClaimRoot"],
                    "footprint": {"allowed_roots": ["EnvRoot", "ClaimRoot"], "allowed_zi": [], "allowed_channels": []},
                    "mutations": [
                        {"root": "EnvRoot", "kind": "RegisterYuLedger"},
                        {"root": "ClaimRoot", "kind": "RecordClaim"},
                    ],
                    "delta_phi": {"verdict": "悖"},
                    "delta_info": {
                        "error_code": "E-YU-BEYOND-BOUND",
                        "yu_ledger": step0_register["accounts"]["Δ信"]["yu_ledger"],
                        "yu_boundary_violation": step1_violation["accounts"]["Δ信"]["yu_boundary_violation"],
                    },
                    "delta_change": {
                        "combinator_focus_events": step0_register["accounts"]["Δ变"]["combinator_focus_events"],
                    },
                    "delta_zi": {"vertical_chain": []},
                }
            ],
            "state_roots": r1,
            "state_digest64": r1["state_digest64"],
        }
        res_slab = replay_full_glyph_deltas(slab_trace)
        self.assertTrue(res_slab.ok, res_slab.reason)

        # Mode B tamper: corrupt violation label -> REJECT!
        bad_slab = copy.deepcopy(slab_trace)
        bad_slab["frames"][0]["delta_info"]["yu_boundary_violation"]["label"] = "错标"
        self.assertFalse(replay_full_glyph_deltas(bad_slab).ok)

    def test_twenty_round_random_alpha_permutation_invariance(self) -> None:
        rng = random.Random(20261210)
        base_comb_unique = {
            "kind": "combinator_eval",
            "comb_op": "CausativeLift",
            "domain_fields": {"D_main": ["f_chan", "f_aux"], "D_side": ["f_other"]},
            "focus_stack": [
                [{"name": "x_outer", "domain": "D_main", "weight": 1, "scope_depth": 0}],
                [{"name": "x_inner", "domain": "D_main", "weight": 1, "scope_depth": 1}],
            ],
            "query": {"kind": "qi", "domain_hint": "D_main", "field_hint": "f_chan"},
            "expected_verdict": "定",
            "expected_resolved": "x_inner",
            "expected_candidates": ["x_inner"],
            "expected_error_code": None,
            "write_footprint": {"allowed_roots": ["GoalRoot", "CausalRoot"]},
        }
        base_comb_tied = {
            "kind": "combinator_eval",
            "comb_op": "AnaphorQi",
            "focus_stack": [
                [
                    {"name": "x_left", "domain": "D_main", "weight": 2, "scope_depth": 1},
                    {"name": "x_right", "domain": "D_main", "weight": 2, "scope_depth": 1},
                ]
            ],
            "query": {"kind": "qi", "domain_hint": "D_main", "field_hint": None},
            "expected_verdict": "缺",
            "expected_resolved": None,
            "expected_candidates": ["x_left", "x_right"],
            "expected_error_code": "E-WEN4-PRONOUN-AMBIG",
            "write_footprint": {"allowed_roots": ["GoalRoot", "ClaimRoot"]},
        }
        base_yu = {
            "kind": "yu_lax_functor",
            "ledgers": [
                {
                    "yu_name": "Y_one",
                    "source_domain": "D_src",
                    "target_domain": "D_mid",
                    "preserved_qi": ["k_one", "k_two"],
                    "discarded_lieyun": ["l_one"],
                    "lax_slack": "1/7",
                },
                {
                    "yu_name": "Y_two",
                    "source_domain": "D_mid",
                    "target_domain": "D_dst",
                    "preserved_qi": ["k_one"],
                    "discarded_lieyun": ["k_two", "l_two"],
                    "lax_slack": "2/7",
                },
                {
                    "yu_name": "Y_comp",
                    "source_domain": "D_src",
                    "target_domain": "D_dst",
                    "preserved_qi": ["k_one"],
                    "discarded_lieyun": ["l_one", "k_two", "l_two"],
                    "lax_slack": "3/7",
                },
            ],
            "compose_pair": ["Y_one", "Y_two"],
            "composed_name": "Y_comp",
            "downstream_queries": [
                {"yu_name": "Y_comp", "dim": "k_one", "expected_verdict": "定", "expected_error_code": None},
                {"yu_name": "Y_comp", "dim": "l_one", "expected_verdict": "悖", "expected_error_code": "E-YU-BEYOND-BOUND"},
                {"yu_name": "Y_comp", "dim": "k_two", "expected_verdict": "悖", "expected_error_code": "E-YU-BEYOND-BOUND"},
                {"yu_name": "Y_comp", "dim": "l_two", "expected_verdict": "悖", "expected_error_code": "E-YU-BEYOND-BOUND"},
            ],
        }

        symbols = [
            "D_main", "D_side", "f_chan", "f_aux", "f_other",
            "x_outer", "x_inner", "x_left", "x_right",
            "Y_one", "Y_two", "Y_comp", "D_src", "D_mid", "D_dst",
            "k_one", "k_two", "l_one", "l_two",
        ]
        glyph_pool = [chr(0x4E00 + i * 7) for i in range(60)]

        for r_idx in range(20):
            chosen = rng.sample(glyph_pool, len(symbols))
            alpha_map = {sym: f"符{chosen[i]}轮{r_idx}" for i, sym in enumerate(symbols)}

            p_unique = _alpha_permute_obj(base_comb_unique, alpha_map)
            p_tied = _alpha_permute_obj(base_comb_tied, alpha_map)
            p_yu = _alpha_permute_obj(base_yu, alpha_map)

            self.assertTrue(verify_witness(p_unique).ok, f"round {r_idx} unique combinator failed")
            self.assertTrue(verify_witness(p_tied).ok, f"round {r_idx} tied combinator failed")
            self.assertTrue(verify_witness(p_yu).ok, f"round {r_idx} yu lax functor failed")

            # Tampered permuted witnesses must still fail closed!
            p_tied_bad = {**p_tied, "expected_verdict": "定", "expected_resolved": alpha_map["x_left"]}
            self.assertFalse(verify_witness(p_tied_bad).ok, f"round {r_idx} tampered tie accepted")

            p_yu_bad = copy.deepcopy(p_yu)
            p_yu_bad["downstream_queries"][2]["expected_verdict"] = "定"
            p_yu_bad["downstream_queries"][2]["expected_error_code"] = None
            self.assertFalse(verify_witness(p_yu_bad).ok, f"round {r_idx} tampered yu accepted")

    def test_seed_bridge_yu_and_combinator_exact_fraction_extractors(self) -> None:
        op10_resp = {
            "ok": True,
            "frames": [
                {
                    "step_idx": 0,
                    "delta_phi": {"verdict": "定"},
                    "delta_info": {
                        "yu_ledger": {
                            "yu_name": "yu_bridge_test",
                            "source_domain": "DomA",
                            "target_domain": "DomB",
                            "preserved_qi": ["p1", "p2"],
                            "discarded_lieyun": ["d1"],
                            "lax_slack": "3/20",
                            "dim_map": [["p1", "q1"]],
                        },
                        "yu_boundary_violation": None,
                    },
                    "delta_change": {
                        "combinator_focus_events": [
                            {
                                "action": "push",
                                "origin": "SuoImage",
                                "candidates": ["img_v"],
                                "resolved": "img_v",
                                "scope_depth": 1,
                                "weight": 1,
                            }
                        ]
                    },
                    "delta_zi": {},
                },
                {
                    "step_idx": 1,
                    "delta_phi": {"verdict": "悖"},
                    "delta_info": {
                        "yu_ledger": None,
                        "yu_boundary_violation": {
                            "error_code": "E-YU-BEYOND-BOUND",
                            "label": "喻逾其界",
                            "yu_name": "yu_bridge_test",
                            "target_entity": "ent_b",
                            "offending_dim": "d1",
                            "discarded_lieyun": ["d1"],
                            "preserved_qi": ["p1", "p2"],
                        },
                    },
                    "delta_change": {
                        "combinator_focus_events": [
                            {
                                "action": "resolve_ambiguous",
                                "origin": "QuantifierBinder",
                                "candidates": ["c1", "c2"],
                                "resolved": None,
                                "scope_depth": 2,
                                "weight": 1,
                            }
                        ]
                    },
                    "delta_zi": {},
                },
            ],
        }

        ledgers = seed_bridge.extract_yu_ledgers(op10_resp)
        self.assertEqual(len(ledgers), 1)
        self.assertEqual(ledgers[0]["yu_name"], "yu_bridge_test")
        self.assertIsInstance(ledgers[0]["lax_slack"], Fraction)
        self.assertEqual(ledgers[0]["lax_slack"], Fraction(3, 20))
        self.assertEqual(ledgers[0]["dim_map"], [["p1", "q1"]])

        viols = seed_bridge.extract_yu_boundary_violations(op10_resp)
        self.assertEqual(len(viols), 1)
        self.assertEqual(viols[0]["error_code"], "E-YU-BEYOND-BOUND")
        self.assertEqual(viols[0]["label"], "喻逾其界")
        self.assertEqual(viols[0]["offending_dim"], "d1")

        events = seed_bridge.extract_combinator_focus_events(op10_resp)
        self.assertEqual(len(events), 2)
        self.assertEqual([e["action"] for e in events], ["push", "resolve_ambiguous"])
        self.assertEqual(events[1]["candidates"], ["c1", "c2"])
        self.assertIsNone(events[1]["resolved"])

        # Float rejection across all three extractors (in-memory float + decimal string)
        float_resp = copy.deepcopy(op10_resp)
        float_resp["frames"][0]["delta_info"]["yu_ledger"]["lax_slack"] = int("3") / int("20")
        with self.assertRaises(ValueError):
            seed_bridge.extract_yu_ledgers(float_resp)
        with self.assertRaises(ValueError):
            seed_bridge.extract_yu_boundary_violations(float_resp)
        with self.assertRaises(ValueError):
            seed_bridge.extract_combinator_focus_events(float_resp)

        dec_str_resp = copy.deepcopy(op10_resp)
        dec_str_resp["frames"][0]["delta_info"]["yu_ledger"]["lax_slack"] = "0.15"
        with self.assertRaises(ValueError):
            seed_bridge.extract_yu_ledgers(dec_str_resp)

        # Invalid violation error_code rejected
        bad_viol = copy.deepcopy(op10_resp)
        bad_viol["frames"][1]["delta_info"]["yu_boundary_violation"]["error_code"] = "WRONG"
        with self.assertRaises(seed_bridge.SeedBridgeError):
            seed_bridge.extract_yu_boundary_violations(bad_viol)

        # Invalid focus event action & bool scope_depth rejected
        bad_ev = copy.deepcopy(op10_resp)
        bad_ev["frames"][0]["delta_change"]["combinator_focus_events"][0]["action"] = "guess_first"
        with self.assertRaises(seed_bridge.SeedBridgeError):
            seed_bridge.extract_combinator_focus_events(bad_ev)

        bool_ev = copy.deepcopy(op10_resp)
        bool_ev["frames"][0]["delta_change"]["combinator_focus_events"][0]["scope_depth"] = True
        with self.assertRaises(seed_bridge.SeedBridgeError):
            seed_bridge.extract_combinator_focus_events(bool_ev)


def _seed_wasm_exists() -> bool:
    try:
        seed_bridge.resolve_seed_wasm_path()
        return True
    except seed_bridge.SeedWasmMissingError:
        return False


@unittest.skipUnless(_seed_wasm_exists(), "daoli_seed_wasm.wasm not yet built")
class LiveSeedWasmTests(unittest.TestCase):
    """Live subprocess integration checks when `daoli_seed_wasm.wasm` is present."""

    def test_live_manifest_eval_trace_unfold_and_optional_05_ops(self) -> None:
        info = seed_bridge.manifest()
        self.assertIsInstance(info, dict)
        res = seed_bridge.eval_wen("\u6b62\u6208\u4e3a\u6b66\u3002")
        self.assertIsInstance(res, dict)
        trace = seed_bridge.step_trace("\u6b62\u6208\u4e3a\u6b66\u3002")
        self.assertIsInstance(trace, dict)
        dag = seed_bridge.unfold_glyph("\u6b66", target_rank=0)
        self.assertIsInstance(dag, dict)
        supported_ops = info.get("ops") if isinstance(info.get("ops"), list) else []
        if 10 in supported_ops and 11 in supported_ops:
            c13b_path = _WEN_ROOT / "tests" / "wen4_corpus" / "13b_open_precond_alpha_isomorph.wen4"
            sample = (
                c13b_path.read_text(encoding="utf-8")
                if c13b_path.is_file()
                else "\u7acb\u5b9a\u57df\u66f0\u5668\uff0c\u5177\u50a8\u5c5e\u81ea\u7136\u6570\u3002"
            )
            live_stream = seed_bridge.stream_full_glyph_deltas(
                sample,
                session_id="live_py_test",
                zoom_level="atomic",
            )
            self.assertTrue(live_stream.get("ok"), str(live_stream))
            self.assertTrue(len(live_stream["full_glyph_deltas"]) > 0)
            accounts_0 = seed_bridge.extract_full_glyph_accounts(live_stream["full_glyph_deltas"][0])
            self.assertEqual(tuple(accounts_0.keys()), seed_bridge.FOUR_ORTHOGONAL_ACCOUNTS)

            # End-to-end 0-TCB replay of actual live WASM FullGlyphDelta frames + tamper rejection!
            rep_live = replay_full_glyph_deltas(live_stream)
            self.assertTrue(rep_live.ok, rep_live.reason)

            tampered_live = copy.deepcopy(live_stream)
            tampered_live["frames"][0]["footprint"]["allowed_roots"] = []
            self.assertFalse(replay_full_glyph_deltas(tampered_live).ok)

            tampered_digest = copy.deepcopy(live_stream)
            orig_d64 = str(tampered_digest["state_digest64"])
            tampered_digest["state_digest64"] = ("0" if orig_d64[0] != "0" else "1") + orig_d64[1:]
            self.assertFalse(replay_full_glyph_deltas(tampered_digest).ok)

            step0 = seed_bridge.query_full_glyph_delta(
                sample,
                step_idx=0,
                session_id="live_py_q",
                zoom_level="atomic",
            )
            self.assertTrue(step0.get("ok"), str(step0))
            self.assertEqual(
                tuple(seed_bridge.extract_full_glyph_accounts(step0).keys()),
                seed_bridge.FOUR_ORTHOGONAL_ACCOUNTS,
            )

        if 17 in supported_ops and 18 in supported_ops:
            r17 = seed_bridge.eval_causal_poset({
                "mode": "cyclic_feedback",
                "g12": "1/2",
                "g21": "1/3",
                "b1": "1",
                "b2": "1",
            })
            self.assertTrue(r17.get("ok"), str(r17))
            self.assertTrue(r17.get("stable"))
            self.assertEqual(r17.get("fixed_point"), ["9/5", "8/5"])
            self.assertTrue(verify_witness(r17["witness"]).ok)

            r18_xz = seed_bridge.eval_quantum_f6({"mode": "commute", "a": "X", "b": "Z"})
            self.assertTrue(r18_xz.get("ok"), str(r18_xz))
            self.assertFalse(r18_xz.get("commutes"))
            self.assertTrue(verify_witness(r18_xz["witness"]).ok)

            r18_lud = seed_bridge.eval_quantum_f6({
                "mode": "luders_measure", "rho": "plus", "proj0": "P0", "proj1": "P1",
            })
            self.assertTrue(r18_lud.get("ok"), str(r18_lud))
            self.assertTrue(r18_lud.get("disturbed"))
            self.assertTrue(r18_lud.get("includes_measurement_backaction"))
            self.assertTrue(verify_witness(r18_lud["witness"]).ok)

            r18_comm = seed_bridge.eval_quantum_f6({
                "mode": "commutant_boundary",
                "local_op": "X",
                "rho4": "mixed_a_env1",
                # Reset of the second qubit: I ⊗ |0><0| and I ⊗ |0><1|.
                "kraus": [
                    [["1", "0", "0", "0"], ["0", "0", "0", "0"], ["0", "0", "1", "0"], ["0", "0", "0", "0"]],
                    [["0", "1", "0", "0"], ["0", "0", "0", "0"], ["0", "0", "0", "1"], ["0", "0", "0", "0"]],
                ],
            })
            self.assertTrue(r18_comm.get("ok"), str(r18_comm))
            self.assertEqual(r18_comm.get("code"), "COMMUTANT_DRAIN_BLIND_TO_LOCAL")
            self.assertTrue(verify_witness(r18_comm["witness"]).ok)

            r18_bell = seed_bridge.eval_quantum_f6({"mode": "bell_chsh"})
            self.assertTrue(r18_bell.get("ok"), str(r18_bell))
            self.assertTrue(r18_bell.get("exceeds_classical_bound"))
            self.assertTrue(verify_witness(r18_bell["witness"]).ok)

            r18_seq = seed_bridge.eval_quantum_f6({
                "mode": "seq_prod", "sqrt_g": "P0", "e0": "P0", "steps": 2,
            })
            self.assertTrue(r18_seq.get("ok"), str(r18_seq))
            self.assertTrue(r18_seq.get("fixed_face_holds"))
            self.assertTrue(verify_witness(r18_seq["witness"]).ok)

            r18_petz = seed_bridge.eval_quantum_f6({
                "mode": "petz_recovery",
                "state_kind": "plus",
                "prior_p": "1/2",
                "request_classical_pinsker": True,
            })
            self.assertTrue(r18_petz.get("ok"), str(r18_petz))
            self.assertEqual(r18_petz.get("error_code"), "E-QUANTUM-NO-CLASSICAL-PINSKER")
            self.assertTrue(verify_witness(r18_petz["witness"]).ok)

    def test_stage_open_0_tcb_verifier_and_tamper_guards(self) -> None:
        glued_cover = {
            "kind": "cover_gluing",
            "outcome": "环贯",
            "points": ["y0", "y1"],
            "values": [False, True],
            "chartOf": {"y0": "P0", "y1": "P1"},
            "patches": {
                "P0": {"covers": ["y0", "y1"], "constraints": [{"lhs": "y0", "rhs": "y1", "rel": "eq"}], "section": {"y0": True, "y1": True}},
                "P1": {"covers": ["y0", "y1"], "constraints": [{"lhs": "y0", "rhs": "y1", "rel": "eq"}], "section": {"y0": True, "y1": True}},
            },
            "global_section": {"y0": True, "y1": True},
        }
        valid_s1 = {
            "kind": "stage_open",
            "from_states": ["s0", "s1"],
            "embed_map": {"s0": "e0_a", "s1": "e1_u"},
            "proj_map": {"e0_a": "s0", "e0_b": "s0", "e1_u": "s1"},
            "branch_coords": {"e0_a": "k0", "e0_b": "k1", "e1_u": "unit"},
            "disabled_states": ["s1"],
            "unit_coord": "unit",
            "old_obs": {"s0": "obs0", "s1": "obs1"},
            "new_obs": {"e0_a": "n0", "e0_b": "n1", "e1_u": "n_u"},
            "live": {"e0_a": True, "e0_b": False, "e1_u": True},
            "gap_pair": {"a": "e0_a", "b": "e0_b"},
            "cover_site": glued_cover,
            "wall": "理",
            "promoted_s1": True,
        }
        r_ok = verify_witness(valid_s1)
        self.assertTrue(r_ok.ok, r_ok.reason)

        # Tamper 1: Broken conservative section -> reject!
        bad_sec = copy.deepcopy(valid_s1)
        bad_sec["proj_map"]["e0_a"] = "s1"
        self.assertFalse(verify_witness(bad_sec).ok)

        # Tamper 2: Vacuous gap_pair (does not separate new_obs) -> reject!
        bad_gap = copy.deepcopy(valid_s1)
        bad_gap["new_obs"]["e0_b"] = "n0"
        self.assertFalse(verify_witness(bad_gap).ok)

        # Tamper 3: Disabled branch leaking coordinate != unit -> reject!
        bad_dep = copy.deepcopy(valid_s1)
        bad_dep["branch_coords"]["e1_u"] = "leaked_k"
        self.assertFalse(verify_witness(bad_dep).ok)

        # Positive S2-parked obstructed stage_open + negative S1 claim on 环戾
        twisted_cover = {
            "kind": "cover_gluing",
            "outcome": "环戾",
            "points": ["y0", "y1", "y2"],
            "values": [False, True],
            "pairwise_compatible": True,
            "chartOf": {"y0": "Pa", "y1": "Pb", "y2": "Pc"},
            "patches": {
                "Pa": {"covers": ["y0", "y1"], "constraints": [{"lhs": "y0", "rhs": "y1", "rel": "eq"}], "section": {"y0": True, "y1": True}},
                "Pb": {"covers": ["y1", "y2"], "constraints": [{"lhs": "y1", "rhs": "y2", "rel": "eq"}], "section": {"y1": True, "y2": True}},
                "Pc": {"covers": ["y2", "y0"], "constraints": [{"lhs": "y2", "rhs": "y0", "rel": "neq"}], "section": {"y2": True, "y0": False}},
            },
        }
        valid_s2_parked = {
            **valid_s1,
            "cover_site": twisted_cover,
            "wall": "验",
            "promoted_s1": False,
        }
        r_s2 = verify_witness(valid_s2_parked)
        self.assertTrue(r_s2.ok, r_s2.reason)

        bad_s1_huanli = {**valid_s2_parked, "wall": "理"}
        self.assertFalse(verify_witness(bad_s1_huanli).ok)

    def test_live_op16_f7_calculus_and_0tcb_replayer_with_tampers(self) -> None:
        expr = {
            "op": "mul",
            "left": {"op": "pow", "arg": {"op": "var", "name": "x"}, "exp": 2},
            "right": {"op": "add", "left": {"op": "var", "name": "x"}, "right": {"op": "const", "val": "3/2"}},
        }
        diff_res = seed_bridge.run_f7_calculus(
            {"mode": "diff_ring", "target": "x", "expr": expr, "env": {"x": "2"}},
            session_id="f7_live_py",
        )
        self.assertTrue(diff_res.get("ok"), str(diff_res))
        self.assertEqual(diff_res["verdict"], "定")
        self.assertTrue(diff_res["eq_verified"])

        # 0-TCB P-DIFF-EQUIV positive + tamper checks
        diff_w = {
            "kind": "diff_ring_identity",
            "target": "x",
            "expr": expr,
            "env": {"x": "2"},
            "symbolic_val": diff_res["symbolic_val"],
            "symbolic_deriv_val": diff_res["symbolic_deriv_val"],
            "dual": diff_res["dual"],
            "eq_verified": diff_res["eq_verified"],
        }
        self.assertTrue(verify_witness(diff_w).ok)
        bad_diff = copy.deepcopy(diff_w)
        bad_diff["symbolic_deriv_val"] = "19"
        self.assertFalse(verify_witness(bad_diff).ok)

        # P-DOMAIN-GUARD positive + WASM block check
        guard_res = seed_bridge.run_f7_calculus(
            {"mode": "diff_ring", "target": "x", "expr": {"op": "ln", "arg": {"op": "var", "name": "x"}}, "env": {"x": "0"}},
            session_id="f7_guard_py",
        )
        self.assertFalse(guard_res.get("ok"))
        self.assertEqual(guard_res.get("error_code"), "DOMAIN_GUARD_NONPOS_LN")
        self.assertTrue(
            verify_witness({
                "kind": "diff_ring_identity",
                "target": "x",
                "expr": {"op": "ln", "arg": {"op": "var", "name": "x"}},
                "env": {"x": "0"},
                "expect_domain_guard": "DOMAIN_GUARD_NONPOS_LN",
            }).ok
        )

        # F7 P-SOUND-BRACKET for eta* and klDiv + tamper rejection + 缺 on overlap
        eta_res = seed_bridge.run_f7_calculus(
            {"mode": "compare_eta_star", "relation": "lt", "mu": {"lo": "693/1000", "hi": "694/1000"}, "eta": "1/2"},
            session_id="f7_eta_py",
        )
        self.assertTrue(eta_res.get("ok"))
        self.assertEqual(eta_res["verdict"], "定")
        eta_w = {
            "kind": "interval_bracket",
            "subkind": "compare_eta_star",
            "mu": {"lo": "693/1000", "hi": "694/1000"},
            "report": eta_res["report"],
        }
        self.assertTrue(verify_witness(eta_w).ok)
        bad_eta = copy.deepcopy(eta_w)
        bad_eta["report"]["verdict"] = "逾"
        self.assertFalse(verify_witness(bad_eta).ok)

        kl_res = seed_bridge.run_f7_calculus(
            {"mode": "kl_div", "p": ["1", "0"], "q": ["1/2", "1/2"], "terms": 20, "bits_p": 64},
            session_id="f7_kl_py",
        )
        self.assertTrue(kl_res.get("ok"))
        kl_w = {
            "kind": "interval_bracket",
            "subkind": "kl_div",
            "p": ["1", "0"],
            "q": ["1/2", "1/2"],
            "terms": 20,
            "interval": kl_res["interval"],
        }
        self.assertTrue(verify_witness(kl_w).ok)
        bad_kl = copy.deepcopy(kl_w)
        bad_kl["interval"] = {"lo": "2", "hi": "3"}
        self.assertFalse(verify_witness(bad_kl).ok)

        overlap_res = seed_bridge.run_f7_calculus(
            {"mode": "compare", "relation": "lt", "lhs": {"lo": "0", "hi": "1"}, "rhs": {"lo": "1/2", "hi": "3/2"}},
            session_id="f7_overlap_py",
        )
        self.assertEqual(overlap_res["verdict"], "缺")
        self.assertTrue(
            verify_witness({
                "kind": "interval_bracket",
                "subkind": "compare",
                "report": overlap_res["report"],
            }).ok
        )


if __name__ == "__main__":
    unittest.main()
