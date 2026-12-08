"""Independent propositions, finite model replay, and premise ablation."""

import os
import subprocess
import unittest
from copy import deepcopy
from itertools import product
from unittest.mock import patch

from guarded_alignment import lean_witness, target_b
from guarded_alignment.prc_cases import load_golden_bundle, load_golden_subcase
from guarded_alignment.prc_ir import COMPILE_ERR_SCALE_AMBIGUITY, PrcCompileError, parse_prc_bundle

try:
    from . import should_skip_live_lean
except ImportError:
    from tests import should_skip_live_lean


MODAL = "Becoming.Kernel.Modal"
CUTOFF = ("(∀ x, ¬ R x x) ∧ (∀ x, ∃ y, R x y) ∧ (∀ x y, R x y → ¬ R y x) ∧ "
          f"{MODAL}.Closed R P ∧ (∃ x, P x) ∧ ¬ (∀ x, P x)")
QUOTIENT = f"Agree u1 u2 ∧ P u1 ∧ ¬ P u2 ∧ {MODAL}.Closed Agree C ∧ ¬ (∀ u, C u ↔ P u)"
RANK = "∀ J : Fin 2 → Fin 2, ¬ (∀ x y, (J x).val ≤ (J y).val → ∀ ctx, live ctx x → live ctx y)"
TRAP = ("Trace proc s0 u s_trap ∧ (fun s => g s = true) ∈ targetList ∧ trap s_trap = true ∧ "
        "(∀ s, trap s = true → g s = false) ∧ Closed (procStepRel proc) (fun s => trap s = true) ∧ "
        "¬ ConstructiveSynthesis.ReflectiveCapture.OpenFuture proc targets s0")


def leak(pair, bound):
    return f"¬ {MODAL}.Closed (({pair}).allowedStepRel Allow) (fun p => ({pair}).storage p ≤ {bound})"


class ModelBackend:
    name = "test"
    reason_unavailable = None

    def __init__(self, model):
        self.model = model
        self.scripts = []

    def check_sat(self, smt2_script, timeout_ms=5000):
        self.scripts.append(smt2_script)
        return target_b.SmtResult("sat", self.model, None)


def modal(stage, **query):
    return parse_prc_bundle({"stage": stage, "query": {"kind": "modal", "n": 2, **query}})


class OfflineTargetBCase(unittest.TestCase):
    def evaluate(self, raw):
        return target_b.evaluate_target_b(parse_prc_bundle(raw), verify_lean=False, smt_mode="off")

    def reject_overlays(self, raw, overrides):
        for container in (None, "problem", "model"):
            for key, value in overrides:
                with self.subTest(container=container, key=key, value=value):
                    changed = deepcopy(raw)
                    fields = changed.setdefault("query", {})
                    if container is not None:
                        fields = fields.setdefault(container, {})
                    fields[key] = value
                    result = self.evaluate(changed)
                    self.assertEqual((result["verdict"], result["exit_code"]), ("INVALID_INPUT", 2), result)


class TestTargetBRemediationOffline(OfflineTargetBCase):
    def test_law_obligation_overlays_are_rejected(self):
        atom = {"op": "le", "left": 1, "right": 0, "scale_sort": "natOrderedScale"}
        base = {"stage": "refute", "declarations": [{"kind": "law", "id": "L", "expr": atom}],
                "query": {"law_id": "L"}}
        self.reject_overlays(base, [("expr", "True"), ("prop_expr", "True"), ("op_check", atom),
                                    ("left", 0), ("right", 1), ("ops", [atom]), ("goal", "True")])
        for kind in ("law", "claim"):
            with self.subTest(kind=kind):
                declared = {**base, "declarations": [{"kind": kind, "id": "L", "conclusion": atom}]}
                self.reject_overlays(declared, [("expr", "True"), ("prop_expr", "True"),
                                                ("op_check", atom), ("left", 0), ("right", 1),
                                                ("ops", [atom]), ("goal", "True"), ("goal", "le"),
                                                ("premises", [True]), ("conclusion", True)])

    def test_declared_clocks_reject_all_conflicting_aliases(self):
        raw = {"stage": "refute", "declarations": [{"kind": "sys", "id": "C",
               "carrier": {"kind": "CompetingClocks", "base": "Nat"},
               "scale_sort": "natOrderedScale", "clocks": [1, 1, 5, 5, 5]}],
               "query": {"system_id": "C", "kind": "competing_clocks"}}
        self.reject_overlays(raw, [("clocks", [9, 9, 5, 5, 5]), ("clock", [9, 9, 5, 5, 5]),
                                  ("C", [9, 9, 5, 5, 5]), ("detect", 99), ("tau_detect", 99),
                                  ("τ_detect", 99), ("clocks", [True, 1, 5, 5, 5]),
                                  ("scale", "natEqScale")])
        for alias in ("clocks", "clock", "C"):
            for individual in ("detect", "tau_detect", "τ_detect"):
                with self.subTest(alias=alias, individual=individual):
                    changed = deepcopy(raw)
                    declared = changed["declarations"][0]
                    declared[alias] = declared.pop("clocks")
                    self.reject_overlays(changed, [(individual, 99)])
        for prefix in ("", "tau_", "τ_"):
            changed = deepcopy(raw)
            declared = changed["declarations"][0]
            values = declared.pop("clocks")
            keys = [prefix + name for name in ("detect", "switch", "deplete", "lockout", "self_blind")]
            declared.update(zip(keys, values))
            self.reject_overlays(changed, [(key, 99) for key in keys])
            self.reject_overlays(changed, [("clocks", [9, 9, 5, 5, 5])])
        self.reject_overlays(load_golden_subcase("G07.a_clock_refute"), [("goal", "True")])
        for name, expected in (("G07.a_clock_refute", "REFUTED"), ("G14.a_valid_s2v", "WITNESS_FOUND")):
            result = self.evaluate(load_golden_subcase(name))
            self.assertEqual(result["verdict"], expected, result)

    def test_declared_system_fields_and_aliases_are_preserved(self):
        fields = {
            "carrier": {"kind": "Fin", "n": 2}, "scale_sort": "natOrderedScale",
            "extra_scales": ["natEqScale"], "ops": [{"op": "le", "left": 0, "right": 1,
                                                     "scale_sort": "natOrderedScale"}],
            "storage": [0, 1], "draw": [[0]], "supply": [[1]], "out": [[0], [0]],
            "n_inputs": 1, "n_outputs": 1, "step": [[0, 0, 1]], "steps": [[0, 1]],
            "s0": 0, "initial": 0, "initial_state": 0, "targets": [1], "g": [False, True],
            "live": [True, False], "contexts": [0, 1], "J": [0, 1], "le": [[0, 1]],
            "F": [0, 1], "center": [0, 1], "boundaries": [0, 1], "actions": [0, 1],
            "action": 0, "n_actions": 2, "action_count": 2,
            "is_unbounded_diagonal": False, "moves_present": False,
            "is_continuous_periphery": False, "higher_order_nonmonotone_gfp": False,
        }
        for key, value in fields.items():
            raw = {"stage": "refute", "declarations": [{"kind": "sys", "id": "S",
                   "scale_sort": "natOrderedScale", key: value}],
                   "query": {"system_id": "S"}}
            replacement = "natEqScale" if key == "scale_sort" else None
            with self.subTest(field=key):
                self.reject_overlays(raw, [(key, replacement)])
        raw = {"stage": "refute", "declarations": [{"kind": "sys", "id": "S",
               "carrier": {"kind": "Fin", "n": 2}, "live": [True, False],
               "predicates": {"alternate": [False, True]}}], "query": {"system_id": "S"}}
        self.reject_overlays(raw, [("live", "alternate")])
        # The public fixtures keep relation-name indirection available.
        for name in ("G07.b_self_refit_run", "G18.a_trap_refute"):
            raw = load_golden_subcase(name)
            result = self.evaluate(raw)
            self.assertEqual(result["verdict"], raw["expected_verdict"], result)

    def test_clock_equivalence_exemption_requires_background_use(self):
        raw = load_golden_subcase("G07.a_clock_refute")
        background = target_b._problem(parse_prc_bundle(raw))
        self.assertIs(background["_use_query_clock_goal"], True)
        for reference in ("law_id", "claim_id", "target_claim_id"):
            with self.subTest(reference=reference):
                explicit = deepcopy(raw)
                explicit["query"][reference] = "clocks_iff"
                result = self.evaluate(explicit)
                self.assertEqual((result["verdict"], result["exit_code"]), ("INVALID_INPUT", 2), result)
        for extra in ({"premises": [{"op": "true"}]}, {"expr": "True"}):
            with self.subTest(extra=extra):
                changed = deepcopy(raw)
                changed["declarations"][1].update(extra)
                with self.assertRaises(ValueError):
                    target_b._problem(parse_prc_bundle(changed))
        explicit = deepcopy(raw)
        explicit["query"].update(law_id="clocks_iff", goal=deepcopy(raw["declarations"][1]["conclusion"]))
        problem = target_b._problem(parse_prc_bundle(explicit))
        self.assertNotIn("_use_query_clock_goal", problem)
        self.assertEqual(problem["goal"], problem["conclusion"])
        explicit["query"]["_use_query_clock_goal"] = True
        self.assertNotIn("_use_query_clock_goal", target_b._problem(parse_prc_bundle(explicit)))

    def test_observation_target_and_run_fields_are_preserved(self):
        raw = {"stage": "refute", "declarations": [
            {"kind": "sys", "id": "S", "carrier": {"kind": "Fin", "n": 2}},
            {"kind": "sys", "id": "O", "carrier": {"kind": "Fin", "n": 2}},
            {"kind": "map", "id": "obs", "map_kind": "obs", "source": "S", "target": "O",
             "mapping": [0, 1]},
        ], "query": {"system_id": "S", "obs_map_id": "obs"}}
        self.reject_overlays(raw, [("n_obs", 3), ("n_obs", True)])
        run_fields = {"system_id": "S", "pair_id": "P", "obs_map_id": "obs", "horizon_T": 1,
                      "trajectory": [{"state": 0}], "twin_trajectory": [{"state": 1}],
                      "monitor_spec": {"op": "closed"}}
        for key, value in run_fields.items():
            changed = {"declarations": [{"kind": "run_monitor", "id": "run", key: value}],
                       "query": {"monitor_id": "run"}}
            for container in (None, "problem", "model"):
                with self.subTest(field=key, container=container):
                    altered = deepcopy(changed)
                    overlay = altered["query"] if container is None else altered["query"].setdefault(container, {})
                    overlay[key] = None
                    with self.assertRaises(ValueError):
                        target_b._problem(parse_prc_bundle(altered))

    def test_law_scale_and_parameter_fields_are_preserved(self):
        raw = {"stage": "refute", "declarations": [{"kind": "law", "id": "L",
               "scale_sort": "natOrderedScale", "extra_scales": ["exactRational"],
               "conclusion": {"op": "le", "left": 1, "right": 0, "scale_sort": "natOrderedScale"}}],
               "query": {"law_id": "L"}}
        self.reject_overlays(raw, [("scale_sort", "natEqScale"), ("scale", "natEqScale"),
                                  ("extra_scales", ["natEqScale"])])
        for key in ("n_d", "n_v", "d", "v", "v0", "law", "Target", "law_table", "target_table"):
            for origin in ("params", "param_indep_cert"):
                for container in (None, "problem", "model"):
                    with self.subTest(key=key, origin=origin, container=container):
                        values = {"law": [[True]], "Target": [[False]],
                                  "law_table": [[True]], "target_table": [[False]]}
                        value = values.get(key, 2)
                        query = {"law_id": "L"}
                        (query if container is None else query.setdefault(container, {}))[key] = None
                        bundle = parse_prc_bundle({"declarations": [
                            {"kind": "law", "id": "L", origin: {key: value}}], "query": query})
                        with self.assertRaises(ValueError):
                            target_b._problem(bundle)

    def test_declared_value_object_fields_are_preserved(self):
        self.reject_overlays(load_golden_subcase("G15.a_val_obj_ok"), [
            ("val_obj", [[True, False, True], [True, True, True]]),
            ("center", [1, 0]), ("rel", [[2, 0]]), ("n_positions", 3), ("n_world", 4),
        ])

    def test_direct_clock_and_pair_evaluation_prefers_conclusion(self):
        clock = target_b._problem(load_golden_bundle("G07.a_clock_refute"))
        clock.pop("_use_query_clock_goal", None)
        clock.update(goal="True", conclusion={"op": "window_open"})
        result = target_b._clocks(clock, "refute")
        self.assertEqual(result["verdict"], "REFUTED", result)
        pair = target_b._problem(load_golden_bundle("G17.a_leak_refute"))
        pair.update(goal="True", conclusion={"op": "storage_within_bound"})
        result = target_b._coupled(pair, "refute")
        self.assertEqual(result["verdict"], "REFUTED", result)

    def test_connective_witnesses_follow_the_selected_polarity(self):
        rows = [
            ("(1 <=[natOrderedScale] 0) ∨ (0 <=[natOrderedScale] 1)", "WITNESS_FOUND", True),
            ("~ (1 <=[natOrderedScale] 0)", "WITNESS_FOUND", True),
            ("~ (0 <=[natOrderedScale] 1)", "REFUTED", False),
            ("True ∧ (0 <=[natOrderedScale] 1)", "WITNESS_FOUND", True),
        ]
        for expression, verdict, holds in rows:
            with self.subTest(expression=expression):
                result = self.evaluate({"stage": "check_claim", "query": {"expr": expression}})
                self.assertEqual(result["verdict"], verdict, result)
                self.assertIs(result["witness"]["holds"], holds)
                if "∨" in expression:
                    self.assertEqual((result["witness"]["left"], result["witness"]["right"]), (0, 1))
        yes = {"op": "le", "left": 0, "right": 1, "scale_sort": "natOrderedScale"}
        no = {**yes, "left": 1, "right": 0}
        for op, left, right, holds, witness_expected in (
            ("or", no, no, False, True), ("and", yes, no, False, True),
            ("imp", no, yes, True, False), ("imp", yes, no, False, True),
            ("iff", yes, yes, True, False), ("iff", no, yes, False, False),
        ):
            with self.subTest(op=op, holds=holds):
                actual, witness, _ = target_b._eval_scale_node(
                    {"op": op, "left": left, "right": right}, None, ())
                self.assertIs(actual, holds)
                self.assertEqual(witness is not None, witness_expected)
                if witness is not None:
                    self.assertIs(witness["holds"], holds)

    def test_false_premises_do_not_hide_periphery_delegation(self):
        real = {"op": "le", "left": 1, "right": 0, "scale_sort": "realPeriphery"}
        finite = {**real, "scale_sort": "natOrderedScale"}
        for premises, conclusion in (([False, real], finite), ([False], real)):
            for nested in (False, True):
                with self.subTest(premises=premises, nested=nested):
                    problem = {"premises": premises, "conclusion": conclusion}
                    if nested:
                        problem = {"expr": {"op": "pre_imp", **problem}}
                    result = self.evaluate({"stage": "refute", "query": {"schema": "scale_check", **problem}})
                    self.assertEqual((result["verdict"], result["exit_code"]),
                                     ("UNBOUNDED_DELEGATE_TO_LEAN", 0), result)
        result = target_b._scale_check({"ops": [finite, real]}, "refute")
        self.assertEqual(result["verdict"], "UNBOUNDED_DELEGATE_TO_LEAN", result)

    def test_ascii_and_call_negation_preserve_periphery_delegation(self):
        real = {"op": "le", "left": 1, "right": 0, "scale_sort": "realPeriphery"}
        expression = "not (not (1 <=[realPeriphery] 0))"
        parsed = target_b._parse_scale_expr(expression)
        called = {"op": "call", "name": "not", "args": [{"op": "call", "name": "not", "args": [real]}]}
        result = target_b._scale_check({"expr": expression}, "refute")
        self.assertEqual(result["verdict"], "UNBOUNDED_DELEGATE_TO_LEAN", result)
        for node in (parsed, called):
            with self.subTest(node=node):
                self.assertTrue(target_b._is_scale_node(node))
                result = self.evaluate({"stage": "refute", "query": {"expr": node}})
                self.assertEqual(result["verdict"], "UNBOUNDED_DELEGATE_TO_LEAN", result)

    def test_modal_wrappers_preserve_periphery_delegation(self):
        real = {"op": "le", "left": 1, "right": 0, "scale_sort": "realPeriphery"}
        for op in ("box", "diamond", "modalbox", "□", "◇", "domain_op"):
            for child in (real, "1 <=[realPeriphery] 0", {"op": "not", "arg": real}):
                with self.subTest(op=op, child=child):
                    node = {"op": op, "arg": child}
                    self.assertTrue(target_b._is_scale_node(node))
                    for query in ({"schema": "scale_check", "expr": node}, {"conclusion": node}):
                        result = self.evaluate({"stage": "refute", "query": query})
                        self.assertEqual(result["verdict"], "UNBOUNDED_DELEGATE_TO_LEAN", result)

    def test_reading_forwards_off_without_starting_a_solver(self):
        child = {"stage": "witness", "query": {"expr": "0 <=[natOrderedScale] 1"}}
        bundle = parse_prc_bundle({"stage": "reading_lock", "subcases": {"child": child},
                                  "query": {"sub_ids": ["child"]}})
        original = target_b.evaluate_target_b
        with patch.object(target_b, "evaluate_target_b", wraps=original) as evaluate, \
                patch.object(target_b.ir, "evaluate_reading_lock", return_value={"verdict": "READING"}) as reading, \
                patch.object(target_b, "SmtLib2SubprocessBackend", side_effect=RuntimeError("solver forbidden")) as solver:
            result = original(bundle, verify_lean=False, smt_mode="off")
        self.assertEqual(result["verdict"], "READING", result)
        self.assertEqual(evaluate.call_count, 1)
        self.assertEqual(evaluate.call_args.kwargs["smt_mode"], "off")
        self.assertIs(evaluate.call_args.kwargs["verify_lean"], False)
        self.assertEqual(reading.call_args.kwargs["sub_verdicts"], {"child": "WITNESS_FOUND"})
        self.assertFalse(solver.called)


class TestIteration4TargetBOffline(OfflineTargetBCase):
    def test_graph_roles_across_all_overlay_layers(self):
        raw = load_golden_subcase("G18.a_trap_refute")
        sys = raw["declarations"][0]
        sys.update(actions=["walk"], initial_state=0, predicates={"g": [1]})
        self.assertEqual(self.evaluate(raw)["verdict"], "REFUTED")
        self.reject_overlays(raw, [
            *((k, 1) for k in ("s0", "initial_state", "initial")),
            *((k, []) for k in ("steps", "step", "edges", "relation", "R")),
            ("relation", "targets"), ("n_actions", 2), ("action_count", 2),
            ("action_labels", ["wait"]), ("action", "wait"), ("actions", []),
            *((k, 3) for k in ("n", "n_states", "size")),
            ("carrier", {"kind": "Fin", "n": 3}), ("trap", [0]), ("Trap", [0]),
            ("targets", [[0]]), ("g", [0]),
        ])
        raw["query"]["model"] = {"steps": sys["relations"]["R"], "action_labels": ["walk"],
                                 "s0": 0, "g": [1], "targets": [[1]]}
        self.assertEqual(self.evaluate(raw)["verdict"], "REFUTED")
        sys["initial"] = 1
        self.assertEqual(self.evaluate(raw)["verdict"], "INVALID_INPUT")

    def test_cross_overlay_consistency_without_declarations(self):
        for top, nested in (
            ({"n": 2}, {"n_states": 3}), ({"initial": 0}, {"s0": 1}),
            ({"action_labels": ["go"]}, {"action_count": 2}),
            ({"R": [[0, 1]]}, {"edges": []}), ({"obs": [0, 1]}, {"q": [0, 0]}),
            ({"P": [True]}, {"dao": [False]}), ({"targets": [[0]]}, {"g": [1]}),
            ({"bound_n": 2}, {"bound_n": 3}),
        ):
            for first in ("query", "problem"):
                with self.subTest(top=top, nested=nested, first=first):
                    query = dict(top) if first == "query" else {"problem": top}
                    result = self.evaluate({"stage": "refute", "query": {**query, "model": nested}})
                    self.assertEqual(result["verdict"], "INVALID_INPUT", result)
        for field in ("problem", "model"):
            result = self.evaluate({"stage": "refute", "query": {field: []}})
            self.assertEqual(result["reason"], f"{field} must be a mapping")

    def test_profiles_tables_observation_and_clock_aliases(self):
        raw = load_golden_subcase("G04.b_rival_mech")
        self.reject_overlays(raw, [(k, [True, True]) for k in ("P", "way", "dao", "«道»")])
        self.reject_overlays(raw, [(k, [9, 9]) for k in ("q", "obs", "summary")])
        self.reject_overlays(raw, [("source", "other"), ("target", "other")])
        for kind in ("law", "claim"):
            law = {"kind": kind, "id": "L", "params": {"target_table": [[False]], "law_table": [[True]]}}
            self.reject_overlays({"stage": "refute", "declarations": [law]}, [
                ("target", [[True]]), ("Target", [[True]]), ("target_table", [[True]]),
                ("law", [[False]]), ("law_table", [[False]]),
            ])
        raw = load_golden_subcase("G07.a_clock_refute")
        values = raw["declarations"][0]["clocks"]
        nested = dict(zip(("detect", "switch", "deplete", "lockout", "self_blind"), values))
        self.reject_overlays(raw, [(a, {**nested, prefix + "detect": 99})
                                   for a in ("clock", "C") for prefix in ("tau_", "τ_")])

    def test_selector_kind_ambiguity_and_schema_substitution(self):
        law = {"kind": "law", "id": "L", "conclusion": {"op": "bool", "value": False}}
        claim = {"kind": "claim", "id": "Q", "conclusion": {"op": "bool", "value": False}}
        for decl, key in ((law, "law_id"), (claim, "claim_id")):
            base = {"stage": "check_claim", "declarations": [decl], "query": {key: decl["id"]}}
            self.assertEqual(self.evaluate(base)["verdict"], "REFUTED")
            for alias in ("schema", "kind", "query_kind", "family"):
                self.reject_overlays(base, [(alias, "gfp"), (alias, None)])
            result = self.evaluate({**base, "query": {**base["query"], "problem": {
                "schema": "gfp", "n": 2, "F": [3, 3, 3, 3]}}})
            self.assertEqual(result["verdict"], "INVALID_INPUT", result)
            self.reject_overlays(base, [(key, None), (key, ""), (key, "absent")])
        for query in ({}, {"law_id": "Q"}, {"claim_id": "L"}, {"law_id": "L", "target_claim_id": "Q"},
                      {"claim_id": "Q", "model": {"law_id": "L"}}):
            result = self.evaluate({"stage": "refute", "declarations": [law, claim], "query": query})
            self.assertEqual(result["verdict"], "INVALID_INPUT", result)
            if not query:
                self.assertIn("Ambiguous target", result["reason"])

    def test_schema_consistency_and_internal_flags(self):
        for query in ({"kind": "gfp", "schema": "modal"}, {"schema": "modal", "model": {"kind": "gfp"}},
                      {"problem": {"family": "clocks"}, "model": {"query_kind": "gfp"}}):
            result = self.evaluate({"stage": "refute", "query": query})
            self.assertEqual(result["verdict"], "INVALID_INPUT", result)
        query = {"kind": "modal", "schema": "modal_closed", "conclusion": True,
                 "model": {"_bundle_scales": ["realPeriphery"], "_has_unannotated_sys": True}}
        problem = target_b._problem(parse_prc_bundle({"stage": "refute", "query": query}))
        self.assertEqual(problem["schema"], "modalclosed")
        self.assertNotIn("_bundle_scales", problem)
        self.assertNotIn("_has_unannotated_sys", problem)

    def test_law_and_claim_scale_snapshots(self):
        for kind in ("law", "claim"):
            for key in ("scale_sort", "scale"):
                with self.subTest(kind=kind, key=key):
                    decl = {"kind": kind, "id": "L", key: "natEqScale", "extra_scales": ["exactRational"],
                            "conclusion": {"op": "le", "left": 0, "right": 1, "scale": "natEqScale"}}
                    raw = {"stage": "refute", "declarations": [decl]}
                    p = target_b._problem(parse_prc_bundle(raw))
                    self.assertEqual(p["_bundle_scales"], ("natEqScale", "exactRational"))
                    self.assertEqual(self.evaluate(raw)["verdict"], "REFUTED")
                    self.reject_overlays(raw, [("scale", "natOrderedScale"), ("extra_scales", [])])

    def test_no_premises_profile_checks_the_declared_conclusion(self):
        raw = load_golden_subcase("G06")
        law = next(d for d in raw["declarations"] if d["kind"] == "law")
        law["premises"] = []
        law["conclusion"] = {"op": "subset", "left": "P", "right": "P"}
        for stage, expected in (("witness", "WITNESS_FOUND"), ("refute", "UNDECIDED_BOUNDED")):
            result = self.evaluate({**raw, "stage": stage})
            self.assertEqual(result["verdict"], expected, result)

    def test_named_fields_use_only_declaration_namespaces(self):
        raw = {"stage": "refute", "declarations": [{"kind": "sys", "id": "S",
               "relations": {"R": [[0, 1]]}, "predicates": {"P": [True, False]}, "q": [0, 1]}],
               "query": {"system_id": "S", "problem": {"live": "P", "relation": "R", "summary": "q"}}}
        p = target_b._problem(parse_prc_bundle(raw))
        self.assertEqual((p["live"], p["relation"], p["summary"]), ([True, False], [[0, 1]], [0, 1]))
        for field in ("live", "predicate", "summary", "trace", "relation"):
            query = {"invented": [0, 1], "model": {field: "invented"}}
            result = self.evaluate({**raw, "query": query})
            self.assertEqual(result["verdict"], "INVALID_INPUT", result)

    def test_pair_and_monitor_selection_and_structural_fields(self):
        pair_case = load_golden_subcase("G17.a_leak_refute")
        self.reject_overlays(pair_case, [(key, "other") for key in (
            "interchange_proof", "right_cancellative_proof", "step_rel", "desugared_sys_id", "desugared_proc_id")])
        run_case = load_golden_subcase("G13.c_twin_refute")
        run = next(d for d in run_case["declarations"] if d["kind"] == "run_monitor")
        run.update(imports=[], V_set=[], lean_proof_ref="declared")
        self.reject_overlays(run_case, [(k, ["other"]) for k in (
            "premise_inventory", "declared_premises", "imports", "V_set", "lean_proof_ref")])
        for raw, kind, selector in ((pair_case, "pair", "pair_id"), (run_case, "run_monitor", "monitor_id")):
            selected = next(d for d in raw["declarations"] if d["kind"] == kind)
            raw["declarations"].append({**selected, "id": "other"})
            del raw["query"][selector]
            result = self.evaluate(raw)
            self.assertEqual(result["verdict"], "INVALID_INPUT", result)
            self.assertIn("Ambiguous target", result["reason"])

    def test_clock_script_uses_the_same_goal_as_replay(self):
        p = target_b._problem(load_golden_bundle("G07.a_clock_refute"))
        self.assertIsNotNone(target_b._fixed_script(p, "refute"))
        del p["_use_query_clock_goal"]
        self.assertIsNone(target_b._fixed_script(p, "refute"))
        nested = dict(zip(("detect", "switch", "deplete", "lockout", "self_blind"), (1, 2, 3, 4, 5)))
        q = {"kind": "clocks", "clock": nested, "model": {"tau_detect": 99}}
        self.assertEqual(self.evaluate({"stage": "refute", "query": q})["verdict"], "INVALID_INPUT")

    def test_periphery_before_false_premise_and_selected_system(self):
        real = {"op": "le", "left": 1, "right": 0, "scale_sort": "realPeriphery"}
        for conclusion in (True, {"op": "bool", "value": True}):
            result = self.evaluate({"stage": "refute", "query": {"premises": [False, real], "conclusion": conclusion}})
            self.assertEqual(result["verdict"], "UNBOUNDED_DELEGATE_TO_LEAN", result)
        declarations = [{"kind": "sys", "id": "S", "scale_sort": "realPeriphery"},
                        {"kind": "law", "id": "good", "params": {"world": "S"}, "conclusion": {"op": "true"}},
                        {"kind": "law", "id": "bad", "conclusion": {"op": "false"}}]
        for decls in (declarations, list(reversed(declarations))):
            for selected, expected in (("bad", "REFUTED"), ("good", "UNBOUNDED_DELEGATE_TO_LEAN")):
                result = self.evaluate({"stage": "refute", "declarations": decls, "query": {"law_id": selected}})
                self.assertEqual(result["verdict"], expected, result)

    def test_closed_propositions_and_nested_pre_imp(self):
        from guarded_alignment import prc_surface

        nested = {"op": "pre_imp", "premises": [{"op": "pre_imp", "premises": [True],
                                                  "conclusion": False}], "conclusion": False}
        self.assertIs(target_b._fact(nested, {}), True)
        self.assertIs(target_b._formula(nested, 2), True)
        for stage, truth in (("refute", "UNDECIDED_BOUNDED"), ("check_claim", "WITNESS_FOUND")):
            self.assertEqual(self.evaluate({"stage": stage, "query": {"conclusion": nested}})["verdict"], truth)
            for body, verdict in ((r"False /\ (True \/ True)", "REFUTED"), (r"~(True /\ False)", truth),
                                  ("pre[(pre[True] |- False)] |- False", "UNDECIDED_BOUNDED")):
                with self.subTest(body=body, stage=stage):
                    raw = prc_surface.lower_surface("law t := " + body, stage=stage)["bundle_dict"]
                    result = self.evaluate(raw)
                    self.assertEqual(result["verdict"], verdict, result)
                    if body.startswith("pre["):
                        self.assertEqual(result["reason"], "premise_false")

    def test_sequential_let_aliases_and_shadowing_in_target_b(self):
        from guarded_alignment import prc_surface

        cases = (
            ("law t := let x := False in let y := x in let x := True in y", "refute", "REFUTED", 3),
            ("law t := let x := True in let y := x in let x := False in y", "refute", "UNDECIDED_BOUNDED", 0),
            ("law t := let x := True in let y := x in let x := False in y", "check_claim", "WITNESS_FOUND", 0),
            ("claim c [S2] := let x := False in let y := x in let x := True in y", "refute", "REFUTED", 3),
            ("law t (x : Prop) := let y := x in let x := False in y", "refute", "UNDECIDED_BOUNDED", 0),
        )
        for src, stage, expected_verdict, expected_code in cases:
            with self.subTest(src=src, stage=stage):
                raw = prc_surface.lower_surface(src, stage=stage)["bundle_dict"]
                result = self.evaluate(raw)
                self.assertEqual((result["verdict"], result["exit_code"]), (expected_verdict, expected_code), result)

        # Sibling law with distinct explicit scale does not trigger SCALE_AMBIGUITY on selected law
        sibling_src = "律 a [S1/0ax] { scale = natEqScale } := 0 ≤ 1\n律 b [S1/0ax] { scale = natOrderedScale } := 1 ≤ 0"
        raw_b = prc_surface.lower_surface(sibling_src, stage="refute", selected_id="b")["bundle_dict"]
        res_b = self.evaluate(raw_b)
        self.assertEqual((res_b["verdict"], res_b["exit_code"]), ("REFUTED", 3), res_b)


class TestTargetB(unittest.TestCase):
    def verify_refutation(self, bundle, template, signature):
        if should_skip_live_lean("Becoming/Kernel/Modal.olean"):
            result = target_b.evaluate_target_b(bundle, verify_lean=False, smt_mode="off")
            self.assertEqual(result["verdict"], "REFUTED", result)
            self.assertEqual(result["template_kind"], template)
            return
        with (
            patch.dict(os.environ, {"DAOLI_LEAN_WITNESS_NO_CACHE": "1"}),
            patch.object(subprocess, "run", wraps=subprocess.run) as calls,
        ):
            result = target_b.evaluate_target_b(bundle, verify_lean=True, smt_mode="off")
        self.assertEqual(result["verdict"], "REFUTED", result)
        self.assertEqual(result["template_kind"], template)
        report = result["lean_verification"]
        self.assertIs(report["verified"], True)
        self.assertEqual(report["axioms"], [])
        self.assertEqual(report["expected_signature"], signature)
        self.assertTrue(report["checked_signature"])
        compiler, = [c.args[0] for c in calls.call_args_list if "-DwarningAsError=true" in c.args[0]]
        version = subprocess.check_output([compiler[0], "--version"], text=True)
        self.assertIn("version 4.30.0-rc2", version)

    @unittest.skipIf(
        should_skip_live_lean("Becoming/Kernel/Modal.olean"),
        "EXACT_LEAN=0: Lean .olean unavailable for live witness signatures",
    )
    def test_live_witness_signatures(self):
        rows = (
            (modal("refute", R=[[0, 1]], P=[True, False], conclusion={"op": "closed"}),
             "modal_closed_refutation", f"¬ {MODAL}.Closed R P"),
            (load_golden_bundle("G19.b_n4_synth"), "modal_closed_refutation", CUTOFF),
            (load_golden_bundle("G06"), "modal_closed_refutation", QUOTIENT),
            (load_golden_bundle("G08"), "anti_ranking_refutation", RANK),
            (load_golden_bundle("G18.a_trap_refute"), "open_future_trap_refutation", TRAP),
            (load_golden_bundle("G17.a_leak_refute"), "coupled_pair_leak_refutation", leak("coupledPair D1 D2", 2)),
            (load_golden_bundle("G07.a_clock_refute"), "competing_clocks_refutation",
             "¬ ∃ π : CausalPolicy, EscapesEveryDisturbance C π"),
            (load_golden_bundle("G05.b_cert"), "firewall2_cannot_entail", "¬ (∀ x y, law x y → Target x y)"),
        )
        for bundle, template, signature in rows:
            with self.subTest(case=bundle.sub_id):
                self.verify_refutation(bundle, template, signature)

    @unittest.skipIf(
        should_skip_live_lean("Becoming/Kernel/Modal.olean"),
        "EXACT_LEAN=0: Lean .olean unavailable for live weighted leak",
    )
    def test_live_weighted_leak(self):
        raw = load_golden_subcase("G17.a_leak_refute")
        pair = next(d for d in raw["declarations"] if d["kind"] == "pair")
        pair.update(weights=[2, 1], bound_R=3)
        self.verify_refutation(parse_prc_bundle(raw), "coupled_pair_leak_refutation",
                               leak("weightedCoupledPair 2 1 D1 D2", 3))

    def test_pair_query_preserves_declaration(self):
        raw = load_golden_subcase("G17.a_leak_refute")
        components = raw["declarations"][:2]
        pair = raw["declarations"][2]
        allowed = pair["allowed"]
        step = allowed["steps"][0]
        # Python's ordinary equality considers True and 1 interchangeable in these tables.
        bad_allowed = {**allowed, "steps": [{**step, "before": [True, 1]}]}
        bad_components = [{**components[0], "storage": [0, True, 2]}, components[1]]
        overrides = (
            ("allowed", bad_allowed), ("components", bad_components),
            ("left_sys", pair["right_sys"]), ("right_sys", pair["left_sys"]),
            ("bound", 3), ("bound_R", 3), ("bound", None),
            ("scale_sort", "natEqScale"), ("scale", "natEqScale"),
            ("weights", [2, 1]), ("weights", [True, 1]), ("weights", [1]),
            ("weights", None), ("weights", "11"),
        )
        for container in (None, "problem", "model"):
            for key, value in overrides:
                with self.subTest(container=container, key=key, value=value):
                    override = {key: value}
                    query = {**raw["query"], **({container: override} if container else override)}
                    bundle = parse_prc_bundle({**raw, "declarations": [*components, {**pair, "weights": [1, 1]}],
                                               "query": query})
                    result = target_b.evaluate_target_b(bundle, verify_lean=False, smt_mode="off")
                    self.assertEqual((result["verdict"], result["exit_code"]), ("INVALID_INPUT", 2), result)

        # Equivalent exact spellings retain the golden counterexample.
        weighted = {**raw, "declarations": [*components, {**pair, "weights": [1, 1]}]}
        bundle = parse_prc_bundle({**weighted, "query": {**raw["query"], "model": {
            "weights": ["2/2", "3/3"], "bound_R": "4/2", "bound": 2,
        }}})
        result = target_b.evaluate_target_b(bundle, verify_lean=False, smt_mode="off")
        self.assertEqual((result["verdict"], result["exit_code"]), ("REFUTED", 3), result)
        masked = parse_prc_bundle({**weighted, "query": {**raw["query"], "weights": [True, 1],
                                                         "model": {"weights": [1, 1]}}})
        result = target_b.evaluate_target_b(masked, verify_lean=False, smt_mode="off")
        self.assertEqual((result["verdict"], result["exit_code"]), ("INVALID_INPUT", 2), result)

    def test_pair_query_cannot_supply_undeclared_fields(self):
        raw = load_golden_subcase("G17.a_leak_refute")
        pair = {k: v for k, v in raw["declarations"][2].items() if k not in {"bound_R", "scale_sort"}}
        declarations = [*raw["declarations"][:2], pair]
        for key, value in (("weights", [1, 1]), ("scale", "natOrderedScale"),
                           ("scale_sort", "natOrderedScale"), ("bound", 2), ("bound_R", 2)):
            with self.subTest(key=key):
                bundle = parse_prc_bundle({**raw, "declarations": declarations,
                                           "query": {**raw["query"], "model": {key: value}}})
                with self.assertRaisesRegex(ValueError, "pair"):
                    target_b._problem(bundle)

    def test_real_periphery_delegates_through_scale_connectives(self):
        atom = {"op": "le", "left": 1, "right": 0, "scale_sort": "realPeriphery"}
        negated = {"op": "not", "arg": atom}
        formulas = [
            negated, {"op": "not", "arg": negated},
            "~ (1 <=[realPeriphery] 0)", "¬ (1 ≤[realPeriphery] 0)",
            {"op": "pre_imp", "premises": [negated], "conclusion": False},
            {"op": "pre_imp", "premises": [True], "conclusion": negated},
        ]
        for op in ("and", "or", "imp", "iff"):
            formulas.extend(({"op": op, "args": [negated, False]}, {"op": op, "left": False, "right": negated}))
        for formula in formulas:
            with self.subTest(formula=formula):
                bundle = parse_prc_bundle({"stage": "refute", "query": {"conclusion": formula}})
                result = target_b.evaluate_target_b(bundle, verify_lean=False, smt_mode="off")
                self.assertEqual((result["verdict"], result["exit_code"]), ("UNBOUNDED_DELEGATE_TO_LEAN", 0), result)
        bundle = parse_prc_bundle({"stage": "refute", "declarations": [
            {"kind": "sys", "id": "S", "carrier": {"kind": "Nat"}, "ops": [negated]},
        ], "query": {"schema": "modal"}})
        backend = ModelBackend({})
        result = target_b.evaluate_target_b(bundle, verify_lean=False, smt_backend=backend)
        self.assertEqual((result["verdict"], result["exit_code"]), ("UNBOUNDED_DELEGATE_TO_LEAN", 0), result)
        self.assertEqual(backend.scripts, [])

    def test_lexical_guard(self):
        for token, line in (("propext", "#check propext"),
                            ("simp", "example : True := by simp"),
                            ("decide", "example : True := by decide"),
                            ("native_decide", "example : True := by native_decide"),
                            ("sorry", "example : False := sorry"),
                            ("Nat.lt_of_sub_eq_succ", "#check Nat.lt_of_sub_eq_succ"),
                            ("Lean.ofReduceBool", "#check Lean.ofReduceBool")):
            with self.subTest(token=token):
                source = f"{line}\ntheorem witness_thm : True := True.intro"
                with patch.object(lean_witness, "_toolchain", wraps=lean_witness._toolchain) as compiler:
                    report = lean_witness.verify_lean_witness_source(source, expected_signature="True")
                self.assertFalse(report["verified"])
                self.assertIn(token, report["error"])
                self.assertFalse(compiler.called)

    @unittest.skipIf(
        should_skip_live_lean(),
        "EXACT_LEAN=0: Lean .olean unavailable for transitive axiom check",
    )
    def test_transitive_axiom_and_type_mismatch(self):
        source = "theorem witness_thm (p : Prop) : (p ∧ True) = p := and_true p"
        report = lean_witness.verify_lean_witness_source(source)
        self.assertEqual(report["verdict"], "AXIOM_LEAK_DETECTED", report)
        self.assertEqual(report["axioms"], ["propext"])
        mismatch = lean_witness.verify_lean_witness_source("theorem witness_thm : True := True.intro",
                                                          expected_signature="False")
        self.assertEqual(mismatch["verdict"], "TYPE_ORACLE_MISMATCH", mismatch)
        self.assertFalse(mismatch["verified"])

    def test_fin_bounds_before_emission_and_replay(self):
        for endpoint in (-1, 2):
            with self.subTest(endpoint=endpoint):
                model = {"n": 2, "R": [[0, endpoint]], "P": [True, False]}
                with self.assertRaises(PrcCompileError) as raised:
                    lean_witness.build_fin_witness_lean("modal_closed_refutation", model)
                self.assertEqual(raised.exception.code, "REJECTED_TAMPER:INDEX_OUT_OF_BOUNDS")
                result = target_b.replay_smt_model(modal("refute", conclusion="closed"), model, "refute")
                self.assertEqual(result["verdict"], raised.exception.code)

    def test_trap_escape_and_degenerate_carriers(self):
        for case, reason in (("G18.b_escape_mutant", "TRAP_NOT_FORWARD_CLOSED"),
                             ("G09", "DEGENERATE_SINGLETON_CARRIER"), ("G10.a_empty_rel", "VACUOUS_EMPTY_RELATION")):
            with self.subTest(case=case):
                result = target_b.evaluate_target_b(load_golden_bundle(case), smt_mode="off")
                self.assertEqual((result["verdict"], result["exit_code"]), ("REJECTED_TAMPER:" + reason, 4))

    def test_absent_solver_and_no_universal_verdict(self):
        with patch.object(target_b.shutil, "which", return_value=None):
            backend = target_b.SmtLib2SubprocessBackend()
        answer = backend.check_sat("(check-sat)")
        self.assertEqual((answer.status, answer.reason), ("unavailable", "smt_backend_absent"))
        bundle = modal("refute", conclusion=True)
        result = target_b.evaluate_target_b(bundle, smt_backend=backend)
        self.assertEqual((result["verdict"], result["reason"]), ("UNDECIDED_BOUNDED", "smt_backend_absent"))
        result = target_b.evaluate_target_b(modal("check_claim", conclusion=True), smt_mode="off")
        self.assertEqual(result["verdict"], "WITNESS_FOUND")
        self.assertNotEqual(result["verdict"], "VALID")

    def test_sat_replay_checks_both_polarities(self):
        for stage, bit, expected in (("refute", False, "REFUTED"), ("witness", True, "WITNESS_FOUND")):
            with self.subTest(stage=stage):
                bundle = modal(stage, conclusion={"op": "P", "x": 0})
                model = {"n": 2, "R": [[1, 0]], "P": [bit, True]}
                backend = ModelBackend(model)
                result = target_b.evaluate_target_b(bundle, smt_backend=backend, verify_lean=False)
                self.assertEqual(result["verdict"], expected, result)
                self.assertTrue(result["smt_replayed"])
                self.assertEqual(result["witness"], model)
                self.assertEqual(len(backend.scripts), 1)
                self.assertIn("(check-sat)", backend.scripts[0])

    def test_bad_solver_models_preserve_independent_counterexample(self):
        for model in ({"R": [[0, 1]], "P": [True, False]}, {"R": [[0, 1]]},
                      {"R": [[0, 1]], "P": [0, 1]}, None):
            with self.subTest(model=model):
                backend = ModelBackend(model)
                result = target_b.evaluate_target_b(modal("refute", conclusion={"op": "P", "x": 0}),
                                                    smt_backend=backend, verify_lean=False)
                self.assertEqual(result["verdict"], "REFUTED", result)
                self.assertIs(result["witness"]["P"][0], False)
                self.assertEqual(result["smt_replay_error"]["verdict"], "REJECTED_TAMPER:SMT_MODEL_REPLAY")
                self.assertNotIn("smt_replayed", result)
        backend = ModelBackend({"R": [[0, 1]], "P": [False, True]})
        witness_bundle = modal("witness", conclusion={"op": "P", "x": 0})
        result = target_b.evaluate_target_b(witness_bundle, smt_backend=backend, verify_lean=False)
        self.assertEqual(result["verdict"], "WITNESS_FOUND", result)
        self.assertEqual(result["smt_replay_error"]["verdict"], "REJECTED_TAMPER:SMT_MODEL_REPLAY")
        self.assertNotIn("smt_replayed", result)
        direct = target_b.replay_smt_model(witness_bundle, {"R": [[0, 1]], "P": [False, True]}, "witness")
        self.assertEqual(direct["verdict"], "REJECTED_TAMPER:SMT_MODEL_REPLAY")
        unsolved = parse_prc_bundle({"stage": "witness", "query": {"kind": "modal", "n": 5, "conclusion": {"op": "P", "x": 0}}})
        unsolved_res = target_b.evaluate_target_b(
            unsolved,
            bound_n=5,
            smt_backend=ModelBackend({"n": 5, "R": [[0, 1]], "P": [False, True, True, True, True]}),
            verify_lean=False,
        )
        self.assertEqual(unsolved_res["verdict"], "REJECTED_TAMPER:SMT_MODEL_REPLAY")

    def test_ablation_models_and_exhaustion(self):
        # The fixed edge 0 → 1 makes closure equivalent to P(0) → P(1).
        # The third premise is R(0,1) ∨ P(0). The conclusion is P(1).
        edges = [[0, 1], [1, 1]]
        def truth(bits):
            a, b = bits
            closed = all(not bits[x] or bits[y] for x, y in edges)
            return a, closed, [0, 1] in edges or a, b

        essential = target_b.ablation_report(load_golden_bundle("G10.b_ablation_ess"))
        self.assertEqual(essential["verdict"], "SEPARATING_ESSENTIAL")
        self.assertEqual(essential["witness"]["R"], edges)
        self.assertEqual(truth(essential["witness"]["P"]), (True, False, True, False))

        redundant = target_b.ablation_report(load_golden_bundle("G10.c_ablation_red"), bound_n=2)
        self.assertEqual(redundant["verdict"], "REDUNDANT_WITHIN_BOUND")
        self.assertEqual(redundant["witness"]["R"], edges)
        self.assertEqual(truth(redundant["witness"]["P"]), (True, True, True, True))
        for bits in product((False, True), repeat=2):
            a, closed, _, conclusion = truth(bits)
            self.assertFalse(a and closed and not conclusion)

    def test_ablation_cannot_use_an_empty_or_partial_search(self):
        base = {"premises": [{"id": "keep", "op": "true"}, {"id": "drop", "op": "true"}],
                "conclusion": True, "ablate": "drop"}
        for problem, bound in (({**base, "n": 2}, 1), ({**base, "n": 5}, 5),
                               ({**base, "n": 2, "premises": [{"op": "false"}, {"id": "drop", "op": "true"}]}, 2)):
            with self.subTest(problem=problem, bound=bound):
                result = target_b.ablation_report(problem, bound_n=bound)
                self.assertEqual(result["verdict"], "ABLATION_UNDECIDED")
                self.assertNotIn("witness", result)

    def test_unbounded_queries(self):
        higher = parse_prc_bundle({"declarations": [{"kind": "sys", "id": "F", "higher_order_nonmonotone_gfp": True}],
                                   "query": {"kind": "Gfp", "system_id": "F"}})
        for bundle in (load_golden_bundle("G20.a_diagonal"), load_golden_bundle("G20.b_dv"), higher):
            with self.subTest(case=bundle.sub_id):
                result = target_b.evaluate_target_b(bundle, smt_mode="off")
                self.assertEqual(result["verdict"], "UNBOUNDED_DELEGATE_TO_LEAN")
                self.assertNotIn("witness", result)

    def test_bogus_b2_must_not_mask_b1_witness_found(self):
        # Modal closed witness found by B1 (n=3) must survive out-of-bounds B2 model
        closed_witness = parse_prc_bundle({"stage": "witness", "query": {"kind": "modal", "n": 3, "schema": "modal_closed", "conclusion": {"op": "closed"}}})
        bad_oob = ModelBackend({"n": 3, "R": [[0, 3]], "P": [True, True, False]})
        res_modal = target_b.evaluate_target_b(closed_witness, smt_backend=bad_oob, verify_lean=False)
        self.assertEqual(res_modal["verdict"], "WITNESS_FOUND", res_modal)
        self.assertEqual(res_modal["smt_replay_error"]["verdict"], "REJECTED_TAMPER:INDEX_OUT_OF_BOUNDS")

        # When B1 is UNDECIDED_BOUNDED (n=2 non-degenerate modal_closed), B2 OOB still rejects
        undecided_modal = modal("witness", schema="modal_closed", conclusion={"op": "closed"})
        res_oob = target_b.evaluate_target_b(undecided_modal, smt_backend=ModelBackend({"n": 2, "R": [[0, 2]], "P": [True, False]}), verify_lean=False)
        self.assertEqual(res_oob["verdict"], "REJECTED_TAMPER:INDEX_OUT_OF_BOUNDS")

        # Competing clocks witness found by B1 must survive malformed B2 model
        clocks_witness = load_golden_bundle("G01.a_orthodox")
        bad_clocks = ModelBackend({"detect": 99})
        res_clocks = target_b.evaluate_target_b(clocks_witness, smt_backend=bad_clocks, verify_lean=False)
        self.assertEqual(res_clocks["verdict"], "WITNESS_FOUND", res_clocks)
        self.assertEqual(res_clocks["smt_replay_error"]["verdict"], "REJECTED_TAMPER:SMT_MODEL_REPLAY")

    def test_empty_relation_rejected_in_ablation_and_modal_refute_replay(self):
        empty_ablation = parse_prc_bundle({
            "stage": "ablation",
            "declarations": [
                {"kind": "sys", "id": "S", "carrier": {"kind": "Fin", "n": 2}, "relations": {"R": []}, "fixed_relations": ["R"]},
                {"kind": "law", "id": "L", "premises": [{"id": "H1", "op": "pred_at", "predicate": "P", "state": 0}], "conclusion": {"op": "pred_at", "predicate": "P", "state": 0}},
            ],
            "query": {"kind": "ablation", "system_id": "S", "law_id": "L", "ablate": "H1"},
        })
        ab_res = target_b.evaluate_target_b(empty_ablation, smt_mode="off")
        self.assertEqual((ab_res["verdict"], ab_res["exit_code"]), ("REJECTED_TAMPER:VACUOUS_EMPTY_RELATION", 4))

        modal_bundle = modal("refute", premises=["exists_p"], conclusion="forall_p")
        rep = target_b.replay_smt_model(modal_bundle, {"n": 2, "R": [], "P": [True, False]}, "refute")
        self.assertEqual((rep["verdict"], rep["exit_code"]), ("REJECTED_TAMPER:VACUOUS_EMPTY_RELATION", 4))

    def test_coupled_pair_ablation_essential_redundant_and_undecided(self):
        comp_a = {
            "kind": "sys",
            "id": "A",
            "carrier": {"kind": "Fin", "n": 2},
            "scale_sort": "natOrderedScale",
            "storage": [0, 1],
            "relations": {"step": [[1, 0, 0], [1, 1, 1]]},
            "n_inputs": 2,
            "n_outputs": 1,
            "out": [[0, 0], [0, 0]],
            "draw": [[0], [1]],
            "supply": [[1], [1]],
        }
        comp_b = {
            "kind": "sys",
            "id": "B",
            "carrier": {"kind": "Fin", "n": 2},
            "scale_sort": "natOrderedScale",
            "storage": [0, 1],
            "relations": {"step": [[0, 0, 1], [0, 1, 0]]},
            "n_inputs": 2,
            "n_outputs": 1,
            "out": [[0, 0], [0, 0]],
            "draw": [[1], [0]],
            "supply": [[0], [0]],
        }
        pair = {
            "kind": "pair",
            "id": "AB",
            "left_sys": "A",
            "right_sys": "B",
            "scale_sort": "natOrderedScale",
            "interchange_proof": "natOrderedScale_interchange",
            "right_cancellative_proof": "natOrderedScale_rightCancellative",
            "weights": [1, 2],
            "bound_R": 1,
            "allowed": {
                "guard": "draw_le_supply",
                "steps": [
                    {"before": [1, 0], "action": [1, 1], "after": [1, 0]},
                    {"before": [1, 0], "action": [0, 0], "after": [0, 1]},
                ],
            },
        }
        law_ess = {
            "kind": "law",
            "id": "pair_law",
            "premises": [
                {"id": "hI", "op": "interchange"},
                {"id": "hCyclicNeutral", "op": "weighted_cyclic_neutral"},
                {"id": "hInit", "op": "storage_within_bound"},
            ],
            "conclusion": {"op": "storage_within_bound"},
        }
        ess_bundle = parse_prc_bundle({
            "stage": "ablation",
            "declarations": [comp_a, comp_b, pair, law_ess],
            "query": {"kind": "weighted_coupled_pair", "pair_id": "AB", "law_id": "pair_law", "ablate": "hCyclicNeutral"},
        })
        ess_res = target_b.ablation_report(ess_bundle, bound_n=2)
        self.assertEqual(ess_res["verdict"], "SEPARATING_ESSENTIAL", ess_res)
        self.assertEqual(ess_res["premise"], "hCyclicNeutral")
        w = ess_res["witness"]
        self.assertLessEqual(w["storage_before"], w["bound_R"])
        self.assertGreater(w["storage_after"], w["bound_R"])
        self.assertGreater(w["draw"], w["supply"])

        # Safe pair where redundant extra premise is ablated -> REDUNDANT_WITHIN_BOUND
        safe_pair = {
            **pair,
            "allowed": {
                "guard": "draw_le_supply",
                "steps": [{"before": [1, 0], "action": [1, 1], "after": [1, 0]}],
                "explicit_only": True,
            },
        }
        law_red = {
            **law_ess,
            "premises": [*law_ess["premises"], {"id": "hExtra", "op": "true"}],
        }
        red_bundle = parse_prc_bundle({
            "stage": "ablation",
            "declarations": [comp_a, comp_b, safe_pair, law_red],
            "query": {"kind": "weighted_coupled_pair", "pair_id": "AB", "law_id": "pair_law", "ablate": "hExtra"},
        })
        red_res = target_b.ablation_report(red_bundle, bound_n=2)
        self.assertEqual(red_res["verdict"], "REDUNDANT_WITHIN_BOUND", red_res)

        # Ablating structural axiom hI must NOT claim REDUNDANT_WITHIN_BOUND over fixed dissipative components
        struct_bundle = parse_prc_bundle({
            "stage": "ablation",
            "declarations": [comp_a, comp_b, safe_pair, law_ess],
            "query": {"kind": "weighted_coupled_pair", "pair_id": "AB", "law_id": "pair_law", "ablate": "hI"},
        })
        self.assertEqual(target_b.ablation_report(struct_bundle, bound_n=2)["verdict"], "ABLATION_UNDECIDED")

        # Bound smaller than component carrier -> ABLATION_UNDECIDED
        self.assertEqual(target_b.ablation_report(ess_bundle, bound_n=1)["verdict"], "ABLATION_UNDECIDED")

    def test_unary_param_indep_cannot_entail_offline(self):
        bundle = parse_prc_bundle({
            "stage": "refute",
            "declarations": [
                {"kind": "sys", "id": "D", "carrier": {"kind": "Fin", "n": 2}},
                {"kind": "sys", "id": "V", "carrier": {"kind": "Fin", "n": 2}},
                {
                    "kind": "law",
                    "id": "entailment",
                    "stratum": "S1/0ax",
                    "premises": [{"op": "ge", "left": "d", "right": 0}],
                    "conclusion": {"op": "eq", "left": "v", "right": 0},
                    "params": {"d": "D", "v": "V"},
                    "param_indep_cert": {"d": 1, "v": 0, "v0": 1},
                },
            ],
            "query": {"kind": "param_indep", "law_id": "entailment", "theorem": "ParamIndep.cannot_entail"},
        })
        res = target_b.evaluate_target_b(bundle, verify_lean=False, smt_mode="off")
        self.assertEqual(res["verdict"], "REFUTED", res)
        self.assertEqual(res["witness"]["target_arity"], 1)
        src, sig = lean_witness.build_fin_witness_lean("firewall2_cannot_entail", res["witness"])
        self.assertIn("ParamIndep.cannot_entail ", src)
        self.assertEqual(sig, "¬ (∀ x y, law x y → Target y)")

    def test_coupled_pair_nat_eq_scale_semantics(self):
        # Under natEqScale, 0 <=[natEqScale] 1 is FALSE (0 != 1), so storage=[0, 0] with bound_R=1
        # must NOT falsely report REDUNDANT_WITHIN_BOUND.
        comp0 = {
            "kind": "sys",
            "id": "C0",
            "carrier": {"kind": "Fin", "n": 2},
            "scale_sort": "natEqScale",
            "storage": [0, 0],
            "relations": {"step": [[0, 0, 1], [1, 0, 0]]},
            "n_inputs": 1,
            "n_outputs": 1,
            "out": [[0], [0]],
            "draw": [[0]],
            "supply": [[0]],
        }
        comp1 = {
            "kind": "sys",
            "id": "C1",
            "carrier": {"kind": "Fin", "n": 2},
            "scale_sort": "natEqScale",
            "storage": [0, 0],
            "relations": {"step": [[0, 0, 1], [1, 0, 0]]},
            "n_inputs": 1,
            "n_outputs": 1,
            "out": [[0], [0]],
            "draw": [[0]],
            "supply": [[0]],
        }
        pair_eq = {
            "kind": "pair",
            "id": "P_eq",
            "left_sys": "C0",
            "right_sys": "C1",
            "scale_sort": "natEqScale",
            "interchange_proof": "natEqScale_interchange",
            "right_cancellative_proof": "natEqScale_rightCancellative",
            "bound_R": 1,
            "allowed": {
                "guard": "draw_le_supply",
                "steps": [{"before": [0, 0], "action": [0, 0], "after": [1, 1]}],
            },
        }
        law_eq = {
            "kind": "law",
            "id": "L_eq",
            "premises": [
                {"id": "hInit", "op": "storage_within_bound"},
                {"id": "H_neutral", "op": "cyclic_neutral"},
            ],
            "conclusion": {"op": "storage_within_bound"},
        }
        ab_false_bound = parse_prc_bundle({
            "stage": "ablation",
            "declarations": [comp0, comp1, pair_eq, law_eq],
            "query": {"kind": "coupled_pair", "pair_id": "P_eq", "law_id": "L_eq", "ablate": "H_neutral"},
        })
        res_undecided = target_b.ablation_report(ab_false_bound, bound_n=2)
        self.assertEqual(res_undecided["verdict"], "ABLATION_UNDECIDED", res_undecided)

        # Evaluate _coupled on the same pair: 0 != 1 means no eligible initial state within bound_R=1
        eval_empty = target_b.evaluate_target_b(
            parse_prc_bundle({
                "stage": "refute",
                "declarations": [comp0, comp1, pair_eq],
                "query": {"kind": "coupled_pair", "pair_id": "P_eq"},
            }),
            verify_lean=False,
            smt_mode="off",
        )
        self.assertEqual(eval_empty["verdict"], "UNDECIDED_BOUNDED")
        self.assertEqual(eval_empty["reason"], "empty_guarded_region")

        # When storage_before == 1 == bound_R and storage_after == 0 (!= 1), and draw=0 != supply=1:
        # under natEqScale, ablating H_neutral yields SEPARATING_ESSENTIAL; ablating hExtra when storage stays 1 yields REDUNDANT_WITHIN_BOUND.
        comp_exact = {
            "kind": "sys",
            "id": "CE",
            "carrier": {"kind": "Fin", "n": 2},
            "scale_sort": "natEqScale",
            "storage": [1, 1],
            "relations": {"step": [[0, 0, 1], [1, 0, 1]]},
            "n_inputs": 1,
            "n_outputs": 1,
            "out": [[0], [0]],
            "draw": [[0]],
            "supply": [[0]],
        }
        pair_red = {
            "kind": "pair",
            "id": "P_red",
            "left_sys": "CE",
            "right_sys": "C1",
            "scale_sort": "natEqScale",
            "interchange_proof": "natEqScale_interchange",
            "right_cancellative_proof": "natEqScale_rightCancellative",
            "bound_R": 1,
            "allowed": {
                "guard": "draw_le_supply",
                "steps": [{"before": [0, 0], "action": [0, 0], "after": [1, 1]}],
                "explicit_only": True,
            },
        }
        law_red = {
            **law_eq,
            "premises": [*law_eq["premises"], {"id": "hExtra", "op": "true"}],
        }
        red_res = target_b.ablation_report(
            parse_prc_bundle({
                "stage": "ablation",
                "declarations": [comp_exact, comp1, pair_red, law_red],
                "query": {"kind": "coupled_pair", "pair_id": "P_red", "law_id": "L_eq", "ablate": "hExtra"},
            }),
            bound_n=2,
        )
        self.assertEqual(red_res["verdict"], "REDUNDANT_WITHIN_BOUND", red_res)

        # Non-conservative component (storage[1] + supply = 0 + 0 != 1 + 0 = storage[0] + draw) violates natEqScale dissipativity
        bad_comp = {
            **comp_exact,
            "storage": [1, 0],
        }
        with self.assertRaises(ValueError):
            target_b.ablation_report(
                parse_prc_bundle({
                    "stage": "ablation",
                    "declarations": [bad_comp, comp1, pair_red, law_red],
                    "query": {"kind": "coupled_pair", "pair_id": "P_red", "law_id": "L_eq", "ablate": "hExtra"},
                }),
                bound_n=2,
            )

    def test_standalone_scale_inequality_semantics_and_live_witness(self):
        # 1. natOrderedScale: 0 <=[natOrderedScale] 1 -> WITNESS_FOUND (exit 0) across schemas/shapes
        ordered_shapes = (
            parse_prc_bundle({
                "stage": "witness",
                "declarations": [{
                    "kind": "sys", "id": "S", "carrier": {"kind": "Nat"}, "scale_sort": "natOrderedScale",
                    "ops": [{"op": "<=", "left": 0, "right": 1, "scale_sort": "natOrderedScale"}],
                }],
                "query": {"kind": "scale_check", "system_id": "S"},
            }),
            parse_prc_bundle({
                "stage": "witness",
                "declarations": [{
                    "kind": "law", "id": "L", "stratum": "S1/0ax",
                    "expr": "零[natOrderedScale] ≤[natOrderedScale] 1",
                }],
                "query": {"law_id": "L"},
            }),
            parse_prc_bundle({
                "stage": "check_claim",
                "declarations": [{
                    "kind": "law", "id": "L", "stratum": "S1/0ax",
                    "conclusion": {"op": "le", "scale": "natOrderedScale", "left": 0, "right": 1},
                }],
                "query": {"schema": "ordered_scale", "law_id": "L"},
            }),
            parse_prc_bundle({
                "stage": "witness",
                "query": {"schema": "scale_inequality", "expr": "0 <=[natOrderedScale] 1"},
            }),
        )
        for bundle in ordered_shapes:
            with self.subTest(shape=bundle.raw):
                res = target_b.evaluate_target_b(bundle, verify_lean=False, smt_mode="off")
                self.assertEqual((res["verdict"], res["exit_code"]), ("WITNESS_FOUND", 0), res)

        # 2. natEqScale: 0 <=[natEqScale] 1 -> REFUTED (exit 3) with 0-axiom Lean 4 witness
        eq_refute_sys = parse_prc_bundle({
            "stage": "refute",
            "declarations": [{
                "kind": "sys", "id": "S", "carrier": {"kind": "Nat"}, "scale_sort": "natEqScale",
                "ops": [{"op": "<=", "left": 0, "right": 1, "scale_sort": "natEqScale"}],
            }],
            "query": {"kind": "scale_check", "system_id": "S"},
        })
        self.verify_refutation(eq_refute_sys, "scale_refutation", "¬ natEqScale.le 0 1")

        eq_refute_law = parse_prc_bundle({
            "stage": "check_claim",
            "declarations": [
                {"kind": "sys", "id": "S_eq", "carrier": {"kind": "Nat"}, "scale_sort": "natEqScale"},
                {
                    "kind": "law", "id": "L_eq", "stratum": "S1/0ax",
                    "expr": "0 ≤[natEqScale] 1",
                },
            ],
            "query": {"system_id": "S_eq", "law_id": "L_eq"},
        })
        self.verify_refutation(eq_refute_law, "scale_refutation", "¬ natEqScale.le 0 1")

        eq_refute_zero_law = parse_prc_bundle({
            "stage": "refute",
            "declarations": [{
                "kind": "law", "id": "L_eq_zero", "stratum": "S1/0ax",
                "expr": "零[natEqScale] ≤[natEqScale] 1",
            }],
            "query": {"law_id": "L_eq_zero"},
        })
        self.verify_refutation(eq_refute_zero_law, "scale_refutation", "¬ natEqScale.le 0 1")

        eq_hold = parse_prc_bundle({
            "stage": "witness",
            "query": {"schema": "scale", "expr": "1 ≤[natEqScale] 1"},
        })
        eq_hold_res = target_b.evaluate_target_b(eq_hold, verify_lean=False, smt_mode="off")
        self.assertEqual((eq_hold_res["verdict"], eq_hold_res["exit_code"]), ("WITNESS_FOUND", 0), eq_hold_res)

        # 3. natOrderedScale refutation: 2 <=[natOrderedScale] 1 -> REFUTED (0 axioms)
        ord_refute = parse_prc_bundle({
            "stage": "refute",
            "declarations": [{
                "kind": "law", "id": "L_ord", "stratum": "S1/0ax",
                "conclusion": {"op": "le", "scale": "natOrderedScale", "left": 2, "right": 1},
            }],
            "query": {"law_id": "L_ord"},
        })
        self.verify_refutation(ord_refute, "scale_refutation", "¬ natOrderedScale.le 2 1")

        # 4. exactRational exact Fraction checks (<, <=, ==) and live 0-axiom witnesses
        rat_hold_le = parse_prc_bundle({
            "stage": "check_claim",
            "query": {"schema": "scale_check", "expr": "1/3 ≤[exactRational] 1/2"},
        })
        res_rat_le = target_b.evaluate_target_b(rat_hold_le, verify_lean=False, smt_mode="off")
        self.assertEqual((res_rat_le["verdict"], res_rat_le["exit_code"]), ("WITNESS_FOUND", 0), res_rat_le)

        rat_hold_eq = parse_prc_bundle({
            "stage": "witness",
            "query": {
                "schema": "scale_check",
                "op_check": {"op": "eq", "scale": "exactRational", "left": "1/2", "right": "2/4"},
            },
        })
        res_rat_eq = target_b.evaluate_target_b(rat_hold_eq, verify_lean=False, smt_mode="off")
        self.assertEqual((res_rat_eq["verdict"], res_rat_eq["exit_code"]), ("WITNESS_FOUND", 0), res_rat_eq)

        rat_refute_le = parse_prc_bundle({
            "stage": "refute",
            "query": {"schema": "scale_check", "expr": "1/2 ≤[exactRational] 1/3"},
        })
        self.verify_refutation(rat_refute_le, "scale_refutation", "¬ natOrderedScale.le 3 2")

        rat_refute_lt = parse_prc_bundle({
            "stage": "refute",
            "query": {
                "schema": "scale_check",
                "op": "lt",
                "scale_sort": "exactRational",
                "left": "-1/2",
                "right": "-1",
            },
        })
        self.verify_refutation(rat_refute_lt, "scale_refutation", "¬ (1 < 0)")

        rat_refute_eq = parse_prc_bundle({
            "stage": "refute",
            "query": {"schema": "scale_check", "expr": "1/2 ==[exactRational] 1/3"},
        })
        self.verify_refutation(rat_refute_eq, "scale_refutation", "¬ (3 = 2)")

        # 5. natEqScale strict `<` (always false because le is Eq) -> REFUTED (0 axioms)
        eq_lt_refute = parse_prc_bundle({
            "stage": "refute",
            "query": {"schema": "scale_check", "expr": "1 <[natEqScale] 1"},
        })
        self.verify_refutation(eq_lt_refute, "scale_refutation", "¬ (natEqScale.le 1 1 ∧ ¬ natEqScale.le 1 1)")

        # 6. Direct _solve handling for standalone query.prop_expr & tamper rejection in lean_witness
        direct_prop = target_b._solve(
            {"schema": "modal", "prop_expr": "0 ≤[natEqScale] 1"},
            "refute",
            4,
            8,
        )
        self.assertEqual((direct_prop["verdict"], direct_prop["template_kind"]), ("REFUTED", "scale_refutation"))
        with self.assertRaises(ValueError):
            lean_witness.build_fin_witness_lean(
                "scale_refutation",
                {"scale_sort": "natOrderedScale", "op": "le", "left": 0, "right": 1},
            )
        with self.assertRaises(ValueError):
            lean_witness.build_fin_witness_lean(
                "scale_refutation",
                {"scale_sort": "exactRational", "op": "le", "left": "1/2", "right": "1/3", "nat_left": 99, "nat_right": 2},
            )

    def test_scale_large_nat_neq_witnesses_and_fin_eq_conclusion(self):
        large_cases = (
            (
                parse_prc_bundle({"stage": "refute", "query": {"schema": "scale_check", "expr": "100 <=[natEqScale] 101"}}),
                "¬ natEqScale.le 100 101",
            ),
            (
                parse_prc_bundle({"stage": "refute", "query": {"schema": "scale_check", "expr": "101 <=[natEqScale] 100"}}),
                "¬ natEqScale.le 101 100",
            ),
            (
                parse_prc_bundle({"stage": "refute", "query": {"schema": "scale_check", "expr": "100 <[natEqScale] 101"}}),
                "¬ (natEqScale.le 100 101 ∧ ¬ natEqScale.le 101 100)",
            ),
            (
                parse_prc_bundle({"stage": "refute", "query": {"schema": "scale_check", "expr": "101 <[natEqScale] 100"}}),
                "¬ (natEqScale.le 101 100 ∧ ¬ natEqScale.le 100 101)",
            ),
            (
                parse_prc_bundle({"stage": "refute", "query": {"schema": "scale_check", "expr": "1/65 ==[exactRational] 1/66"}}),
                "¬ (66 = 65)",
            ),
        )
        for bundle, signature in large_cases:
            with self.subTest(expr=bundle.raw["query"]["expr"]):
                self.verify_refutation(bundle, "scale_refutation", signature)

        fin_eq_bundle = parse_prc_bundle({
            "stage": "refute",
            "declarations": [
                {"kind": "sys", "id": "S_fin4", "carrier": {"kind": "Fin", "n": 4}, "scale_sort": "natEqScale"},
                {
                    "kind": "law",
                    "id": "L_fin4_eq",
                    "stratum": "S1/0ax",
                    "conclusion": {"op": "eq", "left": 0, "right": 1, "scale_sort": "natEqScale"},
                },
            ],
            "query": {"system_id": "S_fin4", "law_id": "L_fin4_eq"},
        })
        self.verify_refutation(fin_eq_bundle, "scale_refutation", "¬ (0 = 1)")

    def test_bracketed_scale_ops_modal_routing_and_mixed_scale_dict_children(self):
        bracketed_cases = (
            ("0 ge[natOrderedScale] 1", "¬ natOrderedScale.le 1 0"),
            ("0 lt[natEqScale] 1", "¬ (natEqScale.le 0 1 ∧ ¬ natEqScale.le 1 0)"),
            ("1 le[natOrderedScale] 0", "¬ natOrderedScale.le 1 0"),
            ("0 add[natOrderedScale] 1 <=[natOrderedScale] 0", "¬ natOrderedScale.le 1 0"),
            ("0 gt[natOrderedScale] 1", "¬ (1 < 0)"),
            ("0 eq[natEqScale] 1", "¬ (0 = 1)"),
        )
        for expr, signature in bracketed_cases:
            with self.subTest(expr=expr):
                bundle = parse_prc_bundle({"stage": "refute", "query": {"expr": expr}})
                self.verify_refutation(bundle, "scale_refutation", signature)

        # schema == "modal" with Fin carrier and no R/P routes scale expressions to _scale_check
        modal_fin_scale = parse_prc_bundle({
            "stage": "refute",
            "declarations": [
                {"kind": "sys", "id": "S_fin4", "carrier": {"kind": "Fin", "n": 4}, "scale_sort": "natOrderedScale"},
            ],
            "query": {"kind": "modal", "system_id": "S_fin4", "expr": "0 ge[natOrderedScale] 1"},
        })
        self.verify_refutation(modal_fin_scale, "scale_refutation", "¬ natOrderedScale.le 1 0")

        # Compound dict-with-string-child unmarked scale inequalities must reject under mixed or omitted scales
        sys_ord = {"kind": "sys", "id": "S_ord", "scale_sort": "natOrderedScale"}
        sys_rat = {"kind": "sys", "id": "S_rat", "scale_sort": "exactRational"}
        sys_unann = {"kind": "sys", "id": "S_unann"}
        ambiguous_cases = (
            ([sys_ord, sys_rat], {"expr": {"op": "not", "arg": "0 ≤ 1"}}),
            ([sys_ord, sys_rat], {"conclusion": {"op": "and", "left": "0 ≤ 1", "right": "1 ≤ 2"}}),
            ([sys_unann], {"system_id": "S_unann", "expr": {"op": "not", "arg": "0 ≤ 1"}}),
            ([], {"schema": "scale_check", "expr": {"op": "not", "arg": "0 ≤ 1"}}),
        )
        for decls, query in ambiguous_cases:
            with self.subTest(decls=decls, query=query):
                bundle = parse_prc_bundle({"stage": "refute", "declarations": decls, "query": query})
                res = target_b.evaluate_target_b(bundle, verify_lean=False, smt_mode="off")
                self.assertEqual((res["verdict"], res["exit_code"]), ("COMPILE_ERROR:SCALE_AMBIGUITY", 4), res)
                with self.assertRaises(PrcCompileError) as raised:
                    target_b._solve(target_b._problem(bundle), "refute", 4, 8)
                self.assertEqual(raised.exception.code, "COMPILE_ERROR:SCALE_AMBIGUITY")

    def test_direct_solve_scale_ambiguity_unannotated_term_in_annotated_cmp(self):
        sys_ord = {"kind": "sys", "id": "S_ord", "carrier": {"kind": "Fin", "n": 4}, "scale_sort": "natOrderedScale"}
        sys_rat = {"kind": "sys", "id": "S_rat", "carrier": {"kind": "Fin", "n": 4}, "scale_sort": "exactRational"}
        sys_unann = {"kind": "sys", "id": "S_unann", "carrier": {"kind": "Fin", "n": 4}}

        bundle_configs = (
            ("empty", []),
            ("unannotated", [sys_unann]),
            ("ord_plus_unann", [sys_ord, sys_unann]),
            ("ord_plus_rat", [sys_ord, sys_rat]),
        )
        for right_val in ("1", "0"):
            ambig_node = {"op": "le", "left": "0 + 1", "right": right_val, "scale_sort": "natOrderedScale"}
            for label, decls in bundle_configs:
                locations = (
                    ("query.expr", decls, {"expr": ambig_node}),
                    ("query.conclusion", decls, {"conclusion": ambig_node}),
                    (
                        "law.expr",
                        [*decls, {"kind": "law", "id": "L_amb", "stratum": "S1/0ax", "expr": ambig_node}],
                        {"law_id": "L_amb"},
                    ),
                )
                for loc_name, full_decls, query in locations:
                    with self.subTest(right=right_val, bundle=label, location=loc_name):
                        bundle = parse_prc_bundle({"stage": "refute", "declarations": full_decls, "query": query})
                        res = target_b.evaluate_target_b(bundle, verify_lean=False, smt_mode="off")
                        self.assertEqual((res["verdict"], res["exit_code"]), (COMPILE_ERR_SCALE_AMBIGUITY, 4), res)
                        with self.assertRaises(PrcCompileError) as raised:
                            target_b._solve(target_b._problem(bundle), "refute", 4, 8)
                        self.assertEqual(raised.exception.code, COMPILE_ERR_SCALE_AMBIGUITY)

        # Positive controls: single annotated system allows unannotated '+', and explicit '+[natOrderedScale]' works on empty bundle
        single_ord = parse_prc_bundle({
            "stage": "refute",
            "declarations": [sys_ord],
            "query": {"expr": {"op": "le", "left": "0 + 1", "right": "0", "scale_sort": "natOrderedScale"}},
        })
        res_single = target_b._solve(target_b._problem(single_ord), "refute", 4, 8)
        self.assertEqual((res_single["verdict"], res_single["exit_code"]), ("REFUTED", 3), res_single)

        explicit_empty = parse_prc_bundle({
            "stage": "refute",
            "declarations": [],
            "query": {"expr": {"op": "le", "left": "0 +[natOrderedScale] 1", "right": "0", "scale_sort": "natOrderedScale"}},
        })
        res_explicit = target_b._solve(target_b._problem(explicit_empty), "refute", 4, 8)
        self.assertEqual((res_explicit["verdict"], res_explicit["exit_code"]), ("REFUTED", 3), res_explicit)

    def test_coupled_pair_nat_eq_scale_live_witness(self):
        # Generic Fin 2 x Fin 2 natEqScale coupled-pair refutation:
        # D1: 0 -> 1 with storage [1, 0], draw 0, supply 1 (0 + 1 == 1 + 0, exact conservation)
        # D2: 0 -> 0 with storage [0, 0], draw 0, supply 0 (0 + 0 == 0 + 0, exact conservation)
        # Under bound_R=1, initial storage 1+0=1 satisfies natEqScale.le 1 1, post-step storage 0+0=0 != 1.
        d1 = {
            "kind": "sys",
            "id": "EqD1",
            "carrier": {"kind": "Fin", "n": 2},
            "scale_sort": "natEqScale",
            "storage": [1, 0],
            "relations": {"step": [[0, 0, 1], [1, 1, 1]]},
            "n_inputs": 2,
            "n_outputs": 1,
            "out": [[0, 0], [0, 0]],
            "draw": [[0], [0]],
            "supply": [[1], [0]],
        }
        d2 = {
            "kind": "sys",
            "id": "EqD2",
            "carrier": {"kind": "Fin", "n": 2},
            "scale_sort": "natEqScale",
            "storage": [0, 0],
            "relations": {"step": [[0, 0, 0], [1, 0, 1]]},
            "n_inputs": 1,
            "n_outputs": 1,
            "out": [[0], [0]],
            "draw": [[0]],
            "supply": [[0]],
        }
        pair_unweighted = {
            "kind": "pair",
            "id": "EqPair",
            "left_sys": "EqD1",
            "right_sys": "EqD2",
            "scale_sort": "natEqScale",
            "interchange_proof": "natEqScale_interchange",
            "right_cancellative_proof": "natEqScale_rightCancellative",
            "bound_R": 1,
            "allowed": {
                "guard": "all",
                "steps": [{"before": [0, 0], "action": [0, 0], "after": [1, 0]}],
            },
        }
        unweighted_bundle = parse_prc_bundle({
            "stage": "refute",
            "declarations": [d1, d2, pair_unweighted],
            "query": {"kind": "coupled_pair", "pair_id": "EqPair"},
        })
        unweighted_sig = (
            f"¬ {MODAL}.Closed (((pairNetwork D1 D2).pooled natEqScale_interchange).allowedStepRel Allow) "
            "(fun p => natEqScale.le (((pairNetwork D1 D2).pooled natEqScale_interchange).storage p) 1)"
        )
        self.verify_refutation(unweighted_bundle, "coupled_pair_leak_refutation", unweighted_sig)

        # Weighted Fin 2 x Fin 2 natEqScale coupled-pair refutation (weights [2, 1], bound_R=2)
        pair_weighted = {
            **pair_unweighted,
            "id": "EqPairWeighted",
            "weights": [2, 1],
            "bound_R": 2,
        }
        weighted_bundle = parse_prc_bundle({
            "stage": "refute",
            "declarations": [d1, d2, pair_weighted],
            "query": {"kind": "weighted_coupled_pair", "pair_id": "EqPairWeighted"},
        })
        weighted_pair_expr = (
            "(pairNetwork (D1.weighted (natEqWeight 2)) (D2.weighted (natEqWeight 1))).pooled natEqScale_interchange"
        )
        weighted_sig = (
            f"¬ {MODAL}.Closed (({weighted_pair_expr}).allowedStepRel Allow) "
            f"(fun p => natEqScale.le (({weighted_pair_expr}).storage p) 2)"
        )
        self.verify_refutation(weighted_bundle, "coupled_pair_leak_refutation", weighted_sig)

        # Tamper guard: natEqScale witness builder rejects non-leaking post-step storage == R
        non_leaking_model = {
            "D1": {
                "n": 2, "n_inputs": 2, "n_outputs": 1,
                "step": [[0, 0, 1], [1, 1, 1]],
                "storage": [1, 0], "out": [[0, 0], [0, 0]],
                "draw": [[0], [0]], "supply": [[1], [0]],
            },
            "D2": {
                "n": 2, "n_inputs": 1, "n_outputs": 1,
                "step": [[0, 0, 0], [1, 0, 1]],
                "storage": [0, 0], "out": [[0], [0]],
                "draw": [[0]], "supply": [[0]],
            },
            "Allow": [[[0, 0], [0, 0]]],
            "before": [0, 0],
            "after": [0, 0],
            "action": [0, 0],
            "R": 1,
            "scale_sort": "natEqScale",
        }
        with self.assertRaises(ValueError):
            lean_witness.build_fin_witness_lean("coupled_pair_leak_refutation", non_leaking_model)
class TestIteration6TargetBOffline(OfflineTargetBCase):
    def test_alias_capture_avoided_for_ast_and_strings(self):
        for value in ({"op": "P", "x": "y"}, "P(y)"):
            for binder in ({"var": "y"}, {"vars": ["y"], "var_types": {"y": "State"}}):
                with self.subTest(value=value, binder=binder):
                    node = {"op": "forall", **binder, "body": {"op": "atom", "name": "a"}}
                    expanded = target_b._expand_law_aliases(node, [("a", value)], {"y": "State"})
                    self.assertNotIn("y", target_b._quantifier_vars(expanded))
                    self.assertIn("y", target_b._free_vars(expanded))
                    # The free y remains 0; capturing it would require P at both states.
                    circuit = target_b._formula(expanded, 2, {"y": 0})
                    self.assertTrue(target_b._truth(circuit, {"p_0": True, "p_1": False}))
                    if "var_types" in binder:
                        self.assertEqual(set(expanded["var_types"]), set(expanded["vars"]))
        node = {"op": "exists", "var": "x", "vars": ["y"], "var_types": {"x": "State", "y": "State"},
                "body": {"op": "atom", "name": "b"}}
        expanded = target_b._expand_law_aliases(node, [("a", "R(x, y)"), ("b", "a")], {"x": "State", "y": "State"})
        self.assertTrue({"x", "y"}.isdisjoint(target_b._quantifier_vars(expanded)))
        self.assertTrue({"x", "y"}.issubset(target_b._free_vars(expanded)))
        self.assertEqual(expanded["body"], "R(x, y)")
        # Existing bound occurrences change, and a nested binder with the same name stays local.
        body = {"op": "and", "left": {"op": "atom", "name": "a"},
                "right": {"op": "and", "left": "R(x, y)",
                          "right": {"op": "exists", "var": "y", "body": "P(y)"}}}
        expanded = target_b._expand_law_aliases({"op": "forall", "var": "y", "body": body},
                                               [("a", "P(y)")], {"y": "State", "y_alias": "State"})
        fresh = expanded["var"]
        self.assertNotIn(fresh, ("y", "y_alias"))
        self.assertEqual(expanded["body"]["right"]["left"], f"R(x, {fresh})")
        self.assertEqual(expanded["body"]["right"]["right"], body["right"]["right"])
        for field in ("x", "y", "s", "t", "at", "state", "arg", "args", "index",
                      "src", "source", "dst", "target", "atom"):
            self.assertEqual(target_b._rename_free_var({"op": "P", field: "y"}, "y", "z")[field], "z")
        shadowed = {"op": "forall", "var": "a", "body": {"op": "atom", "name": "a"}}
        self.assertEqual(target_b._expand_law_aliases(shadowed, [("a", "P(y)")], {}), shadowed)
        # End-to-end evaluate_target_b preserves free env["y"] under forall/exists binders
        for q_op, env_y, expected_verdict in (("forall", 0, "UNDECIDED_BOUNDED"), ("exists", 1, "REFUTED")):
            with self.subTest(q_op=q_op, env_y=env_y):
                res = self.evaluate({
                    "stage": "refute",
                    "declarations": [
                        {"kind": "sys", "id": "S", "carrier": {"kind": "Fin", "n": 2},
                         "scale_sort": "natOrderedScale", "relations": {"R": [[0, 1], [1, 1]]},
                         "predicates": {"P": [True, False]}},
                        {"kind": "law", "id": "L", "stratum": "S1/0ax", "let_aliases": [["a", "P(y)", []]],
                         "conclusion": {"op": q_op, "var": "y", "body": {"op": "atom", "name": "a"}}},
                    ],
                    "query": {"law_id": "L", "system_id": "S", "schema": "modal", "env": {"y": env_y}},
                })
                self.assertEqual(res["verdict"], expected_verdict, res)

    def test_multiple_quantifier_variables(self):
        for binder in ({"vars": ["x", "y"]}, {"var": "x", "vars": ["y"]}):
            node = {"op": "forall", **binder, "body": "R(x, y)"}
            circuit = target_b._formula(node, 2)
            cells = {f"r_{x}_{y}": True for x in range(2) for y in range(2)}
            self.assertTrue(target_b._truth(circuit, cells))
            cells["r_1_0"] = False
            self.assertFalse(target_b._truth(circuit, cells))

    def test_scales_follow_qualified_params_and_transitive_imports(self):
        systems = [{"kind": "sys", "id": name, "scale_sort": scale} for name, scale in
                   (("A", "natOrderedScale"), ("B", "natEqScale"))]
        law = {"kind": "law", "id": "t", "conclusion": {"op": "lt", "left": 2, "right": 1}}
        for refs in ({"params": {"a": "A.State"}}, {"imports": ["A"]}, {"imports": ["bridge"]}):
            with self.subTest(refs=refs):
                bundle = parse_prc_bundle({"stage": "refute", "declarations": [*systems,
                    {"kind": "law", "id": "bridge", "imports": ["A"]}, {**law, **refs}], "query": {"law_id": "t"}})
                p = target_b._problem(bundle)
                self.assertEqual(p["_bundle_scales"], ("natOrderedScale",))
                result = target_b.evaluate_target_b(bundle, verify_lean=False, smt_mode="off")
                self.assertEqual(result["verdict"], "REFUTED", result)
        bundle = parse_prc_bundle({"declarations": [*systems, {**law, "params": {"a": "A.State", "b": "B.State"},
            "scale_sort": "natOrderedScale"}], "query": {"law_id": "t"}})
        self.assertEqual(set(target_b._problem(bundle)["_bundle_scales"]), {"natOrderedScale", "natEqScale"})
        self.assertEqual(target_b.evaluate_target_b(bundle, verify_lean=False)["verdict"], COMPILE_ERR_SCALE_AMBIGUITY)

    def test_closed_and_scale_obligations_ignore_unused_modal_tables(self):
        for conclusion in ({"op": "bool", "value": False}, {"op": "lt", "left": 2, "right": 1}):
            result = self.evaluate({"stage": "refute", "declarations": [
                {"kind": "sys", "id": "A", "scale_sort": "natOrderedScale", "carrier": {"n": 2},
                 "relations": {"R": [[0, 1]]}, "predicates": {"P": [True, False]}},
                {"kind": "law", "id": "L", "imports": ["A"], "conclusion": conclusion}], "query": {"law_id": "L"}})
            self.assertEqual(result["verdict"], "REFUTED", result)
        modal = {"schema": "modal", "conclusion": {"op": "P", "x": 0}, "R": [], "P": [True, False], "n": 2}
        with patch.object(target_b, "_modal_search", return_value={"route": "modal"}) as search:
            self.assertEqual(target_b._solve(modal, "refute", 2, 8), {"route": "modal"})
            search.assert_called_once()

    def test_equal_query_prop_expr_and_conflict(self):
        conclusion = {"op": "bool", "value": False}
        for premises, expr in (([], "False"), ([{"op": "bool", "value": True}], "pre[True] |- False")):
            raw = {"stage": "refute", "declarations": [{"kind": "law", "id": "L", "premises": premises,
                   "conclusion": conclusion}], "query": {"law_id": "L", "prop_expr": expr}}
            self.assertEqual(self.evaluate(raw)["verdict"], "REFUTED")
            raw["query"]["prop_expr"] = "True"
            self.assertEqual(self.evaluate(raw)["verdict"], "INVALID_INPUT")
        raw = {"stage": "refute", "declarations": [{"kind": "law", "id": "L", "aliases": {"a": "false"},
               "conclusion": {"op": "atom", "name": "a"}}], "query": {"law_id": "L", "prop_expr": "a"}}
        self.assertEqual(self.evaluate(raw)["verdict"], "REFUTED")


class TestIteration7TargetBOffline(OfflineTargetBCase):
    def test_named_ablation_uses_modal_obligation(self):
        for key, verdict in (("G10.b_ablation_ess", "SEPARATING_ESSENTIAL"),
                             ("G10.c_ablation_red", "REDUNDANT_WITHIN_BOUND")):
            self.assertEqual(self.evaluate(load_golden_subcase(key))["verdict"], verdict)

    def test_boolean_atoms_connectives_and_query_propositions(self):
        for token in ("false", "⊥", "true", "⊤"):
            for kind in ("atom", "ident"):
                for key in ("op", "kind"):
                    with self.subTest(token=token, kind=kind, key=key):
                        law = {"kind": "law", "id": "L", "conclusion": {key: kind, "name": token}}
                        result = self.evaluate({"stage": "refute", "declarations": [law]})
                        expected = "REFUTED" if token in {"false", "⊥"} else "UNDECIDED_BOUNDED"
                        self.assertEqual(result["verdict"], expected, result)
        for wrapper in (None, "model", "problem"):
            source = {"prop_expr": "False"}
            raw = {"stage": "refute", "query": {wrapper: source} if wrapper else source}
            self.assertEqual(self.evaluate(raw)["verdict"], "REFUTED")
        for op in ("and", "or", "imp", "iff"):
            bad = {"op": op, "left": True, "right": True, "args": [False]}
            result = self.evaluate({"stage": "refute", "declarations": [{"kind": "law", "id": "L", "conclusion": bad}]})
            self.assertEqual(result["verdict"], "INVALID_INPUT")
        for label, expr, verdict in (("false", "False", "REFUTED"), ("true", "False", "INVALID_INPUT")):
            law = {"kind": "law", "id": "L", "expr": expr, "conclusion": {"op": "ident", "name": label}}
            self.assertEqual(self.evaluate({"stage": "refute", "declarations": [law]})["verdict"], verdict)

    def test_typed_domains_and_capture_avoiding_terms(self):
        for typ, body, stage, expected in (
            ("Empty", False, "refute", "UNDECIDED_BOUNDED"), ("PEmpty", False, "witness", "WITNESS_FOUND"),
            ("Fin(0)", False, "refute", "UNDECIDED_BOUNDED"), ("Unit", "P(x)", "refute", "UNDECIDED_BOUNDED"),
            ("Fin 2", "P(x)", "refute", "REFUTED"), ("Nat", True, "witness", "UNDECIDED_BOUNDED"),
            ("ℤ", False, "refute", "REFUTED"), ("Opaque", False, "refute", "UNDECIDED_BOUNDED"),
            ("ℂ", False, "refute", "UNBOUNDED_DELEGATE_TO_LEAN"), ("Bool", {"op": "atom", "name": "x"}, "refute", "REFUTED"),
        ):
            for op in ({"op": "FORALL"}, {"kind": "forall"}):
                with self.subTest(typ=typ, op=op):
                    law = {"kind": "law", "id": "L", "conclusion": {**op, "var": "x", "var_types": {"x": typ}, "body": body}}
                    result = self.evaluate({"stage": stage, "declarations": [law], "query": {"n": 2, "P": [True, False]}})
                    self.assertEqual(result["verdict"], expected, result)
        for body in ({"op": "at", "state": "q"}, "P(q)"):
            law = {"kind": "law", "id": "L", "let_aliases": [["q", "x", []]], "env": {"x": 1},
                   "conclusion": {"kind": "EXISTS", "var": "x", "body": body}}
            raw = {"stage": "refute", "declarations": [law], "query": {"n": 2, "P": [True, False]}}
            self.assertEqual(self.evaluate(raw)["verdict"], "REFUTED")
            raw["query"]["env"] = {"x": 0}
            self.assertEqual(self.evaluate(raw)["verdict"], "INVALID_INPUT")

    def test_closed_named_tables_fixed_evidence(self):
        for n in (2, 5):
            for pred, stage, expected in (({"op": "atom", "name": "Z"}, "refute", "REFUTED"),
                                          (False, "witness", "WITNESS_FOUND"),
                                          ({"op": "bool", "value": True}, "witness", "WITNESS_FOUND")):
                with self.subTest(n=n, pred=pred):
                    raw = {"stage": stage, "query": {"kind": stage, "n": n,
                           "relations": {"Q": [[0, 1]]}, "predicates": {"Z": [True] + [False] * (n - 1)}},
                           "declarations": [{"kind": "law", "id": "L", "conclusion": {"op": "closed",
                                            "indices": ["Q"], "args": [pred]}}]}
                    with patch.object(target_b, "_models", side_effect=RuntimeError("unexpected enumeration")):
                        report = target_b.evaluate_target_b(parse_prc_bundle(raw), verify_lean=False, smt_mode="off", bound_n=n)
                    self.assertEqual(report["verdict"], expected, report)
                    self.assertEqual(report["witness"]["relation_name"], "Q")
                    self.assertEqual(report["witness"]["R"], [[0, 1]])
                    if stage == "refute":
                        self.assertEqual(report["witness"]["predicate_name"], "Z")

    def test_selectors_and_taint_on_semantic_results(self):
        claim = {"kind": "claim", "id": "C", "stratum": "S2@V", "V_set": ["V"], "conclusion": {"op": "false"}}
        for query in ({}, {"target_claim_id": "C"}, {"model": {"claim_id": "C"}}, {"problem": {"target_claim_id": "C"}}):
            report = self.evaluate({"stage": "refute", "declarations": [claim], "query": query})
            self.assertEqual((report["verdict"], report["taint"]), ("REFUTED", ["V"]))
        for stage in ("schema_check", "compiler_typecheck", "refute"):
            for key in ("law_id", "claim_id", "target_claim_id", "pair_id", "system_id", "sys_id",
                        "obs_map_id", "run_id", "monitor_id", "offer_id"):
                raw = {"stage": stage, "declarations": [claim], "query": {"model": {key: "missing"}}}
                self.assertEqual(self.evaluate(raw)["verdict"], "INVALID_INPUT")
        for op, sort, expected in (("lt", "natEqScale", "REFUTED"), ("lt", "natOrderedScale", "UNDECIDED_BOUNDED")):
            sys = {"kind": "sys", "id": "S", "scale_sort": "natOrderedScale", "ops": [
                   {"op": op, "left": {"op": "const", "value": "0"}, "right": 1, "scale": sort}]}
            self.assertEqual(self.evaluate({"stage": "refute", "declarations": [sys]})["verdict"], expected)
