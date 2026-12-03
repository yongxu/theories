"""Independent propositions, finite model replay, and premise ablation."""

import subprocess
import unittest
from itertools import product
from unittest.mock import patch

from guarded_alignment import lean_witness, target_b
from guarded_alignment.prc_cases import load_golden_bundle, load_golden_subcase
from guarded_alignment.prc_ir import PrcCompileError, parse_prc_bundle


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


class TestTargetB(unittest.TestCase):
    def verify_refutation(self, bundle, template, signature):
        with patch.object(subprocess, "run", wraps=subprocess.run) as calls:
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

    def test_live_weighted_leak(self):
        raw = load_golden_subcase("G17.a_leak_refute")
        pair = next(d for d in raw["declarations"] if d["kind"] == "pair")
        pair.update(weights=[2, 1], bound_R=3)
        self.verify_refutation(parse_prc_bundle(raw), "coupled_pair_leak_refutation",
                               leak("weightedCoupledPair 2 1 D1 D2", 3))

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
