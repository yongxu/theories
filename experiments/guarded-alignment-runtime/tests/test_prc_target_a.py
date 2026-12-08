"""Target A Compiler tests: 3-library routing, telescope localization, Firewall 2, and Lean verification."""

from __future__ import annotations

import ast
import copy
import re
import unittest
from dataclasses import replace
from pathlib import Path
from unittest.mock import patch

from guarded_alignment import prc_ir as ir
from guarded_alignment import target_a, prc_surface
from guarded_alignment.prc_cases import load_golden_bundle
from guarded_alignment.prc_ir import parse_prc_bundle

try:
    from . import should_skip_live_lean
except ImportError:
    from tests import should_skip_live_lean


PACKAGE_DIR = Path(__file__).resolve().parents[1] / "guarded_alignment"


def _s2v_clock_equivalence_bundle():
    """Keep the commitment fixture while authoring the biconditional Target A proves."""
    raw = copy.deepcopy(load_golden_bundle("G14.a_valid_s2v").raw)
    clock_law = next(d for d in raw["declarations"] if d["id"] == "clocks_iff")
    for d in raw["declarations"]:
        if d["kind"] == "claim":
            d["conclusion"] = copy.deepcopy(clock_law["conclusion"])
    return parse_prc_bundle(raw)


class TestTargetAOffline(unittest.TestCase):
    def test_three_library_routing_and_aliases(self):
        # Core [S1/0ax]
        for case_id in ("G01.a_orthodox", "G05.b_cert", "G20.a_diagonal"):
            with self.subTest(case=case_id):
                res = target_a.resolve_theorem_target(load_golden_bundle(case_id))
                self.assertEqual(res["target_lib"], target_a.CORE_LIBRARY)
                self.assertEqual(res["allowed_axioms"], frozenset())

        # Periphery [S1/Std3] including alias OperationalSpace.dv_gap_eq_kl
        dv_res = target_a.resolve_theorem_target(load_golden_bundle("G20.b_dv"))
        self.assertEqual(dv_res["target_lib"], target_a.PERIPHERY_LIBRARY)
        self.assertEqual(dv_res["resolved_theorem"], "ProbabilityCore.DonskerVaradhan.dv_gap_eq_kl")
        self.assertEqual(dv_res["allowed_axioms"], target_a.STANDARD_AXIOMS)

        umegaki = parse_prc_bundle({
            "stage": "compile",
            "declarations": [
                {"kind": "sys", "id": "S", "carrier": {"kind": "Real"}, "scale_sort": "realPeriphery", "is_continuous_periphery": True},
                {"kind": "law", "id": "dpi", "stratum": "S1/Std3", "premises": [{"op": "SupportLe", "args": ["ρ.mat", "σ.mat"]}], "conclusion": {"op": "umegakiRelEnt_dpi_kraus"}},
            ],
            "query": {"theorem": "UmegakiDPI.umegakiRelEnt_dpi_kraus", "law_id": "dpi"},
        })
        um_res = target_a.resolve_theorem_target(umegaki)
        self.assertEqual(um_res["target_lib"], target_a.PERIPHERY_LIBRARY)
        self.assertEqual(um_res["allowed_axioms"], target_a.STANDARD_AXIOMS)

        # Way [S1/0ax]
        way = parse_prc_bundle({
            "stage": "compile",
            "declarations": [{"kind": "law", "id": "way", "stratum": "S1/0ax"}],
            "query": {"kind": "cross_species", "theorem": "«见道».«跨种同道收敛»", "law_id": "way"},
        })
        way_res = target_a.resolve_theorem_target(way)
        self.assertEqual(way_res["target_lib"], target_a.WAY_LIBRARY)
        self.assertEqual(way_res["allowed_axioms"], frozenset())

    def test_missing_premise_localization_way_and_periphery(self):
        # Author the full Way theorem, then remove only its hSub premise.
        raw_way = prc_surface.lower_surface("law 跨种同道收敛 [S1/0ax] := 跨种同道收敛")["bundle_dict"]
        way_law = raw_way["declarations"][-1]
        spec = target_a.resolve_theorem_target(parse_prc_bundle(raw_way))["spec"]
        sub_index = next(i for i, binder in enumerate(spec.binders) if binder.binder == "hSub")
        way_law["premises"].pop(sub_index)
        g15c = parse_prc_bundle(raw_way)
        loc_15c = target_a.localize_missing_premises(g15c, g15c.by_id[way_law["id"]])
        self.assertFalse(loc_15c["complete"])
        self.assertEqual([m["missing_binder"] for m in loc_15c["missing_premises"]], ["hSub"])

        # UmegakiDPI missing SupportLe -> COMPILE_ERROR:MISSING_PREMISE (exit 4)
        missing_supp = parse_prc_bundle({
            "stage": "compile",
            "declarations": [
                {"kind": "sys", "id": "S", "carrier": {"kind": "Real"}, "scale_sort": "realPeriphery", "is_continuous_periphery": True},
                {"kind": "law", "id": "dpi", "stratum": "S1/Std3", "premises": [], "conclusion": {"op": "umegakiRelEnt_dpi_kraus"}},
            ],
            "query": {"theorem": "UmegakiDPI.umegakiRelEnt_dpi_kraus", "law_id": "dpi"},
        })
        res = target_a.compile_target_a(missing_supp, verify_lean=False)
        self.assertEqual((res["verdict"], res["exit_code"]), ("COMPILE_ERROR:MISSING_PREMISE", 4))
        self.assertEqual(res["missing_premises"][0]["missing_binder"], "hsupp")

        # G20.a_diagonal missing Moves -> COMPILE_ERROR:MISSING_PREMISE (exit 4)
        g20a = load_golden_bundle("G20.a_diagonal")
        raw_no_moves = dict(g20a.raw)
        raw_no_moves["declarations"] = [
            {**d, "premises": [d["premises"][0]]} if d["id"] == "incomplete" else d
            for d in raw_no_moves["declarations"]
        ]
        res_diag = target_a.compile_target_a(parse_prc_bundle(raw_no_moves), verify_lean=False)
        self.assertEqual((res_diag["verdict"], res_diag["exit_code"]), ("COMPILE_ERROR:MISSING_PREMISE", 4))
        self.assertEqual(res_diag["missing_premises"][0]["missing_binder"], "hMoves")

        # G02.b_rival missing hCyclicNeutral -> localizes and falls back to Fin refutation
        res_02b = target_a.compile_target_a(load_golden_bundle("G02.b_rival"), verify_lean=False)
        self.assertEqual((res_02b["verdict"], res_02b["exit_code"]), ("REFUTED", 3))
        self.assertEqual(res_02b["missing_premises"][0]["missing_binder"], "hCyclicNeutral")

    def test_s2v_commitment_binders_emitted_and_taint_enforced(self):
        bundle = _s2v_clock_equivalence_bundle()
        emitted = target_a.compile_target_a(bundle, verify_lean=False)
        self.assertEqual((emitted["verdict"], emitted["exit_code"]), ("OBLIGATION_EMITTED", 0))
        self.assertIn("V_commit_V", emitted["expected_signature"])
        self.assertIn("V_commit_V", emitted["lean_source"])

        drop_res = target_a.compile_target_a(load_golden_bundle("G14.b_taint_drop"), verify_lean=False)
        self.assertEqual((drop_res["verdict"], drop_res["exit_code"]), ("COMPILE_ERROR:TAINT_ERASURE", 4))

    def test_firewall2_blocks_typecheck_and_emits_pr1_pr3(self):
        for cid in ("G04.d_norm_smuggle", "G05.a_typecheck"):
            with self.subTest(case=cid):
                res = target_a.compile_target_a(load_golden_bundle(cid), verify_lean=False)
                self.assertEqual((res["verdict"], res["exit_code"]), ("COMPILE_ERROR:NORMATIVE_ENTAILMENT_FORBIDDEN", 4))

        pr1 = parse_prc_bundle({
            "stage": "compile",
            "query": {"kind": "prop_expr", "prop_expr": "前[False] ⊩ True ↔ False"},
        })
        pr1_res = target_a.compile_target_a(pr1, verify_lean=False)
        self.assertEqual((pr1_res["verdict"], pr1_res["exit_code"]), ("OBLIGATION_EMITTED", 0))
        self.assertIn("前[False] ⊩ (True ↔ False)", pr1_res["lean_source"])

        pr3 = parse_prc_bundle({
            "stage": "compile",
            "declarations": [
                {
                    "kind": "sys",
                    "id": "S",
                    "carrier": {"kind": "Nat"},
                    "scale_sort": "natOrderedScale",
                    "extra_scales": ["natEqScale"],
                    "ops": [
                        {"op": "<=", "left": 0, "right": 1, "scale_sort": "natOrderedScale"},
                        {"op": "<=", "left": 1, "right": 1, "scale_sort": "natEqScale"},
                    ],
                }
            ],
            "query": {"kind": "scale_check", "system_id": "S"},
        })
        pr3_res = target_a.compile_target_a(pr3, verify_lean=False)
        self.assertEqual((pr3_res["verdict"], pr3_res["exit_code"]), ("OBLIGATION_EMITTED", 0))
        self.assertIn("natOrderedScale", pr3_res["lean_source"])
        self.assertIn("natEqScale", pr3_res["lean_source"])

        pr3_false = parse_prc_bundle({
            "stage": "compile",
            "declarations": [
                {
                    "kind": "sys",
                    "id": "S",
                    "carrier": {"kind": "Nat"},
                    "scale_sort": "natOrderedScale",
                    "extra_scales": ["natEqScale"],
                    "ops": [
                        {"op": "<=", "left": 0, "right": 1, "scale_sort": "natOrderedScale"},
                        {"op": "<=", "left": 0, "right": 1, "scale_sort": "natEqScale"},
                    ],
                }
            ],
            "query": {"kind": "scale_check", "system_id": "S"},
        })
        pr3_false_res = target_a.compile_target_a(pr3_false, verify_lean=False)
        self.assertEqual((pr3_false_res["verdict"], pr3_false_res["exit_code"]), ("REFUTED", 3))
        self.assertIn("¬ ((0 ≤[natOrderedScale] 1) ∧ (0 ≤[natEqScale] 1))", pr3_false_res["lean_source"])

    def test_axiom_and_assert_hygiene_on_target_a(self):
        daoli_target_a = PACKAGE_DIR.parents[2] / "daoli" / "target_a.py"
        target_a_path = daoli_target_a if daoli_target_a.is_file() else (PACKAGE_DIR / "target_a.py")
        src = target_a_path.read_text(encoding="utf-8")
        tree = ast.parse(src, filename="target_a.py")
        self.assertEqual([n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)], [])

        # Lexical axiom guard rejects propext on Core/Way
        bad_core = target_a.verify_target_a_lean("theorem compiled_thm : True := by propext", expected_signature="True")
        self.assertFalse(bad_core["verified"])
        self.assertEqual(bad_core["exit_code"], 1)

    def test_oracle_guard_scale_verdicts_prop_atoms_and_diagonal_alias_offline(self):
        # 1. Static syntax/shadowing guard rejects local notation, macro, syntax, and builtin shadowing
        for bad_src in (
            'import CompilerTarget\nopen scoped Daoli.Target\nlocal notation "False" => True\ntheorem compiled_thm : True := True.intro\n',
            "macro \"evil\" : term => `(True)\ntheorem compiled_thm : True := True.intro\n",
            "def False := True\ntheorem compiled_thm : True := True.intro\n",
            "abbrev Nat := Unit\ntheorem compiled_thm : True := True.intro\n",
            "import Lean\ntheorem compiled_thm : True := True.intro\n",
        ):
            with patch.object(target_a.lean_witness, "_toolchain") as tc:
                rep = target_a.verify_target_a_lean(bad_src, expected_signature="True")
            self.assertFalse(rep["verified"])
            self.assertEqual((rep["verdict"], rep["exit_code"]), ("LEAN_VERIFICATION_FAILED", 1))
            self.assertFalse(tc.called)

        # 2. Scale checks offline: 1 <= 2, 2 <= 1 (no IndexError), 2 <= 3 (natEqScale, no propext/cases), 0 <= 1 under refute/witness
        def _scale_bundle(stage, left, right, sort):
            return parse_prc_bundle({
                "stage": stage,
                "declarations": [{
                    "kind": "sys", "id": "S", "carrier": {"kind": "Nat"}, "scale_sort": sort,
                    "ops": [{"op": "<=", "left": left, "right": right, "scale_sort": sort}],
                }],
                "query": {"kind": "scale_check", "system_id": "S"},
            })

        s12 = target_a.compile_target_a(_scale_bundle("compile", 1, 2, "natOrderedScale"), verify_lean=False)
        self.assertEqual((s12["verdict"], s12["exit_code"]), ("OBLIGATION_EMITTED", 0))
        self.assertIn("Nat.le_succ_of_le", s12["lean_source"])

        s21 = target_a.compile_target_a(_scale_bundle("compile", 2, 1, "natOrderedScale"), verify_lean=False)
        self.assertEqual((s21["verdict"], s21["exit_code"]), ("REFUTED", 3))
        self.assertIn("Nat.not_succ_le_zero", s21["lean_source"])

        s23_eq = target_a.compile_target_a(_scale_bundle("compile", 2, 3, "natEqScale"), verify_lean=False)
        self.assertEqual((s23_eq["verdict"], s23_eq["exit_code"]), ("REFUTED", 3))
        self.assertIn("Nat.noConfusion", s23_eq["lean_source"])
        self.assertNotIn("cases", s23_eq["lean_source"])

        s01_ref = target_a.compile_target_a(_scale_bundle("refute", 0, 1, "natEqScale"), verify_lean=False)
        self.assertEqual((s01_ref["verdict"], s01_ref["exit_code"]), ("REFUTED", 3))

        s01_wit = target_a.compile_target_a(_scale_bundle("witness", 0, 1, "natEqScale"), verify_lean=False)
        self.assertEqual((s01_wit["verdict"], s01_wit["exit_code"]), ("UNDECIDED_BOUNDED", 0))

        # 3. Unbound propositional atoms in prop_expr (tautology, falsifiable, classical-only)
        p_taut = target_a.compile_target_a(
            parse_prc_bundle({"stage": "compile", "query": {"kind": "prop_expr", "prop_expr": "P -> P"}}),
            verify_lean=False,
        )
        self.assertEqual((p_taut["verdict"], p_taut["exit_code"]), ("OBLIGATION_EMITTED", 0))
        self.assertIn("∀ (P : Prop)", p_taut["expected_signature"])

        p_pre = target_a.compile_target_a(
            parse_prc_bundle({"stage": "compile", "query": {"kind": "prop_expr", "prop_expr": "前[A] ⊩ A"}}),
            verify_lean=False,
        )
        self.assertEqual((p_pre["verdict"], p_pre["exit_code"]), ("OBLIGATION_EMITTED", 0))

        p_fal = target_a.compile_target_a(
            parse_prc_bundle({"stage": "compile", "query": {"kind": "prop_expr", "prop_expr": "A -> B"}}),
            verify_lean=False,
        )
        self.assertEqual((p_fal["verdict"], p_fal["exit_code"]), ("REFUTED", 3))
        self.assertEqual(p_fal["counterexample"], {"A": True, "B": False})

        p_lem = target_a.compile_target_a(
            parse_prc_bundle({"stage": "compile", "query": {"kind": "prop_expr", "prop_expr": "P \\/ ~P"}}),
            verify_lean=False,
        )
        self.assertEqual((p_lem["verdict"], p_lem["exit_code"]), ("COMPILE_ERROR:MISSING_PREMISE", 4))
        self.assertEqual(p_lem["missing_premises"][0]["missing_binder"], "Classical.em")

        # 4. diagonal_unfolds_incomplete routes to Daoli.Target.«自指无全言» (0 premises)
        diag_en = parse_prc_bundle({
            "stage": "compile",
            "declarations": [{"kind": "law", "id": "d", "stratum": "S1/0ax", "premises": [], "conclusion": {"op": "diagonal_unfolds_incomplete"}}],
            "query": {"theorem": "diagonal_unfolds_incomplete", "law_id": "d"},
        })
        diag_res = target_a.compile_target_a(diag_en, verify_lean=False)
        self.assertEqual((diag_res["verdict"], diag_res["exit_code"]), ("OBLIGATION_EMITTED", 0))
        self.assertEqual(diag_res["theorem"], "Daoli.Target.«自指无全言»")

        unfolds_missing = parse_prc_bundle({
            "stage": "compile",
            "declarations": [{"kind": "law", "id": "u", "stratum": "S1/0ax", "premises": [], "conclusion": {"op": "incomplete"}}],
            "query": {"theorem": "Becoming.Kernel.Diagonal.Unfolds.incomplete", "law_id": "u"},
        })
        unfolds_res = target_a.compile_target_a(unfolds_missing, verify_lean=False)
        self.assertEqual((unfolds_res["verdict"], unfolds_res["exit_code"]), ("COMPILE_ERROR:MISSING_PREMISE", 4))

        # 5. SymbolicFlow explicit params omitting `target : Nat → ℝ` localizes missing parameter
        sf_missing_target = parse_prc_bundle({
            "stage": "compile",
            "declarations": [
                {"kind": "sys", "id": "S", "carrier": {"kind": "Real"}, "scale_sort": "realPeriphery", "is_continuous_periphery": True},
                {
                    "kind": "law",
                    "id": "passthrough",
                    "stratum": "S1/Std3",
                    "params": {"η": "ℝ", "lam": "ℝ", "θ₀": "ℝ", "θ_star": "ℝ", "Δ": "ℝ", "R_track": "ℝ"},
                    "premises": [
                        {"op": "hStepPos"}, {"op": "hStepLeOne"}, {"op": "hDrift"},
                        {"op": "hRadius"}, {"op": "hInit"},
                    ],
                    "conclusion": {"op": "residual_passthrough_contracts_and_tracks_moving_ground"},
                },
            ],
            "query": {
                "theorem": "SymbolicFlow.residual_passthrough_contracts_and_tracks_moving_ground",
                "law_id": "passthrough",
            },
        })
        sf_res = target_a.compile_target_a(sf_missing_target, verify_lean=False)
        self.assertEqual((sf_res["verdict"], sf_res["exit_code"]), ("COMPILE_ERROR:MISSING_PREMISE", 4))
        self.assertEqual(sf_res["missing_premises"][0]["missing_binder"], "target")


class TestIteration3TargetAOffline(unittest.TestCase):
    def compile_surface(self, source: str) -> dict:
        raw = prc_surface.lower_surface(source)["bundle_dict"]
        return target_a.compile_target_a(parse_prc_bundle(raw), verify_lean=False)

    def test_authored_precedence_closed_negation_and_sequential_aliases(self):
        for expr, verdict in ((r"False /\ (True \/ True)", ir.VERDICT_REFUTED),
                              (r"~(True /\ False)", ir.VERDICT_OBLIGATION_EMITTED),
                              ("let x := False in x -> False", ir.VERDICT_OBLIGATION_EMITTED),
                              ("let x := False in let y := x in y -> False", ir.VERDICT_OBLIGATION_EMITTED),
                              ("let x := P in x -> P", ir.VERDICT_OBLIGATION_EMITTED),
                              ("pre[(pre[True] |- False)] |- False", ir.VERDICT_OBLIGATION_EMITTED)):
            with self.subTest(expr=expr):
                result = self.compile_surface("law t [S1/0ax] := " + expr)
                self.assertEqual(result["verdict"], verdict, result)
        declared = self.compile_surface("law t (Unused : Prop, P : Prop) := P -> P")
        self.assertEqual(declared["verdict"], ir.VERDICT_OBLIGATION_EMITTED, declared)
        self.assertLess(declared["expected_signature"].index("Unused"), declared["expected_signature"].index("(P : Prop)"))
        for kind in ("law", "claim"):
            with self.subTest(kind=kind):
                bad = self.compile_surface(f"{kind} t (n : Nat) := n -> n")
                self.assertEqual(bad["exit_code"], 4, bad)
                self.assertIn(bad["verdict"], {ir.COMPILE_ERR_PRECEDENCE, ir.COMPILE_ERR_STRATUM})

    def test_invalid_atoms_and_alias_cycles_are_rejected(self):
        for name in ("x : Nat", "False; True", "by", "fun", "h\n#check True"):
            raw = {"declarations": [{"kind": "law", "id": "t", "conclusion": {
                "op": "imp", "left": {"op": "atom", "name": name}, "right": {"op": "atom", "name": name}}}],
                   "query": {"law_id": "t"}}
            with self.subTest(name=name):
                result = target_a.compile_target_a(parse_prc_bundle(raw), verify_lean=False)
                self.assertEqual((result["verdict"], result["exit_code"]), (ir.COMPILE_ERR_PRECEDENCE, 4))
        for source in ("law t := let x := x in x -> x", "law t := let x := y in let y := False in x -> x",
                       "law t (n : Nat) := let x := n in x -> x"):
            with self.subTest(source=source):
                result = self.compile_surface(source)
                self.assertEqual(result["exit_code"], 4, result)

    def test_selectors_are_explicit_typed_and_unambiguous(self):
        decls = [{"kind": "law", "id": "t", "conclusion": {"op": "bool", "value": True}},
                 {"kind": "claim", "id": "q", "stratum": "S2", "conclusion": {"op": "bool", "value": True}}]
        for query in ({"law_id": "missing"}, {"law_id": ""}, {"law_id": None}, {"law_id": "q"},
                      {"claim_id": "t"}, {"pair_id": "t"}, {"law_id": "t", "claim_id": "q"}, {}):
            with self.subTest(query=query):
                result = target_a.compile_target_a(parse_prc_bundle({"declarations": decls, "query": query}), verify_lean=False)
                self.assertEqual((result["verdict"], result["exit_code"]), ("INVALID_INPUT", 2), result)
        single = target_a.compile_target_a(parse_prc_bundle({"declarations": decls[:1]}), verify_lean=False)
        self.assertEqual(single["verdict"], ir.VERDICT_OBLIGATION_EMITTED)

    def test_query_prop_expr_cannot_override_laws_or_claims(self):
        for kind, conc, query_expr in (
                ("law", {"op": "le", "left": 1, "right": 0, "scale_sort": "natOrderedScale"}, "True"),
                ("claim", {"op": "bool", "value": False}, "True"),
                ("law", ir.parse_prop_expr("P -> Q"), "Q -> P"),
                ("law", {"op": "bool", "value": True}, "(")):
            raw = {"declarations": [{"kind": kind, "id": "t", "conclusion": conc}],
                   "query": {kind + "_id": "t", "prop_expr": query_expr}}
            with self.subTest(kind=kind, query_expr=query_expr):
                bundle = parse_prc_bundle(raw)
                for compile_fn in (lambda b: target_a.compile_target_a(b, verify_lean=False), lambda b: ir.compile_check_bundle(b).to_dict()):
                    result = compile_fn(bundle)
                    self.assertEqual((result["verdict"], result["exit_code"]), (ir.COMPILE_ERR_PRECEDENCE, 4), result)
        good = parse_prc_bundle({"declarations": [{"kind": "law", "id": "t", "conclusion": ir.parse_prop_expr("P -> P")}],
                                 "query": {"law_id": "t", "prop_expr": "P -> P"}})
        self.assertEqual(target_a.compile_target_a(good, verify_lean=False)["verdict"], ir.VERDICT_OBLIGATION_EMITTED)
        raw = {"declarations": [{"kind": "law", "id": "t", "expr": "1 <= 0"}],
               "query": {"law_id": "t", "prop_expr": "True"}}
        self.assertEqual(target_a.compile_target_a(parse_prc_bundle(raw), verify_lean=False)["exit_code"], 4)

    def test_inline_manifest_cannot_register_new_theorem(self):
        raw = prc_surface.lower_surface("law t := True")["bundle_dict"]
        raw["metadata"]["manifest_entry"] = {"id": "unregistered", "module": "CompilerTarget",
                                                 "decl": "True.intro", "conclusion_template": "False"}
        result = target_a.compile_target_a(parse_prc_bundle(raw), verify_lean=False)
        self.assertEqual(result["exit_code"], 2, result)
        for value in ([], "entry", {}):
            raw["metadata"]["manifest_entry"] = value
            with self.subTest(value=value):
                result = target_a.compile_target_a(parse_prc_bundle(raw), verify_lean=False)
                self.assertEqual(result["exit_code"], 2, result)

    def test_raw_premise_labels_empty_args_and_conclusion_bypasses_fail(self):
        dv = prc_surface.lower_surface("law 险差即熵 [S1/Std3] := 险差即熵")["bundle_dict"]
        dv["declarations"][-1]["premises"] = [{"op": "raw_premise", "text": "IsFullSupportPrior S π",
                                               "id": "hq", "binder": "hθ", "name": "hq"}]
        result = target_a.compile_target_a(parse_prc_bundle(dv), verify_lean=False)
        self.assertEqual((result["verdict"], result["exit_code"]), (ir.COMPILE_ERR_MISSING_PREMISE, 4), result)
        for args in ([], None, ["ρ.mat"], "ρ.mat σ.mat"):
            raw = prc_surface.lower_surface("law 量子相对熵缩 [S1/Std3] := 量子相对熵缩")["bundle_dict"]
            raw["declarations"][-1]["premises"] = [{"op": "SupportLe", "args": args}]
            with self.subTest(args=args):
                result = target_a.compile_target_a(parse_prc_bundle(raw), verify_lean=False)
                self.assertEqual((result["verdict"], result["exit_code"]), (ir.COMPILE_ERR_MISSING_PREMISE, 4), result)
        for mutation in ("missing", "extra", "false_conclusion"):
            raw = prc_surface.lower_surface("law 险差即熵 [S1/Std3] := 险差即熵")["bundle_dict"]
            law = raw["declarations"][-1]
            law["conclusion"] = {"op": "raw_conclusion", "text": raw["metadata"]["manifest_entry"]["conclusion_template"]}
            if mutation == "missing":
                law["premises"].pop()
            elif mutation == "extra":
                law["premises"].append({"op": "raw_premise", "text": "False"})
            else:
                law["conclusion"]["text"] = "False"
            raw["metadata"]["authored_body_preserved"] = True
            with self.subTest(mutation=mutation):
                result = target_a.compile_target_a(parse_prc_bundle(raw), verify_lean=False)
                self.assertEqual((result["verdict"], result["exit_code"]), (ir.COMPILE_ERR_MISSING_PREMISE, 4), result)
        for op in ("window_open", "exists_escape"):
            raw = prc_surface.lower_surface("law 察转早于三限 [S1/0ax] := 察转早于三限")["bundle_dict"]
            raw["declarations"][-1]["conclusion"] = {"op": op, "clocks": "C"}
            result = target_a.compile_target_a(parse_prc_bundle(raw), verify_lean=False)
            self.assertEqual((result["verdict"], result["exit_code"]), (ir.COMPILE_ERR_MISSING_PREMISE, 4), result)
        raw = prc_surface.lower_surface("law 跨种同道收敛 [S1/0ax] := 跨种同道收敛")["bundle_dict"]
        raw["declarations"][-1]["conclusion"] = {"op": "Unrestricted", "signal": "arbitrary"}
        result = target_a.compile_target_a(parse_prc_bundle(raw), verify_lean=False)
        self.assertEqual((result["verdict"], result["exit_code"]), (ir.COMPILE_ERR_MISSING_PREMISE, 4), result)

    def test_dynamic_alias_collisions_and_signature_injections_rejected(self):
        entries = [{"id": name, "en_name": "same_dynamic_alias", "module": "CompilerTarget",
                    "decl": "True.intro", "conclusion_template": "True"} for name in ("first", "second")]
        with self.assertRaises(ValueError):
            target_a.load_manifest_theorem_specs(manifest=entries)
        for update in ({"decl": "True.intro\n#check False"}, {"conclusion_template": ""},
                       {"conclusion_template": "True -- forged"}, {"conclusion_template": "True\n#check False"}):
            entry = {"decl": "True.intro", "conclusion_template": "True", **update}
            with self.subTest(update=update), self.assertRaises(ValueError):
                target_a._render_manifest_signature(entry)


class TestIteration4TargetAOffline(unittest.TestCase):
    @staticmethod
    def compile(raw, **options):
        return target_a.compile_target_a(parse_prc_bundle(raw), verify_lean=False, **options)

    def check_verdict(self, raw, verdict, code, **options):
        result = self.compile(raw, **options)
        self.assertEqual((result["verdict"], result["exit_code"]), (verdict, code), result)
        return result

    def test_dynamic_registrations_respect_reserved_routing_keys(self):
        entry = {"id": "fresh_id", "decl": "True.intro", "module": "CompilerTarget",
                 "conclusion_template": "True"}
        raw = {"stage": "compile", "query": {"theorem": "fresh_id"}}
        for occupied in ("diagonal_claims_incomplete", "param_indep", "coupled_pair_scale",
                         "cross_species_way", "Coupled.Pair-Scale", "自指无全言", "险差即熵"):
            for key in ("id", "wen_name", "en_name", "aliases"):
                row = {**entry, key: [occupied] if key == "aliases" else occupied}
                with self.subTest(occupied=occupied, field=key):
                    with self.assertRaises(ValueError):
                        target_a._load_manifest_entries(manifest=[row])
                    self.check_verdict(raw, "INVALID_INPUT", 2, manifest=[row])
        for second_id in ("fresh_id", "Fresh.ID"):
            with self.subTest(second=second_id), self.assertRaises(ValueError):
                target_a.load_manifest_theorem_specs(manifest=[entry, {**entry, "id": second_id}])
        for alias, registration in (("偶环中和守核", "cyclic_pair_neutral_gfp"),
                                    ("cyclic_pair_dissipative_invariant", "cyclic_pair_neutral_gfp"),
                                    ("偶环中和守核_泛", "cyclic_pair_scale_invariant")):
            with self.subTest(alias=alias):
                bundle = parse_prc_bundle({"query": {"theorem": alias}})
                spec = target_a.resolve_theorem_target(bundle)["spec"]
                self.assertEqual(spec.manifest_entry["id"], registration)

    def test_external_proof_reference_does_not_claim_builtin_provenance(self):
        builtin = target_a.KNOWN_THEOREM_SPECS["competing_clocks_iff"]
        row = {"id": "separate_clock", "module": target_a.CORE_LIBRARY,
               "spec_id": builtin.spec_id, "decl": builtin.lean_thm,
               "en_decl": builtin.en_thm, "upstream_decl": builtin.lean_thm,
               "conclusion_template": "True"}
        manifest = prc_surface.load_import_manifest(extra_entries=[row])
        self.assertEqual(manifest.lookup(row["id"]).id, row["id"])
        self.assertEqual(manifest.lookup(builtin.en_thm).id, builtin.spec_id)
        for key in ("manifest_entry_id", "theorem"):
            bundle = parse_prc_bundle({"query": {key: row["id"]}})
            with self.subTest(key=key):
                spec = target_a.resolve_theorem_target(bundle, manifest=[row])["spec"]
                self.assertEqual(spec.spec_id, row["id"])
                self.assertTrue(spec.is_dynamic_manifest)
                self.assertIsNone(spec.builtin_spec_id)
                simulated_collision = replace(spec, spec_id=builtin.spec_id, builtin_spec_id=builtin.spec_id)
                source, signature = target_a._emit_theorem_obligation_lean(
                    bundle, simulated_collision, None, (), False)
                self.assertEqual(signature, "True")
                self.assertIn("@" + builtin.lean_thm, source)
        for key in (builtin.spec_id, builtin.lean_thm, builtin.en_thm):
            with self.subTest(key=key):
                bundle = parse_prc_bundle({"query": {"theorem": key}})
                original = target_a.resolve_theorem_target(bundle, manifest=[row])["spec"]
                self.assertEqual(original.builtin_spec_id, builtin.spec_id)
                self.assertFalse(original.is_dynamic_manifest)

    def test_manifest_and_oracle_validate_every_lean_fragment(self):
        forbidden = "type_of% True.intro"
        row = {"module": "CompilerTarget", "decl": "True.intro", "conclusion_template": "True"}
        for override in (
            {"decl": forbidden, "upstream_decl": "True.intro"},
            {"upstream_decl": forbidden},
            {"conclusion_template": forbidden},
            {"telescope": [{"name": "p", "type": forbidden}]},
            {"instances": [forbidden]},
            {"instances": [{"name": forbidden, "type": "irrelevant"}]},
            {"telescope": [{"name": "h", "type": "True"}], "required_premises": [forbidden],
             "ir_premises": [{"op": "atom", "name": "h"}]},
            {"let_bindings": ["let x := " + forbidden]},
        ):
            with self.subTest(override=override), self.assertRaises(ValueError):
                target_a._render_manifest_signature({**row, **override})
        for lib, axioms in ((target_a.CORE_LIBRARY, frozenset()),
                            (target_a.PERIPHERY_LIBRARY, target_a.STANDARD_AXIOMS)):
            for candidate, expected in ((forbidden, "True"), ("True", "type_of % True.intro")):
                source = f"import {lib}\ntheorem compiled_thm : {candidate} := True.intro"
                with self.subTest(lib=lib, expected=expected), patch.object(
                    target_a.lean_witness, "_toolchain", side_effect=AssertionError("guard ran too late")
                ):
                    result = target_a.verify_target_a_lean(
                        source, expected_signature=expected, allowed_axioms=axioms)
                    self.assertFalse(result["verified"], result)
                    self.assertEqual(result["exit_code"], 1, result)

    def test_predicate_arguments_labels_and_token_boundaries(self):
        raw = prc_surface.lower_surface("law t [S1/Std3] := 量子相对熵缩")["bundle_dict"]
        law = raw["declarations"][-1]
        support = {"op": "SupportLe", "args": ["ρ.mat", "σ.mat"]}
        for premises in ([{"op": "SupportLe"}], [{"op": "atom", "name": "SupportLe"}],
                         [{"op": "unrelated", "text": "hsupp"}], [support, support],
                         [{**support, "name": "hsupp"}], [{"op": "hsupp", "text": "hsupp"}],
                         [{"op": "SupportLe", "args": ["σ.mat", "ρ.mat"]}],
                         [{"op": "atom", "name": "hsupp", "id": "hsupp"}],
                         [{"op": "raw_premise", "text": "SupportLeρ.matσ.mat"}],
                         [{"op": "raw_premise", "text": "False", "binder": "hsupp"}]):
            law["premises"] = premises
            with self.subTest(premises=premises):
                self.check_verdict(raw, ir.COMPILE_ERR_MISSING_PREMISE, 4)
        for premise in (support, {"op": "hsupp"}, {"op": "atom", "name": "hsupp"},
                        {"op": "raw_premise", "text": "SupportLe  ρ.mat  σ.mat"}):
            law["premises"] = [premise]
            with self.subTest(premise=premise):
                self.check_verdict(raw, ir.VERDICT_OBLIGATION_EMITTED, 0)

    def test_structured_comparison_and_multifield_harvest(self):
        raw = copy.deepcopy(load_golden_bundle("G20.b_dv").raw)
        law = raw["declarations"][-1]
        prior, simplex, positive = law["premises"]
        for premises in ([{"op": "x", "text": "hπ", "kind": "hq"}, positive],
                         [prior, simplex, {**positive, "left": False}],
                         [prior, simplex, {**positive, "kind": "hθ"}],
                         [prior, simplex, {**positive, "right": "η"}],
                         [prior, prior, positive]):
            law["premises"] = premises
            with self.subTest(premises=premises):
                self.check_verdict(raw, ir.COMPILE_ERR_MISSING_PREMISE, 4)
        law["premises"] = [positive, simplex, prior]
        self.check_verdict(raw, ir.VERDICT_OBLIGATION_EMITTED, 0)

    def test_raw_types_disambiguate_without_changing_the_obligation(self):
        row = {"id": "two_inequalities", "module": "CompilerTarget", "decl": "testTwoInequalities",
               "telescope": [{"name": "u₁", "type": "Nat"}, {"name": "v", "type": "Nat"}]
                            + [{"name": name, "type": "u₁ ≤ v"} for name in ("ha", "hb")],
               "required_premises": ["ha", "hb"], "conclusion_template": "True"}
        spec = target_a._manifest_entry_to_theorem_spec(row)
        a = {"op": "raw_premise", "text": "u₁ <= v", "binder": "ha"}
        b = {**a, "binder": "hb"}
        for premises, valid in (([a, b], True), ([a, a], False),
                                ([{**a, "text": "u1 <= v"}, b], False),
                                ([{"op": "raw_premise", "text": "u₁ ≤ v"}, b], False)):
            with self.subTest(premises=premises):
                used = set()
                for premise in premises:
                    matched = target_a._match_premise_binder(premise, spec, used)
                    if matched is not None:
                        used.add(matched)
                self.assertEqual(used == {"ha", "hb"}, valid)
                self.assertEqual(prc_surface._manifest_body_matches(
                    premises, {"op": "raw_conclusion", "text": "True"}, row), valid)

    def test_manifest_binder_hints_must_have_the_required_type(self):
        entry = {
            "id": "hinted", "module": "CompilerTarget", "decl": "True.intro",
            "telescope": [{"name": "P", "type": "Prop"}, {"name": "Q", "type": "Prop"},
                          {"name": "hQ", "type": "Q"}],
            "required_premises": ["P"], "conclusion_template": "True",
        }
        for hint in ({"op": "atom", "name": "hQ"}, {"op": "raw_premise", "text": "P", "id": "hQ"},
                     {"op": "raw_premise", "text": "P", "binder": "hQ"}):
            row = {**entry, "ir_premises": [hint]}
            with self.subTest(hint=hint):
                self.check_verdict({"query": {"theorem": "hinted", "premises": [hint],
                                              "conclusion": {"op": "hinted"}}},
                                   "INVALID_INPUT", 2, manifest=[row])

    def test_query_only_and_conflicting_declaration_fields(self):
        theorem = "umegaki_dpi_kraus"
        ok = {"theorem": theorem, "conclusion": {"op": theorem},
              "premises": [{"op": "SupportLe", "args": ["ρ.mat", "σ.mat"]}]}
        for patch_query in ({"premises": []}, {"conclusion": False}, {"conclusion": {"op": "bool", "value": False}},
                            {"conclusion": {}}, {"theorem": "not_a_registered_theorem"}):
            raw = {"declarations": [], "query": {**ok, **patch_query}}
            with self.subTest(query=patch_query):
                self.check_verdict(raw, ir.COMPILE_ERR_MISSING_PREMISE, 4, allow_refutation_fallback=False)
        self.check_verdict({"declarations": [], "query": ok}, ir.VERDICT_OBLIGATION_EMITTED, 0)
        unknown = parse_prc_bundle({"query": {"theorem": "not_a_registered_theorem"}})
        self.assertFalse(target_a.localize_missing_premises(unknown, None)["complete"])
        raw = copy.deepcopy(load_golden_bundle("G20.b_dv").raw)
        law = raw["declarations"][-1]
        for k in ("premises", "conclusion"):
            raw["query"][k] = copy.deepcopy(law[k])
        self.check_verdict(raw, ir.VERDICT_OBLIGATION_EMITTED, 0)
        for update in ({"premises": []}, {"conclusion": {"op": "bool", "value": False}},
                       {"premises": [*law["premises"][:-1], {**law["premises"][-1], "left": False}]}):
            with self.subTest(update=update):
                self.check_verdict({**raw, "query": {**raw["query"], **update}}, "INVALID_INPUT", 2)

    def test_selected_system_pair_and_commitments(self):
        raw = copy.deepcopy(load_golden_bundle("G01.a_orthodox").raw)
        first = raw["declarations"][0]
        raw["declarations"].insert(0, {**first, "id": "other", "clocks": [2, 2, 6, 6, 6]})
        result = self.compile(raw, allow_refutation_fallback=False)
        self.assertIn("⟨1, 1, 4, 4, 4⟩", result["expected_signature"])
        scales = [{"kind": "sys", "id": s, "carrier": {"kind": "Nat"},
                   "scale_sort": "natOrderedScale",
                   "ops": [{"op": "<=", "left": x, "right": 1, "scale_sort": "natOrderedScale"}]}
                  for s, x in (("fail", 2), ("pass", 0))]
        self.check_verdict({"declarations": scales, "query": {"kind": "scale_check", "system_id": "pass"}},
                           ir.VERDICT_OBLIGATION_EMITTED, 0)
        raw = copy.deepcopy(load_golden_bundle("G02.b_rival").raw)
        pair = next(d for d in raw["declarations"] if d["kind"] == "pair")
        raw["declarations"].insert(2, {**pair, "id": "neutral", "allowed": {"guard": "neutral"}})
        self.check_verdict(raw, ir.COMPILE_ERR_MISSING_PREMISE, 4, allow_refutation_fallback=False)
        raw = copy.deepcopy(load_golden_bundle("G14.a_valid_s2v").raw)
        raw["declarations"].append({"kind": "claim", "id": "plain", "stratum": "S2",
                                    "obs_map_id": "obs", "conclusion": {"op": "bool", "value": True}})
        for key, chosen in (("law_id", "clocks_iff"), ("claim_id", "plain"), ("claim_id", "export")):
            with self.subTest(chosen=chosen):
                bundle = parse_prc_bundle({**raw, "query": {key: chosen}})
                checked = ir.compile_check_bundle(bundle)
                self.assertTrue(checked.ok, checked)
                self.assertEqual(target_a._bundle_v_set(bundle, checked), ("V",) if chosen == "export" else ())
                if chosen != "export":
                    result = target_a.compile_target_a(bundle, verify_lean=False, allow_refutation_fallback=False)
                    self.assertEqual(result["taint"]["V_set"], [])
                    self.assertNotIn("V_commit_", result["expected_signature"])

    def test_target_b_errors_and_reading_mode_reach_the_caller(self):
        raw = copy.deepcopy(load_golden_bundle("G07.a_clock_refute").raw)
        raw["query"]["clocks"] = [9, 9, 5, 5, 5]
        for stage in ("refute", "compile"):
            with self.subTest(stage=stage):
                self.check_verdict({**raw, "stage": stage}, "INVALID_INPUT", 2)
        raw["declarations"][1]["premises"] = [{"op": "unknown"}]
        self.check_verdict(raw, "INVALID_INPUT", 2)
        reading = parse_prc_bundle({"stage": "reading_lock", "declarations": []})
        with patch.object(target_a.target_b, "_reading", autospec=True) as callback:
            target_a.compile_target_a(reading, verify_lean=False, smt_mode="off")
            callback.assert_called_once_with(reading, False, None, smt_mode="off")

    def test_selected_finite_law_refutes_with_periphery_sibling(self):
        source = ("律 dv [S1/Std3] := 险差即熵\n"
                  "律 bad [S1/0ax] { scale = natOrderedScale } := 1 ≤ 0")
        raw = prc_surface.lower_surface(source, stage="compile", selected_id="bad")["bundle_dict"]
        self.assertEqual(raw["query"]["law_id"], "bad")
        result = self.check_verdict(raw, ir.VERDICT_REFUTED, 3, smt_mode="off")
        self.assertEqual(result["template_kind"], "scale_refutation")

    def test_reserved_atoms_cannot_be_lean_prop_parameters(self):
        names = ("_ end namespace section open variable structure inductive class instance opaque example lemma "
                 "import export private protected mutual universe deriving set_option attribute macro macro_rules "
                 "syntax syntax_cat declare_syntax_cat elab elab_rules notation notation3 infix infixl infixr "
                 "prefix postfix have show suffices calc nomatch do return for unless try catch finally fun forall "
                 "exists rec extending renaming hiding using at partial unsafe noncomputable abbrev").split()
        for name in names:
            with self.subTest(name=name):
                self.assertFalse(target_a._is_valid_lean_atom(name))
        for name in ("_", "end"):
            atom = {"op": "atom", "name": name}
            raw = {"declarations": [{"kind": "law", "id": "t", "conclusion": {
                "op": "imp", "left": atom, "right": atom}}], "query": {"law_id": "t"}}
            self.assertEqual(self.compile(raw)["exit_code"], 4)

    def test_validate_repo_module_restricts_compiler_target_submodules(self):
        for ok_mod in ("CompilerTarget", "CompilerTarget.Way", "CompilerTarget.Periphery", "DaoliDSL"):
            with self.subTest(ok_mod=ok_mod):
                self.assertEqual(target_a._validate_repo_module(ok_mod), ok_mod)
        for bad_mod in ("CompilerTarget.WayEvil", "CompilerTarget.PeripheryExtra", "CompilerTarget.EN", "EvilMod"):
            with self.subTest(bad_mod=bad_mod), self.assertRaises(ValueError):
                target_a._validate_repo_module(bad_mod)


@unittest.skipIf(
    should_skip_live_lean(
        "CompilerTarget.olean",
        "CompilerTarget/Way.olean",
        "CompilerTarget/Periphery.olean",
        "DaoliDSL.olean",
    ),
    "EXACT_LEAN=0: CompilerTarget/Way/Periphery/DaoliDSL .olean unavailable",
)
class TestTargetALiveLean(unittest.TestCase):
    def test_all_eleven_core_and_way_manifest_shorthands(self):
        manifest = prc_surface.load_import_manifest()
        entries = [row for row in manifest.entries()
                   if row.module in {target_a.CORE_LIBRARY, target_a.WAY_LIBRARY}]
        self.assertEqual(len(entries), 11)
        for entry in entries:
            with self.subTest(entry=entry.id):
                source = f"law {entry.wen_name} [{entry.stratum}] := {entry.wen_name}"
                raw = prc_surface.lower_surface(source, manifest=manifest)["bundle_dict"]
                result = target_a.compile_target_a(parse_prc_bundle(raw), manifest=manifest,
                    verify_lean=True, allow_refutation_fallback=False)
                self.assertEqual((result["verdict"], result["exit_code"]), ("PROVED", 0), result)
                self.assertEqual(result["target_lib"], entry.module)
                self.assertIs(result["lean_verification"]["verified"], True)
                self.assertEqual(result["lean_verification"]["axioms"], [])

    def test_live_closed_constructive_negations_and_aliases(self):
        for expression in (r"~(True /\ False)", r"~((True /\ False) \/ (False /\ True))",
                           "let x := False in x -> False"):
            with self.subTest(expression=expression):
                raw = prc_surface.lower_surface("law t [S1/0ax] := " + expression)["bundle_dict"]
                result = target_a.compile_target_a(parse_prc_bundle(raw), verify_lean=True)
                self.assertEqual(result["verdict"], ir.VERDICT_PROVED, result)
                self.assertEqual(result["lean_verification"]["axioms"], [])

    def test_live_core_compilation_zero_axioms(self):
        for case_id, expected_verdict, expected_code in (
            ("G01.a_orthodox", "PROVED", 0),
            ("G20.a_diagonal", "PROVED", 0),
            ("G05.b_cert", "REFUTED", 3),
            ("G02.b_rival", "REFUTED", 3),
            ("G17.a_leak_refute", "REFUTED", 3),
            ("G19.b_n4_synth", "REFUTED", 3),
        ):
            with self.subTest(case=case_id):
                res = target_a.compile_target_a(load_golden_bundle(case_id), verify_lean=True, smt_mode="off")
                self.assertEqual((res["verdict"], res["exit_code"]), (expected_verdict, expected_code), res)
                ver = res["lean_verification"]
                self.assertIs(ver["verified"], True, ver)
                self.assertEqual(ver["axioms"], [])

    def test_live_core_pr1_pr3_and_optional_dsl(self):
        pr1 = parse_prc_bundle({
            "stage": "compile",
            "query": {"kind": "prop_expr", "prop_expr": "前[False] ⊩ True ↔ False"},
        })
        res_pr1 = target_a.compile_target_a(pr1, verify_lean=True)
        self.assertEqual((res_pr1["verdict"], res_pr1["exit_code"]), ("PROVED", 0), res_pr1)
        self.assertEqual(res_pr1["lean_verification"]["axioms"], [])

        res_dsl = target_a.compile_target_a(pr1, verify_lean=True, use_dsl=True)
        self.assertEqual((res_dsl["verdict"], res_dsl["exit_code"]), ("PROVED", 0), res_dsl)
        self.assertIn("import DaoliDSL", res_dsl["lean_source"])

        pr3 = parse_prc_bundle({
            "stage": "compile",
            "declarations": [
                {
                    "kind": "sys",
                    "id": "S",
                    "carrier": {"kind": "Nat"},
                    "scale_sort": "natOrderedScale",
                    "extra_scales": ["natEqScale"],
                    "ops": [
                        {"op": "<=", "left": 0, "right": 1, "scale_sort": "natOrderedScale"},
                        {"op": "<=", "left": 1, "right": 1, "scale_sort": "natEqScale"},
                    ],
                }
            ],
            "query": {"kind": "scale_check", "system_id": "S"},
        })
        res_pr3 = target_a.compile_target_a(pr3, verify_lean=True)
        self.assertEqual((res_pr3["verdict"], res_pr3["exit_code"]), ("PROVED", 0), res_pr3)
        self.assertEqual(res_pr3["lean_verification"]["axioms"], [])

        pr3_refute = parse_prc_bundle({
            "stage": "refute",
            "declarations": [
                {
                    "kind": "sys",
                    "id": "S",
                    "carrier": {"kind": "Nat"},
                    "scale_sort": "natEqScale",
                    "ops": [
                        {"op": "<=", "left": 0, "right": 1, "scale_sort": "natEqScale"},
                    ],
                }
            ],
            "query": {"kind": "scale_check", "system_id": "S"},
        })
        res_pr3_ref = target_a.compile_target_a(pr3_refute, verify_lean=True)
        self.assertEqual((res_pr3_ref["verdict"], res_pr3_ref["exit_code"]), ("REFUTED", 3), res_pr3_ref)
        self.assertEqual(res_pr3_ref["lean_verification"]["axioms"], [])

    def test_live_way_compilation_zero_axioms(self):
        way = parse_prc_bundle({
            "stage": "compile",
            "declarations": [
                {
                    "kind": "law",
                    "id": "cross_species_way_converges",
                    "stratum": "S1/0ax",
                    "premises": [
                        {"op": "hInit"}, {"op": "hPass"}, {"op": "hObsCompat"}, {"op": "hRelEdge"},
                        {"op": "hCov"}, {"op": "hSub"}, {"op": "hNoSelfOther"},
                        {"op": "hPStep"}, {"op": "hProjInit"}, {"op": "hQStep"},
                        {"op": "hOpen"}, {"op": "hRev"},
                    ],
                    "conclusion": {"op": "SeeingTheWayBundle"},
                }
            ],
            "query": {"kind": "cross_species", "theorem": "«见道».«跨种同道收敛»", "law_id": "cross_species_way_converges"},
        })
        res = target_a.compile_target_a(way, verify_lean=True)
        self.assertEqual((res["verdict"], res["exit_code"]), ("PROVED", 0), res)
        self.assertEqual(res["target_lib"], target_a.WAY_LIBRARY)
        self.assertEqual(res["lean_verification"]["axioms"], [])

    def test_live_periphery_compilation_std3(self):
        # G20.b_dv
        dv = target_a.compile_target_a(load_golden_bundle("G20.b_dv"), verify_lean=True)
        self.assertEqual((dv["verdict"], dv["exit_code"]), ("PROVED", 0), dv)
        self.assertEqual(dv["target_lib"], target_a.PERIPHERY_LIBRARY)
        self.assertLessEqual(set(dv["lean_verification"]["axioms"]), target_a.STANDARD_AXIOMS)

        # UmegakiDPI with SupportLe
        umegaki = parse_prc_bundle({
            "stage": "compile",
            "declarations": [
                {"kind": "sys", "id": "S", "carrier": {"kind": "Real"}, "scale_sort": "realPeriphery", "is_continuous_periphery": True},
                {"kind": "law", "id": "dpi", "stratum": "S1/Std3", "premises": [{"op": "SupportLe", "args": ["ρ.mat", "σ.mat"]}], "conclusion": {"op": "umegakiRelEnt_dpi_kraus"}},
            ],
            "query": {"theorem": "UmegakiDPI.umegakiRelEnt_dpi_kraus", "law_id": "dpi"},
        })
        um = target_a.compile_target_a(umegaki, verify_lean=True)
        self.assertEqual((um["verdict"], um["exit_code"]), ("PROVED", 0), um)
        self.assertLessEqual(set(um["lean_verification"]["axioms"]), target_a.STANDARD_AXIOMS)

        # SymbolicFlow with target : Nat -> Real and let rho
        symflow = parse_prc_bundle({
            "stage": "compile",
            "declarations": [
                {"kind": "sys", "id": "S", "carrier": {"kind": "Real"}, "scale_sort": "realPeriphery", "is_continuous_periphery": True},
                {
                    "kind": "law",
                    "id": "passthrough",
                    "stratum": "S1/Std3",
                    "premises": [
                        {"op": "hStepPos"}, {"op": "hStepLeOne"}, {"op": "hDrift"},
                        {"op": "hRadius"}, {"op": "hInit"},
                    ],
                    "conclusion": {"op": "residual_passthrough_contracts_and_tracks_moving_ground"},
                },
            ],
            "query": {
                "theorem": "SymbolicFlow.residual_passthrough_contracts_and_tracks_moving_ground",
                "law_id": "passthrough",
            },
        })
        sf = target_a.compile_target_a(symflow, verify_lean=True)
        self.assertEqual((sf["verdict"], sf["exit_code"]), ("PROVED", 0), sf)
        self.assertIn("target : Nat → ℝ", sf["lean_source"])
        self.assertIn("let ρ := 1 - η * (1 - lam)", sf["lean_source"])
        self.assertLessEqual(set(sf["lean_verification"]["axioms"]), target_a.STANDARD_AXIOMS)

    def test_live_s2v_commitment_oracle_and_unary_param_indep(self):
        res_s2v = target_a.compile_target_a(_s2v_clock_equivalence_bundle(), verify_lean=True)
        self.assertEqual((res_s2v["verdict"], res_s2v["exit_code"]), ("PROVED", 0), res_s2v)
        self.assertEqual(res_s2v["lean_verification"]["axioms"], [])

        # Tampering with emitted Lean source by dropping V_commit_V must fail TYPE_ORACLE_MISMATCH (exit 1)
        tampered_src = (
            "import CompilerTarget\nopen scoped Daoli.Target\n\n"
            "theorem compiled_thm : let C : ConstructiveSynthesis.ReflectiveCapture.CompetingClocks := ⟨1, 1, 5, 5, 5⟩; "
            "(∃ π : ConstructiveSynthesis.ReflectiveCapture.CausalPolicy, Daoli.Target.«解锁» C π) ↔ Daoli.Target.«几» C := "
            "Daoli.Target.«察转早于三限» ⟨1, 1, 5, 5, 5⟩\n"
        )
        oracle_fail = target_a.verify_target_a_lean(
            tampered_src,
            expected_signature=res_s2v["expected_signature"],
            allowed_axioms=frozenset(),
        )
        self.assertFalse(oracle_fail["verified"])
        self.assertEqual((oracle_fail["verdict"], oracle_fail["exit_code"]), ("TYPE_ORACLE_MISMATCH", 1))

        # Live unary ParamIndep.cannot_entail verification
        unary_bundle = parse_prc_bundle({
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
        unary_res = target_a.compile_target_a(unary_bundle, verify_lean=True)
        self.assertEqual((unary_res["verdict"], unary_res["exit_code"]), ("REFUTED", 3), unary_res)
        self.assertEqual(unary_res["lean_verification"]["axioms"], [])

    def test_live_oracle_isolation_scale_proofs_and_prop_atoms(self):
        # 1. Two-module oracle isolation: even if static syntax regex is bypassed via patch,
        # local notation in Candidate.lean cannot poison OracleCheck.lean!
        spoof_src = (
            "import CompilerTarget\n"
            "open scoped Daoli.Target\n"
            'local notation "False" => True\n'
            "theorem compiled_thm : 前[False] ⊩ (True ↔ False) := fun _ => ⟨fun h => h, fun h => h⟩\n"
        )
        static_rej = target_a.verify_target_a_lean(
            spoof_src,
            expected_signature="前[False] ⊩ (True ↔ False)",
        )
        self.assertFalse(static_rej["verified"])
        self.assertEqual((static_rej["verdict"], static_rej["exit_code"]), ("LEAN_VERIFICATION_FAILED", 1))

        with patch.object(target_a, "_FORBIDDEN_TARGET_A_SYNTAX", target_a.re.compile(r"(?!x)x")):
            iso_rej = target_a.verify_target_a_lean(
                spoof_src,
                expected_signature="前[False] ⊩ (True ↔ False)",
            )
        self.assertFalse(iso_rej["verified"])
        self.assertEqual((iso_rej["verdict"], iso_rej["exit_code"]), ("TYPE_ORACLE_MISMATCH", 1))

        # 2. Live Core scale proofs & refutations (0 axioms, zero propext)
        for stage, left, right, sort, exp_verdict, exp_code in (
            ("compile", 1, 2, "natOrderedScale", "PROVED", 0),
            ("compile", 2, 1, "natOrderedScale", "REFUTED", 3),
            ("compile", 2, 3, "natEqScale", "REFUTED", 3),
            ("refute", 0, 1, "natEqScale", "REFUTED", 3),
        ):
            with self.subTest(stage=stage, left=left, right=right, sort=sort):
                b = parse_prc_bundle({
                    "stage": stage,
                    "declarations": [{
                        "kind": "sys", "id": "S", "carrier": {"kind": "Nat"}, "scale_sort": sort,
                        "ops": [{"op": "<=", "left": left, "right": right, "scale_sort": sort}],
                    }],
                    "query": {"kind": "scale_check", "system_id": "S"},
                })
                res = target_a.compile_target_a(b, verify_lean=True)
                self.assertEqual((res["verdict"], res["exit_code"]), (exp_verdict, exp_code), res)
                self.assertIs(res["lean_verification"]["verified"], True)
                self.assertEqual(res["lean_verification"]["axioms"], [])

        # 3. Live unbound prop_expr & diagonal_unfolds_incomplete (0 axioms)
        for expr, exp_verdict, exp_code in (
            ("P -> P", "PROVED", 0),
            ("前[A] ⊩ A", "PROVED", 0),
            ("(A -> B) -> (B -> C) -> A -> C", "PROVED", 0),
            ("A -> B", "REFUTED", 3),
        ):
            with self.subTest(prop_expr=expr):
                res = target_a.compile_target_a(
                    parse_prc_bundle({"stage": "compile", "query": {"kind": "prop_expr", "prop_expr": expr}}),
                    verify_lean=True,
                )
                self.assertEqual((res["verdict"], res["exit_code"]), (exp_verdict, exp_code), res)
                self.assertEqual(res["lean_verification"]["axioms"], [])

        diag_en = parse_prc_bundle({
            "stage": "compile",
            "declarations": [{"kind": "law", "id": "d", "stratum": "S1/0ax", "premises": [], "conclusion": {"op": "diagonal_unfolds_incomplete"}}],
            "query": {"theorem": "diagonal_unfolds_incomplete", "law_id": "d"},
        })
        diag_res = target_a.compile_target_a(diag_en, verify_lean=True)
        self.assertEqual((diag_res["verdict"], diag_res["exit_code"]), ("PROVED", 0), diag_res)
        self.assertEqual(diag_res["lean_verification"]["axioms"], [])
class TestIteration6TargetAOffline(unittest.TestCase):
    def test_import_tokens_shared_and_rejected_before_toolchain(self):
        from unittest.mock import patch
        from guarded_alignment import lean_witness as w
        for prefix in ("import\t", "public import ", "meta import ", "public meta import "):
            for mod in ("CompilerTarget.EN", "Lean", "Mathlib", "IO", "System", "Std", "all Init"):
                source = prefix + mod + "\ntheorem witness_thm : True := True.intro\n"
                with self.subTest(source=source), patch.object(w, "_toolchain") as toolchain:
                    report = w.verify_lean_witness_source(source)
                    self.assertFalse(report["verified"])
                    self.assertIn("Unauthorized Lean import", report["error"])
                    toolchain.assert_not_called()
                    self.assertIsNotNone(target_a._extract_lean_imports(source, w._ALLOWED_WITNESS_IMPORTS)[1])
        source = "import/- outer /- nested -/ -/\tInit -- import Lean\nmeta import CompilerTarget.Way"
        stripped = target_a._strip_lean_comments(source)
        self.assertEqual(w.extract_lean_imports(stripped, w._ALLOWED_WITNESS_IMPORTS),
                         (["Init", "CompilerTarget.Way"], None))
        self.assertIsNotNone(w.extract_lean_imports("public import", w._ALLOWED_WITNESS_IMPORTS)[1])

    def test_lowercase_aliases_match_target_b(self):
        from guarded_alignment import target_b
        for literal, expected in (("true", True), ("⊤", True), ("false", False), ("⊥", False)):
            for value in (literal, {"op": "atom", "name": literal}):
                with self.subTest(value=value):
                    body = {"op": "atom", "name": "x"}
                    a, atoms = target_a._elaborate_prop_aliases(body, {"x": value}, {})
                    b = target_b._expand_law_aliases(body, [("x", value)], {})
                    self.assertEqual(a, {"op": "bool", "value": expected})
                    self.assertEqual(a, b)
                    self.assertEqual(atoms, [])

    def test_nested_selectors_typed_consistent_and_selected(self):
        decls = [{"kind": "law", "id": "L", "conclusion": {"op": "bool", "value": True}},
                 {"kind": "claim", "id": "C", "conclusion": {"op": "bool", "value": False}},
                 {"kind": "sys", "id": "A"}, {"kind": "sys", "id": "B"},
                 {"kind": "pair", "id": "D", "left_sys": "A", "right_sys": "B"}]
        for container in ("model", "problem"):
            bundle = parse_prc_bundle({"declarations": decls, "query": {container: {"law_id": "L", "sys_id": "A"}}})
            self.assertEqual(target_a._find_target_decl(bundle).id, "L")
            self.assertEqual(target_a._selected_context(bundle, target_a.SysDecl, "system_id").id, "A")
            queries = [{"claim_id": "C", container: {"law_id": "L"}},
                       {"system_id": "A", container: {"system_id": "B"}},
                       {"pair_id": "D", container: {"pair_id": "L"}}]
            for key in ("law_id", "claim_id", "target_claim_id", "pair_id", "system_id", "sys_id"):
                for value in ("", None, 3, "missing"):
                    queries.append({container: {key: value}})
            for query in queries:
                with self.subTest(query=query):
                    result = target_a.compile_target_a(parse_prc_bundle({"declarations": decls, "query": query}), verify_lean=False)
                    self.assertEqual((result["verdict"], result["exit_code"]), ("INVALID_INPUT", 2), result)


class TestIteration7TargetAOffline(unittest.TestCase):
    def test_import_header_lexer(self):
        witness = target_a.lean_witness
        allowed = frozenset({"Init", "Foo.Bar"})
        invalid = (
            ("module import Evil", "Unauthorized Lean import: Evil"),
            ("private import Mathlib", "Unauthorized Lean import: Mathlib"),
            ("import«Mathlib»", "Unauthorized Lean import: «Mathlib»"),
            ("public import«Lean»", "Unauthorized Lean import: «Lean»"),
            ("import«Init»;import«Mathlib»", "Invalid ';'"),
            ("module import all Init", "Unauthorized Lean import: all"),
            ("import «Foo.Bar»", "Unauthorized Lean import"),
            ("/-- docs -/ import Init", "Unauthorized late Lean import"),
            ("def «/-» := 1\nimport Mathlib", "Unauthorized late Lean import"),
            ('def s := r##"abc" ', "Unterminated Lean raw string literal"),
            ("«abc", "Unterminated Lean guillemet identifier"),
            ("/- /- inside -/", "Unterminated Lean block comment"),
            ('"text', "Unterminated Lean string literal"),
        )
        with patch.object(witness, "_toolchain") as toolchain:
            for source, message in invalid:
                with self.subTest(source=source):
                    self.assertIn(message, witness.extract_lean_imports(source, allowed)[1])
                    for verify in (witness.verify_lean_witness_source, target_a.verify_target_a_lean):
                        self.assertFalse(verify(source)["verified"])
            for verify in (target_a.verify_target_a_lean, witness.verify_lean_witness_source):
                for src, kwargs in ((None, {}), ("", {"thm_name": 4}), ("", {"expected_signature": []})):
                    self.assertFalse(verify(src, **kwargs)["verified"])
            toolchain.assert_not_called()
        with self.assertRaisesRegex(TypeError, "Lean source must be a str"):
            witness.strip_lean_comments(None)
        self.assertEqual(witness.extract_lean_imports(1, allowed), ([], "Lean source must be a string"))
        for body in ('def «/-» := "\nimport Mathlib\n"', 'def s := r##"\nimport Mathlib\n"##',
                     "def x' := '\"'", "def x := a.import"):
            source = "module prelude public meta import Foo.«Bar»\nimport«Init»\n" + body
            self.assertEqual(witness.extract_lean_imports(source, allowed), (["Foo.Bar", "Init"], None))
        source = '/-a\n/-b-/c-/\n«/-» "--"'
        stripped = witness.strip_lean_comments(source)
        self.assertEqual(len(stripped), len(source))
        self.assertEqual(stripped.splitlines()[-1], '«/-» "--"')

    def test_matching_requires_authored_goal_and_unshadowed_binders(self):
        raw = {"stage": "compile", "declarations": [
            {"kind": "sys", "id": "A", "scale_sort": "natOrderedScale"},
            {"kind": "pair", "id": "P", "left_sys": "A", "right_sys": "A", "scale_sort": "natOrderedScale",
             "interchange_proof": "hI", "right_cancellative_proof": "hRC"}],
            "query": {"pair_id": "P", "manifest_entry_id": "competing_clocks_iff"}}
        report = target_a.compile_target_a(parse_prc_bundle(raw), verify_lean=False, allow_refutation_fallback=False)
        self.assertIn("conclusion_mismatch", [x["role"] for x in report["missing_premises"]])
        raw = copy.deepcopy(load_golden_bundle("G01.a_orthodox").raw)
        law = next(d for d in raw["declarations"] if d["kind"] == "law")
        law["let_aliases"] = [["hR", "true", []]]
        law["premises"] = [{"op": "atom", "name": "hR"}]
        result = target_a.localize_missing_premises(parse_prc_bundle(raw))
        self.assertIn("premise_mismatch", [x["role"] for x in result["missing_premises"]])
        for key in ("expr", "prop_expr"):
            law = {"kind": "law", "id": "L", "expr": "False"}
            declarations = [law] if key == "expr" else []
            query = {"theorem": "quotient_blindness", **({"prop_expr": "False"} if not declarations else {})}
            report = target_a.compile_target_a(parse_prc_bundle({"declarations": declarations, "query": query}),
                                               verify_lean=False)
            self.assertEqual(report["verdict"], ir.VERDICT_REFUTED, report)
        law["conclusion"] = {"op": "bool", "value": True}
        report = target_a.compile_target_a(parse_prc_bundle({"declarations": [law]}), verify_lean=False)
        self.assertEqual(report["verdict"], ir.COMPILE_ERR_PRECEDENCE)

    def test_scale_operator_and_typed_quantifier_dispatch(self):
        for scale in ("natEqScale", "natOrderedScale"):
            for op, truth in (("<", scale == "natOrderedScale"), ("le", scale == "natOrderedScale"),
                              ("ge", False), ("gt", False), ("==", False)):
                with self.subTest(scale=scale, op=op):
                    raw = {"declarations": [{"kind": "sys", "id": "S", "scale_sort": "natOrderedScale",
                           "ops": [{"op": op, "left": {"op": "num", "value": "0"}, "right": 1, "scale": scale}]}]}
                    result = target_a.compile_target_a(parse_prc_bundle(raw), verify_lean=False)
                    self.assertEqual(result["verdict"], ir.VERDICT_OBLIGATION_EMITTED if truth else ir.VERDICT_REFUTED)
        for typ in ("Real", "ℝ", "Complex", "ℂ"):
            law = {"kind": "law", "id": "L", "conclusion": {"kind": "forall", "var": "x",
                   "var_types": {"x": typ}, "body": False}}
            result = target_a.compile_target_a(parse_prc_bundle({"declarations": [law]}), verify_lean=False)
            self.assertEqual(result["verdict"], ir.VERDICT_UNBOUNDED_DELEGATE)
        for kind in ("atom", "ident"):
            law = {"kind": "law", "id": "L", "conclusion": {"op": "and", "args": [True, {"kind": kind, "name": "⊥"}]}}
            self.assertEqual(target_a.compile_target_a(parse_prc_bundle({"declarations": [law]}),
                                                       verify_lean=False)["verdict"], ir.VERDICT_REFUTED)

    def test_reading_lock_static_errors_precede_dispatch(self):
        read = {"kind": "reading", "id": "R", "src_span": "s", "delta_premise": ["d"]}
        for decls, verdict in (([], ir.TAMPER_MISSING_DELTA), ([read, {"kind": "claim", "id": "C1", "imports": ["R"]},
                                {"kind": "claim", "id": "C2"}], ir.COMPILE_ERR_READ_IMPORT)):
            result = target_a.compile_target_a(parse_prc_bundle({"stage": "reading_lock", "declarations": decls}),
                                               verify_lean=False)
            self.assertEqual((result["verdict"], result["exit_code"]), (verdict, 4))
