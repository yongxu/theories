"""Target A Compiler tests: 3-library routing, telescope localization, Firewall 2, and Lean verification."""

from __future__ import annotations

import ast
import re
import unittest
from pathlib import Path
from unittest.mock import patch

from guarded_alignment import prc_ir as ir
from guarded_alignment import target_a
from guarded_alignment.prc_cases import load_golden_bundle
from guarded_alignment.prc_ir import parse_prc_bundle


PACKAGE_DIR = Path(__file__).resolve().parents[1] / "guarded_alignment"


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
        self.assertEqual(dv_res["resolved_theorem"], "OperationalSpace.DonskerVaradhan.dv_gap_eq_kl")
        self.assertEqual(dv_res["allowed_axioms"], target_a.STANDARD_AXIOMS)

        umegaki = parse_prc_bundle({
            "stage": "compile",
            "declarations": [
                {"kind": "sys", "id": "S", "carrier": {"kind": "Real"}, "scale_sort": "realPeriphery", "is_continuous_periphery": True},
                {"kind": "law", "id": "dpi", "stratum": "S1/Std3", "premises": [{"op": "SupportLe"}], "conclusion": {"op": "umegakiRelEnt_dpi_kraus"}},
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
        # G15.c drops hSub while keeping hNoSelfOther
        g15c = load_golden_bundle("G15.c_drop_hsub")
        loc_15c = target_a.localize_missing_premises(g15c, g15c.by_id["concern"])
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
        bundle = load_golden_bundle("G14.a_valid_s2v")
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
                self.assertEqual((res["verdict"], res["exit_code"]), ("COMPILE_ERROR:独不推义", 4))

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
        src = (PACKAGE_DIR / "target_a.py").read_text(encoding="utf-8")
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


class TestTargetALiveLean(unittest.TestCase):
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
                        {"op": "coverage"}, {"op": "SubTrue"}, {"op": "StandpointInvariant"},
                        {"op": "hPStep"}, {"op": "hProjInit"}, {"op": "hQStep"},
                        {"op": "OpenFuture"}, {"op": "可撤"},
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
                {"kind": "law", "id": "dpi", "stratum": "S1/Std3", "premises": [{"op": "SupportLe"}], "conclusion": {"op": "umegakiRelEnt_dpi_kraus"}},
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
        res_s2v = target_a.compile_target_a(load_golden_bundle("G14.a_valid_s2v"), verify_lean=True)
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
