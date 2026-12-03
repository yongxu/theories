#!/usr/bin/env python3
"""Negative tamper tests for `check_interconnected_becoming.py` (`-O`-safe, zero bare `assert`).

Every negative test asserts the SPECIFIC expected rejection reason via `assertRaisesRegex` so an
unrelated compile or audit error can never falsely pass a tamper check. Covers Core (L1) and
PhaseTransitions (L2) policies, escape tokens, live Lean 4.30 programmatic declaration injection,
both `Lean/Meta/Eqns.lean` existing-name lookup paths, and a self-proving live Lean 4.30
implicit-typeclass instance swap whose default AND notation-free pretty-prints agree identically.
"""
from __future__ import annotations

from pathlib import Path
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import check_interconnected_becoming as checker  # noqa: E402


class TestInterconnectedBecomingTampers(unittest.TestCase):
    def test_1_rejects_sorry_token(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_ea3_tamper_") as td:
            p = Path(td) / "BadSorry.lean"
            for token in ("sorry", "admit"):
                p.write_text(f"theorem t : True := by {token}\n", encoding="utf-8")
                with self.subTest(token=token):
                    with self.assertRaisesRegex(RuntimeError, rf"Forbidden token.*{token}"):
                        checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_2_rejects_private_axiom_and_native_decide(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_ea3_tamper_") as td:
            p1 = Path(td) / "BadAxiom.lean"
            p1.write_text("private axiom cheat : False\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*axiom"):
                checker.scan_source(p1, checker.CORE_FORBIDDEN_IMPORTS)

            p2 = Path(td) / "BadNative.lean"
            p2.write_text("theorem t : 1 + 1 = 2 := by native_decide\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*native_decide"):
                checker.scan_source(p2, checker.CORE_FORBIDDEN_IMPORTS)

    def test_3_rejects_escape_tokens_unsafe_extern_impl_opaque_partial(self) -> None:
        cases = [
            ("unsafe def f : Nat := 0\n", r"unsafe"),
            ("@[extern \"c_fn\"] def f : Nat := 0\n", r"extern"),
            ("@[implemented_by f] def g : Nat := 0\n", r"implemented_by"),
            ("opaque x : Nat := 0\n", r"opaque"),
            ("partial def loop (n : Nat) : Nat := loop n\n", r"partial"),
            ("def bad := skipKernelTC\n", r"skipKernelTC"),
            ("notation \"foo\" => 0\n", r"notation"),
            ("@[app_unexpander foo] def u := 0\n", r"app_unexpander"),
            ("@[app_delab foo] def d := 0\n", r"app_delab"),
        ]
        with tempfile.TemporaryDirectory(prefix="_ea3_tamper_") as td:
            for idx, (src, pat) in enumerate(cases):
                p = Path(td) / f"Escape{idx}.lean"
                p.write_text(src, encoding="utf-8")
                for policy in (checker.CORE_FORBIDDEN_IMPORTS, checker.PHASE_FORBIDDEN_IMPORTS):
                    with self.subTest(token=pat, policy=policy):
                        with self.assertRaisesRegex(RuntimeError, rf"Forbidden token.*{pat}"):
                            checker.scan_source(p, policy)

    def test_4_rejects_line_comment_masking_block_comment(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_ea3_tamper_") as td:
            p = Path(td) / "BadCommentMask.lean"
            p.write_text("-- /-\ntheorem sneaky : False := sorry\n-- -/\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*sorry"):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)
            harmless = '/- outer\n/- sorry axiom -/\n-/\n-- admit\ndef text := "escaped \\" sorry\n/- unsafe -/"\n'
            stripped = checker.strip_comments_lexical(harmless)
            self.assertEqual(stripped.count("\n"), harmless.count("\n"))
            self.assertEqual(len(stripped), len(harmless))
            p.write_text(harmless, encoding="utf-8")
            checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_5_rejects_forbidden_core_mathlib_and_phase_quantum_imports(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_ea3_tamper_") as td:
            p1 = Path(td) / "BadCoreImport.lean"
            p1.write_text("import\n  Mathlib.Data.Real.Basic\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'Mathlib\.Data\.Real\.Basic'"):
                checker.scan_source(p1, checker.CORE_FORBIDDEN_IMPORTS)

            p2 = Path(td) / "BadPhaseImport.lean"
            p2.write_text("import QuantumOperatorLayer\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'QuantumOperatorLayer'"):
                checker.scan_source(p2, checker.PHASE_FORBIDDEN_IMPORTS)

    def test_6_rejects_propext_in_zero_axiom_core(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_ea3_tamper_") as td:
            p = Path(td) / "PropextLeak.lean"
            p.write_text(
                "theorem leak : (True ∧ True) = True := propext ⟨fun h => h.1, fun h => ⟨h, h⟩⟩\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, r"Disallowed axioms \['propext'\] on authored theorem leak"):
                checker.compile_and_audit_module(
                    p,
                    "PropextLeak",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset({"propext"}),
                    forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"leak"}),
                )

    def test_7_rejects_custom_axiom_in_phase_transitions(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_ea3_tamper_") as td:
            p = Path(td) / "CustomAxPhase.lean"
            p.write_text(
                "axiom myBogusAx : False\ntheorem bogus : False := myBogusAx\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, r"Forbidden axiom declaration myBogusAx"):
                checker.compile_and_audit_module(
                    p,
                    "CustomAxPhase",
                    allowed_authored=checker.STANDARD_AXIOMS,
                    allowed_compiler=checker.STANDARD_AXIOMS,
                    forbidden_imports=checker.PHASE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"bogus"}),
                )

    def test_8_rejects_missing_expected_theorem_in_core_and_phase(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_ea3_tamper_") as td:
            p = Path(td) / "MissingThm.lean"
            p.write_text("theorem onlyOne : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Expected theorems missing.*missingTheorem"):
                checker.compile_and_audit_module(
                    p,
                    "MissingThm",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset({"propext"}),
                    forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"onlyOne", "missingTheorem"}),
                )
            with self.assertRaisesRegex(RuntimeError, r"Expected theorems missing.*missingPhaseThm"):
                checker.compile_and_audit_module(
                    p,
                    "MissingThm",
                    allowed_authored=checker.STANDARD_AXIOMS,
                    allowed_compiler=checker.STANDARD_AXIOMS,
                    forbidden_imports=checker.PHASE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"onlyOne", "missingPhaseThm"}),
                )

    def test_9_rejects_unclosed_block_comment(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_ea3_tamper_") as td:
            p = Path(td) / "Unclosed.lean"
            p.write_text("/- unclosed comment\ntheorem ok : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Unclosed block comment"):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_10_compiler_helper_requires_both_no_decl_range_and_pinned_inventory(self) -> None:
        helper = checker.is_compiler_helper
        for kind in ("ctor", "recursor"):
            self.assertTrue(helper("T.mk", kind, False, True, False))
            self.assertFalse(helper("T.mk", kind, True, True, False))
        self.assertTrue(helper("T.mk.injEq", "theorem", False, True, False))
        self.assertFalse(helper("T.mk.injEq", "theorem", True, True, False))
        self.assertFalse(helper("T.mk.injEq", "theorem", False, False, True))

        # Core allows ZERO equation helpers.
        self.assertEqual(checker.PINNED_EQ_HELPER_INVENTORY["InterconnectedBecomingCore"], {})
        for suffix in checker.DEF_EQ_SUFFIXES:
            self.assertFalse(
                helper(
                    "InterconnectedBecoming.f" + suffix,
                    "theorem", False, False, True,
                    mod_name="InterconnectedBecomingCore",
                    parent_user="InterconnectedBecoming.f",
                    level_params="",
                    pretty_type="Eq.{1} True True",
                    kernel_expr='A(A(A(C("Eq",[S(Z)]),Sort(Z)),C("True",[])),C("True",[]))',
                )
            )

        pinned_mod = "InterconnectedBecomingPhaseTransitions"
        pinned_name = "InterconnectedBecomingDynamics.diverseDanceStep.eq_1"
        pinned_parent, pinned_lps, pinned_ty, pinned_kexpr = checker.PINNED_EQ_HELPER_INVENTORY[pinned_mod][pinned_name]
        self.assertIn('C("Real.instAdd",[])', pinned_kexpr)
        self.assertIn('C("Real.instSub",[])', pinned_kexpr)
        self.assertTrue(
            helper(
                pinned_name, "theorem", False, False, True,
                mod_name=pinned_mod, parent_user=pinned_parent,
                level_params=pinned_lps, pretty_type=pinned_ty, kernel_expr=pinned_kexpr,
            )
        )
        alt_kexpr = pinned_kexpr.replace('C("Real.instAdd",[])', 'C("InterconnectedBecomingDynamics.badRealAdd",[])', 1)
        self.assertNotEqual(alt_kexpr, pinned_kexpr)
        self.assertFalse(
            helper(
                pinned_name, "theorem", False, False, True,
                mod_name=pinned_mod, parent_user=pinned_parent,
                level_params=pinned_lps, pretty_type=pinned_ty, kernel_expr=alt_kexpr,
            )
        )
        self.assertFalse(
            helper(
                pinned_name, "theorem", False, False, True,
                mod_name="InterconnectedBecomingCore", parent_user=pinned_parent,
                level_params=pinned_lps, pretty_type=pinned_ty, kernel_expr=pinned_kexpr,
            )
        )
        self.assertFalse(
            helper(
                pinned_name, "theorem", True, False, True,
                mod_name=pinned_mod, parent_user=pinned_parent,
                level_params=pinned_lps, pretty_type=pinned_ty, kernel_expr=pinned_kexpr,
            )
        )

    def test_11_rejects_programmatic_run_elab_proof_injection(self) -> None:
        name = "InterconnectedBecoming.fake._proof_1"
        self.assertFalse(checker.is_compiler_helper(name, "theorem", False, False, False))
        with tempfile.TemporaryDirectory(prefix="_ea3_tamper_") as td:
            path = Path(td) / "AuditFixture.lean"
            for token in ("run_elab", "addDecl", "run_cmd", "addAndCompile", "macro_rules",
                          "macro", "elab_rules", "elab", "syntax"):
                with self.subTest(token=token):
                    path.write_text(token + "\n", encoding="utf-8")
                    with self.assertRaisesRegex(RuntimeError, "Forbidden token.*" + token):
                        checker.scan_source(path, checker.CORE_FORBIDDEN_IMPORTS)

            live_attack = Path(td) / "LiveProgAttack.lean"
            live_attack.write_text(
                "import Lean.Elab.Command\n"
                "open Lean in\n"
                "run_elab do\n"
                "  let t := mkConst ``True\n"
                "  let ty := mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkSort Level.zero) t t\n"
                "  let pf := mkApp3 (mkConst ``propext) t t (mkApp (mkConst ``Iff.rfl) t)\n"
                "  addDecl (.thmDecl { name := `InterconnectedBecoming.fake._proof_1, "
                "levelParams := [], type := ty, value := pf })\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, r"Disallowed axioms.*propext.*fake\._proof_1"):
                checker.compile_and_audit_module(
                    live_attack,
                    "LiveProgAttack",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset({"propext"}),
                    forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset(),
                )

    def test_12_rejects_unpinned_and_mismatched_eq_helpers_live(self) -> None:
        """Live Lean 4.30 regressions covering both `Lean/Meta/Eqns.lean` existing-name paths
        (`.eq_1` numbered `alreadyGenerated?` and `.eq_def` `getUnfoldEqnFor?`), Core's `[propext]`
        restriction on `.eq_*`, Core's empty equation inventory, pinned-name type mismatch, and a
        self-proving identical-render implicit `Add ℝ` instance swap on `diverseDanceStep.eq_1`."""
        with tempfile.TemporaryDirectory(prefix="_ea3_tamper_") as td:
            td_path = Path(td)

            with self.subTest(case="numbered_eq_1_zero_axiom"):
                p = td_path / "LiveEq1Zero.lean"
                p.write_text(
                    "import Lean.Elab.Command\n"
                    "def realParent (n : Nat) : Nat := n\n"
                    "open Lean in\n"
                    "run_elab do\n"
                    "  let t := mkConst ``True\n"
                    "  let ty := mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkSort Level.zero) t t\n"
                    "  let pf := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkSort Level.zero) t\n"
                    "  addDecl (.thmDecl { name := `realParent.eq_1, "
                    "levelParams := [], type := ty, value := pf })\n",
                    encoding="utf-8",
                )
                with self.assertRaisesRegex(RuntimeError, r"Unexpected authored theorems.*realParent\.eq_1"):
                    checker.compile_and_audit_module(
                        p, "LiveEq1Zero",
                        allowed_authored=frozenset(), allowed_compiler=frozenset({"propext"}),
                        forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS, expected_theorems=frozenset(),
                    )

            with self.subTest(case="unfold_eq_def_zero_axiom"):
                p = td_path / "LiveEqDefZero.lean"
                p.write_text(
                    "import Lean.Elab.Command\n"
                    "def realParent (n : Nat) : Nat := n\n"
                    "open Lean in\n"
                    "run_elab do\n"
                    "  let t := mkConst ``True\n"
                    "  let ty := mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkSort Level.zero) t t\n"
                    "  let pf := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkSort Level.zero) t\n"
                    "  addDecl (.thmDecl { name := `realParent.eq_def, "
                    "levelParams := [], type := ty, value := pf })\n",
                    encoding="utf-8",
                )
                with self.assertRaisesRegex(RuntimeError, r"Unexpected authored theorems.*realParent\.eq_def"):
                    checker.compile_and_audit_module(
                        p, "LiveEqDefZero",
                        allowed_authored=frozenset(), allowed_compiler=frozenset({"propext"}),
                        forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS, expected_theorems=frozenset(),
                    )

            with self.subTest(case="eq_2_propext_spoof"):
                p = td_path / "LiveEqSpoof.lean"
                p.write_text(
                    "import Lean.Elab.Command\n"
                    "def realParent (n : Nat) : Nat := n\n"
                    "open Lean in\n"
                    "run_elab do\n"
                    "  let t := mkConst ``True\n"
                    "  let ty := mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkSort Level.zero) t t\n"
                    "  let pf := mkApp3 (mkConst ``propext) t t (mkApp (mkConst ``Iff.rfl) t)\n"
                    "  addDecl (.thmDecl { name := `realParent.eq_2, "
                    "levelParams := [], type := ty, value := pf })\n",
                    encoding="utf-8",
                )
                with self.assertRaisesRegex(RuntimeError, r"Disallowed axioms.*propext.*realParent\.eq_2"):
                    checker.compile_and_audit_module(
                        p, "LiveEqSpoof",
                        allowed_authored=frozenset(), allowed_compiler=frozenset({"propext"}),
                        forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS, expected_theorems=frozenset(),
                    )

            with self.subTest(case="core_empty_eq_inventory_zero_axiom"):
                sub = td_path / "core_spoof"
                sub.mkdir()
                p = sub / "InterconnectedBecomingCore.lean"
                p.write_text(
                    "import Lean.Elab.Command\n"
                    "namespace InterconnectedBecoming\n"
                    "def realParent (n : Nat) : Nat := n\n"
                    "end InterconnectedBecoming\n"
                    "open Lean in\n"
                    "run_elab do\n"
                    "  let t := mkConst ``True\n"
                    "  let ty := mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkSort Level.zero) t t\n"
                    "  let pf := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkSort Level.zero) t\n"
                    "  addDecl (.thmDecl { name := `InterconnectedBecoming.realParent.eq_1, "
                    "levelParams := [], type := ty, value := pf })\n",
                    encoding="utf-8",
                )
                with self.assertRaisesRegex(
                    RuntimeError, r"Unexpected authored theorems.*InterconnectedBecoming\.realParent\.eq_1"
                ):
                    checker.compile_and_audit_module(
                        p, "InterconnectedBecomingCore",
                        allowed_authored=frozenset(), allowed_compiler=frozenset({"propext"}),
                        forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS, expected_theorems=frozenset(),
                    )

            with self.subTest(case="pinned_name_type_mismatch_zero_axiom"):
                sub = td_path / "phase_spoof"
                sub.mkdir()
                p = sub / "InterconnectedBecomingPhaseTransitions.lean"
                p.write_text(
                    "import Lean.Elab.Command\n"
                    "namespace InterconnectedBecomingDynamics\n"
                    "def monocultureCycleStep (n : Nat) : Nat := n\n"
                    "end InterconnectedBecomingDynamics\n"
                    "open Lean in\n"
                    "run_elab do\n"
                    "  let t := mkConst ``True\n"
                    "  let ty := mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkSort Level.zero) t t\n"
                    "  let pf := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkSort Level.zero) t\n"
                    "  addDecl (.thmDecl { name := `InterconnectedBecomingDynamics.monocultureCycleStep.eq_1, "
                    "levelParams := [], type := ty, value := pf })\n",
                    encoding="utf-8",
                )
                with self.assertRaisesRegex(
                    RuntimeError, r"Unexpected authored theorems.*InterconnectedBecomingDynamics\.monocultureCycleStep\.eq_1"
                ):
                    checker.compile_and_audit_module(
                        p, "InterconnectedBecomingPhaseTransitions",
                        allowed_authored=checker.STANDARD_AXIOMS, allowed_compiler=checker.STANDARD_AXIOMS,
                        forbidden_imports=checker.PHASE_FORBIDDEN_IMPORTS, expected_theorems=frozenset(),
                    )

            with self.subTest(case="implicit_instance_mismatch_same_pretty_render"):
                sub = td_path / "inst_spoof"
                sub.mkdir()
                p = sub / "InterconnectedBecomingPhaseTransitions.lean"
                p.write_text(
                    "import Lean.Elab.Command\n"
                    "import Mathlib.Data.Real.Basic\n"
                    "namespace InterconnectedBecomingDynamics\n"
                    "@[implicit_reducible] def badRealAdd : Add ℝ := ⟨fun a _ => a⟩\n"
                    "def diverseDanceStep (g_hi u_div : ℝ) (s : ℝ × Bool) : ℝ × Bool :=\n"
                    "  (@HAdd.hAdd ℝ ℝ ℝ (@instHAdd ℝ badRealAdd) s.1 (g_hi - u_div), !s.2)\n"
                    "end InterconnectedBecomingDynamics\n"
                    "open Lean Elab Command Meta in\n"
                    "run_elab do\n"
                    "  let rTy := mkConst ``Real\n"
                    "  let bTy := mkConst ``Bool\n"
                    "  let pTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) rTy bTy\n"
                    "  let hSub := mkApp4 (mkConst ``HSub.hSub [Level.zero, Level.zero, Level.zero]) rTy rTy rTy\n"
                    "    (mkApp2 (mkConst ``instHSub [Level.zero]) rTy (mkConst ``Real.instSub))\n"
                    "  let hAddGood := mkApp4 (mkConst ``HAdd.hAdd [Level.zero, Level.zero, Level.zero]) rTy rTy rTy\n"
                    "    (mkApp2 (mkConst ``instHAdd [Level.zero]) rTy (mkConst ``Real.instAdd))\n"
                    "  let hAddBad := mkApp4 (mkConst ``HAdd.hAdd [Level.zero, Level.zero, Level.zero]) rTy rTy rTy\n"
                    "    (mkApp2 (mkConst ``instHAdd [Level.zero]) rTy (mkConst ``InterconnectedBecomingDynamics.badRealAdd))\n"
                    "  let fstS := mkApp3 (mkConst ``Prod.fst [Level.zero, Level.zero]) rTy bTy (.bvar 0)\n"
                    "  let sndS := mkApp3 (mkConst ``Prod.snd [Level.zero, Level.zero]) rTy bTy (.bvar 0)\n"
                    "  let lhs := mkApp3 (mkConst ``InterconnectedBecomingDynamics.diverseDanceStep) (.bvar 2) (.bvar 1) (.bvar 0)\n"
                    "  let mkEqTy (hAdd : Expr) : Expr :=\n"
                    "    let rhs := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) rTy bTy\n"
                    "      (mkApp2 hAdd fstS (mkApp2 hSub (.bvar 2) (.bvar 1)))\n"
                    "      (mkApp (mkConst ``Bool.not) sndS)\n"
                    "    let eq := mkApp3 (mkConst ``Eq [Level.succ Level.zero]) pTy lhs rhs\n"
                    "    Expr.forallE `g_hi rTy (Expr.forallE `u_div rTy (Expr.forallE `s pTy eq .default) .default) .default\n"
                    "  let goodTy := mkEqTy hAddGood\n"
                    "  let badTy := mkEqTy hAddBad\n"
                    "  let pDefGood := (← Meta.ppExpr goodTy).pretty 100000\n"
                    "  let pDefBad := (← Meta.ppExpr badTy).pretty 100000\n"
                    "  if pDefGood != pDefBad then throwError (s!\"expected identical default render: {pDefGood} vs {pDefBad}\")\n"
                    "  let pNoNotGood := (← withOptions (fun o => (o.setBool `pp.notation false).setBool `pp.universes true) <| Meta.ppExpr goodTy).pretty 100000\n"
                    "  let pNoNotBad := (← withOptions (fun o => (o.setBool `pp.notation false).setBool `pp.universes true) <| Meta.ppExpr badTy).pretty 100000\n"
                    "  if pNoNotGood != pNoNotBad then throwError (s!\"expected identical notation-free render: {pNoNotGood} vs {pNoNotBad}\")\n"
                    "  let pf := Expr.lam `g_hi rTy (Expr.lam `u_div rTy (Expr.lam `s pTy\n"
                    "    (mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) pTy lhs) .default) .default) .default\n"
                    "  addDecl (.thmDecl { name := `InterconnectedBecomingDynamics.diverseDanceStep.eq_1, "
                    "levelParams := [], type := badTy, value := pf })\n",
                    encoding="utf-8",
                )
                with self.assertRaisesRegex(
                    RuntimeError,
                    r"Unexpected authored theorems.*InterconnectedBecomingDynamics\.diverseDanceStep\.eq_1",
                ):
                    checker.compile_and_audit_module(
                        p, "InterconnectedBecomingPhaseTransitions",
                        allowed_authored=checker.STANDARD_AXIOMS, allowed_compiler=checker.STANDARD_AXIOMS,
                        forbidden_imports=checker.PHASE_FORBIDDEN_IMPORTS, expected_theorems=frozenset(),
                    )

    def test_13_rejects_missing_pinned_eq_helper(self) -> None:
        """Bidirectional pinned-helper completeness check rejects a module missing pinned equation helpers."""
        with tempfile.TemporaryDirectory(prefix="_ea3_tamper_") as td:
            p = Path(td) / "InterconnectedBecomingPhaseTransitions.lean"
            p.write_text("theorem t : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(
                RuntimeError,
                r"Missing pinned equation helpers.*InterconnectedBecomingDynamics\.coupledRealStep\.eq_1",
            ):
                checker.compile_and_audit_module(
                    p,
                    "InterconnectedBecomingPhaseTransitions",
                    allowed_authored=checker.STANDARD_AXIOMS,
                    allowed_compiler=checker.STANDARD_AXIOMS,
                    forbidden_imports=checker.PHASE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"t"}),
                )
            audit = checker.compile_and_audit_module(
                p,
                "InterconnectedBecomingPhaseTransitions",
                allowed_authored=checker.STANDARD_AXIOMS,
                allowed_compiler=checker.STANDARD_AXIOMS,
                forbidden_imports=checker.PHASE_FORBIDDEN_IMPORTS,
                expected_theorems=frozenset({"t"}),
                require_all_pinned_eq_helpers=False,
            )
            self.assertEqual(audit["pinned_eq_helper_count"], 0)


if __name__ == "__main__":
    unittest.main()
