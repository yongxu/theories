#!/usr/bin/env python3
"""Negative tamper tests for `check_societal_allostasis.py` (`-O`-safe, zero bare `assert`).

Every negative test asserts the SPECIFIC expected rejection reason via `assertRaisesRegex` so an
unrelated compile or audit error can never falsely pass a tamper check. Covers both Core (L1) and
Dynamics (L2) policies, escape tokens, strict zero-axiom Core enforcement (zero propext even on
compiler helpers), 100% pinned non-ranged generated theorems, and a self-proving live Lean 4.30
implicit-instance swap (`badRealAdd` vs `Real.instAdd` on `movingTarget.eq_1`) whose default and
notation-free pretty-prints are byte-for-byte identical.
"""
from __future__ import annotations

import ast
from pathlib import Path
import re
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import check_societal_allostasis as checker  # noqa: E402


class TestSocietalAllostasisTampers(unittest.TestCase):
    def test_1_rejects_sorry_and_admit_tokens_and_zero_bare_asserts(self) -> None:
        for py in (HERE / "check_societal_allostasis.py", HERE / "test_societal_allostasis_tampers.py"):
            tree = ast.parse(py.read_text(encoding="utf-8"))
            asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(asserts, [], f"Bare assert found in {py.name}: {asserts}")
        with tempfile.TemporaryDirectory(prefix="_sa1_tamper_") as td:
            p = Path(td) / "BadSorry.lean"
            for token in ("sorry", "admit"):
                p.write_text(f"theorem t : True := by {token}\n", encoding="utf-8")
                with self.subTest(token=token):
                    with self.assertRaisesRegex(RuntimeError, rf"Forbidden token.*{token}"):
                        checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_2_rejects_private_axiom_and_native_decide(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_sa1_tamper_") as td:
            p1 = Path(td) / "BadAxiom.lean"
            p1.write_text("private axiom cheat : False\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*axiom"):
                checker.scan_source(p1, checker.CORE_FORBIDDEN_IMPORTS)

            p2 = Path(td) / "BadNative.lean"
            p2.write_text("theorem t : 1 + 1 = 2 := by native_decide\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*native_decide"):
                checker.scan_source(p2, checker.CORE_FORBIDDEN_IMPORTS)

    def test_3_rejects_escape_and_delab_tokens(self) -> None:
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
        with tempfile.TemporaryDirectory(prefix="_sa1_tamper_") as td:
            for idx, (src, pat) in enumerate(cases):
                p = Path(td) / f"Escape{idx}.lean"
                p.write_text(src, encoding="utf-8")
                for policy in (checker.CORE_FORBIDDEN_IMPORTS, checker.DYNAMICS_FORBIDDEN_IMPORTS):
                    with self.subTest(token=pat, policy=policy):
                        with self.assertRaisesRegex(RuntimeError, rf"Forbidden token.*{pat}"):
                            checker.scan_source(p, policy)

    def test_4_rejects_line_comment_masking_block_comment(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_sa1_tamper_") as td:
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

    def test_5_rejects_forbidden_core_and_dynamics_imports(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_sa1_tamper_") as td:
            for bad in ("Mathlib.Data.Real.Basic", "OperationalSpace.Base", "UniversalKernel", "QuantumOperatorLayer"):
                p = Path(td) / "BadCoreImport.lean"
                p.write_text(f"import\n  {bad}\n", encoding="utf-8")
                with self.subTest(bad=bad):
                    pat = rf"Forbidden import '{re.escape(bad)}'"
                    with self.assertRaisesRegex(RuntimeError, pat):
                        checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

            p2 = Path(td) / "BadDynImport.lean"
            p2.write_text("import QuantumOperatorLayer\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'QuantumOperatorLayer'"):
                checker.scan_source(p2, checker.DYNAMICS_FORBIDDEN_IMPORTS)

    def test_6_rejects_propext_in_strict_zero_axiom_core(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_sa1_tamper_") as td:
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
                    allowed_compiler=frozenset(),
                    forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"leak"}),
                )

    def test_7_rejects_custom_axiom_in_dynamics(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_sa1_tamper_") as td:
            p = Path(td) / "CustomAxDyn.lean"
            p.write_text(
                "axiom myBogusAx : False\ntheorem bogus : False := myBogusAx\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, r"Forbidden axiom declaration myBogusAx"):
                checker.compile_and_audit_module(
                    p,
                    "CustomAxDyn",
                    allowed_authored=checker.STANDARD_AXIOMS,
                    allowed_compiler=checker.STANDARD_AXIOMS,
                    forbidden_imports=checker.DYNAMICS_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"bogus"}),
                )

    def test_8_rejects_missing_expected_theorem_in_core_and_dynamics(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_sa1_tamper_") as td:
            p = Path(td) / "MissingThm.lean"
            p.write_text("theorem onlyOne : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Expected theorems missing.*missingCoreThm"):
                checker.compile_and_audit_module(
                    p,
                    "MissingThm",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset(),
                    forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"onlyOne", "missingCoreThm"}),
                )
            with self.assertRaisesRegex(RuntimeError, r"Expected theorems missing.*missingDynThm"):
                checker.compile_and_audit_module(
                    p,
                    "MissingThm",
                    allowed_authored=checker.STANDARD_AXIOMS,
                    allowed_compiler=checker.STANDARD_AXIOMS,
                    forbidden_imports=checker.DYNAMICS_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"onlyOne", "missingDynThm"}),
                )

    def test_9_rejects_unclosed_block_comment(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_sa1_tamper_") as td:
            p = Path(td) / "Unclosed.lean"
            p.write_text("/- unclosed comment\ntheorem ok : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Unclosed block comment"):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_10_pinned_generated_theorem_inventory_strictness(self) -> None:
        helper = checker.is_compiler_helper
        for kind in ("ctor", "recursor"):
            self.assertTrue(helper("T.mk", kind, False, True, False))
            self.assertFalse(helper("T.mk", kind, True, True, False))

        # Every range-free theorem MUST match PINNED_GENERATED_THEOREM_INVENTORY on all 4 fields:
        pinned_mod = "SocietalAllostasisDynamics"
        pinned_name = "SocietalAllostasisDynamics.movingTarget.eq_1"
        pinned_parent, pinned_lps, pinned_ty, pinned_kexpr = checker.PINNED_GENERATED_THEOREM_INVENTORY[pinned_mod][pinned_name]
        self.assertIn('C("Real.instAdd",[])', pinned_kexpr)
        self.assertIn('C("Real.instMul",[])', pinned_kexpr)
        self.assertIn('C("Real.instNatCast",[])', pinned_kexpr)
        self.assertTrue(
            helper(
                pinned_name, "theorem", False, False, True,
                mod_name=pinned_mod, parent_user=pinned_parent,
                level_params=pinned_lps, pretty_type=pinned_ty, kernel_expr=pinned_kexpr,
            )
        )
        # Same pretty_type, different implicit Add instance -> REJECTED!
        alt_kexpr = pinned_kexpr.replace('C("Real.instAdd",[])', 'C("SocietalAllostasisDynamics.badRealAdd",[])', 1)
        self.assertNotEqual(alt_kexpr, pinned_kexpr)
        self.assertFalse(
            helper(
                pinned_name, "theorem", False, False, True,
                mod_name=pinned_mod, parent_user=pinned_parent,
                level_params=pinned_lps, pretty_type=pinned_ty, kernel_expr=alt_kexpr,
            )
        )
        # Wrong module, wrong parent, wrong level_params, wrong pretty_type, or source-ranged -> REJECTED!
        self.assertFalse(
            helper(
                pinned_name, "theorem", False, False, True,
                mod_name="SocietalAllostasisCore", parent_user=pinned_parent,
                level_params=pinned_lps, pretty_type=pinned_ty, kernel_expr=pinned_kexpr,
            )
        )
        self.assertFalse(
            helper(
                pinned_name, "theorem", False, False, True,
                mod_name=pinned_mod, parent_user="SocietalAllostasisDynamics.other",
                level_params=pinned_lps, pretty_type=pinned_ty, kernel_expr=pinned_kexpr,
            )
        )
        self.assertFalse(
            helper(
                pinned_name, "theorem", False, False, True,
                mod_name=pinned_mod, parent_user=pinned_parent,
                level_params="u_1", pretty_type=pinned_ty, kernel_expr=pinned_kexpr,
            )
        )
        self.assertFalse(
            helper(
                pinned_name, "theorem", False, False, True,
                mod_name=pinned_mod, parent_user=pinned_parent,
                level_params=pinned_lps, pretty_type="Eq.{1} True True", kernel_expr=pinned_kexpr,
            )
        )
        self.assertFalse(
            helper(
                pinned_name, "theorem", True, False, True,
                mod_name=pinned_mod, parent_user=pinned_parent,
                level_params=pinned_lps, pretty_type=pinned_ty, kernel_expr=pinned_kexpr,
            )
        )
        # Unpinned ._proof_1 / .mk.injEq / .eq_1 are ALWAYS rejected as compiler helpers:
        for fake in ("T.mk.injEq", "SocietalAllostasis.fake._proof_1", "SocietalAllostasis.f.eq_1"):
            self.assertFalse(
                helper(
                    fake, "theorem", False, True, True,
                    mod_name="SocietalAllostasisCore", parent_user="T",
                    level_params="", pretty_type=pinned_ty, kernel_expr=pinned_kexpr,
                )
            )

    def test_11_rejects_programmatic_run_elab_proof_injection(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_sa1_tamper_") as td:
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
                "  addDecl (.thmDecl { name := `SocietalAllostasis.fake._proof_1, "
                "levelParams := [], type := ty, value := pf })\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, r"Disallowed axioms.*propext.*fake\._proof_1"):
                checker.compile_and_audit_module(
                    live_attack,
                    "LiveProgAttack",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset(),
                    forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset(),
                )

    def test_12_rejects_unpinned_partial_missing_pin_and_same_render_swap_live(self) -> None:
        """Live Lean 4.30 regressions covering `.eq_1` (`alreadyGenerated?`), `.eq_def`
        (`getUnfoldEqnFor?`), missing pinned generated theorem (bidirectional check),
        `unsafe def` AND unexpected `partial def` (full `DefinitionVal.safety`), pinned-name
        wrong type, AND a self-proving identical-render implicit-instance swap (`badRealAdd`
        vs `Real.instAdd` on `movingTarget.eq_1`)."""
        with tempfile.TemporaryDirectory(prefix="_sa1_tamper_") as td:
            td_path = Path(td)

            # 1. Zero-axiom `.eq_1` spoof:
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
                    "  addDecl (.thmDecl { name := `realParent.eq_1, levelParams := [], type := ty, value := pf })\n",
                    encoding="utf-8",
                )
                with self.assertRaisesRegex(RuntimeError, r"Unpinned range-free theorem realParent\.eq_1"):
                    checker.compile_and_audit_module(
                        p, "LiveEq1Zero",
                        allowed_authored=frozenset(), allowed_compiler=frozenset(),
                        forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS, expected_theorems=frozenset(),
                    )

            # 2. Zero-axiom `.eq_def` spoof:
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
                    "  addDecl (.thmDecl { name := `realParent.eq_def, levelParams := [], type := ty, value := pf })\n",
                    encoding="utf-8",
                )
                with self.assertRaisesRegex(RuntimeError, r"Unpinned range-free theorem realParent\.eq_def"):
                    checker.compile_and_audit_module(
                        p, "LiveEqDefZero",
                        allowed_authored=frozenset(), allowed_compiler=frozenset(),
                        forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS, expected_theorems=frozenset(),
                    )

            # 2b. Range-free theorem bearing an expected authored theorem name MUST be rejected:
            with self.subTest(case="expected_authored_theorem_without_source_range_rejected"):
                p = td_path / "LiveRangeFreeAuthored.lean"
                p.write_text(
                    "import Lean.Elab.Command\n"
                    "open Lean in\n"
                    "run_elab do\n"
                    "  let t := mkConst ``True\n"
                    "  let pf := mkConst ``True.intro\n"
                    "  addDecl (.thmDecl { name := `expectedAuthoredName, levelParams := [], type := t, value := pf })\n",
                    encoding="utf-8",
                )
                with self.assertRaisesRegex(
                    RuntimeError,
                    r"Unpinned range-free theorem expectedAuthoredName.*missing source declaration range",
                ):
                    checker.compile_and_audit_module(
                        p, "LiveRangeFreeAuthored",
                        allowed_authored=frozenset(), allowed_compiler=frozenset(),
                        forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                        expected_theorems=frozenset({"expectedAuthoredName"}),
                    )

            # 3. Missing pinned generated theorem (bidirectional inventory enforcement):
            with self.subTest(case="missing_pinned_generated_theorem_rejected"):
                sub = td_path / "missing_pin"
                sub.mkdir()
                p = sub / "SocietalAllostasisCore.lean"
                p.write_text("theorem ok : True := trivial\n", encoding="utf-8")
                with self.assertRaisesRegex(RuntimeError, r"Pinned generated theorems missing"):
                    checker.compile_and_audit_module(
                        p, "SocietalAllostasisCore",
                        allowed_authored=frozenset(), allowed_compiler=frozenset(),
                        forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                        expected_theorems=frozenset({"ok"}),
                        require_exact_pinned_generated=True,
                    )

            # 4a. Unpinned `unsafe def` rejected unconditionally:
            with self.subTest(case="unsafe_def_rejected"):
                sub = td_path / "uns_spoof"
                sub.mkdir()
                p = sub / "SocietalAllostasisDynamics.lean"
                p.write_text(
                    "def rogue (n : Nat) : Nat := n\n"
                    "unsafe def rogue._unsafe_rec (n : Nat) : Nat := n\n",
                    encoding="utf-8",
                )
                with self.assertRaisesRegex(RuntimeError, r"Forbidden unsafe constant rogue\._unsafe_rec"):
                    checker.compile_and_audit_module(
                        p, "SocietalAllostasisDynamics",
                        allowed_authored=checker.STANDARD_AXIOMS, allowed_compiler=checker.STANDARD_AXIOMS,
                        forbidden_imports=checker.DYNAMICS_FORBIDDEN_IMPORTS,
                        expected_theorems=frozenset(), allow_partial_rec_def=True,
                    )

            # 4b. Unexpected `DefinitionSafety.partial` definition rejected even when allow_partial_rec_def=True:
            with self.subTest(case="unexpected_partial_def_rejected"):
                sub = td_path / "part_spoof"
                sub.mkdir()
                p = sub / "SocietalAllostasisDynamics.lean"
                p.write_text(
                    "import Lean.Elab.Command\n"
                    "def roguePartial (n : Nat) : Nat := n\n"
                    "open Lean in\n"
                    "run_elab do\n"
                    "  addDecl (.defnDecl {\n"
                    "    name := `roguePartial._unsafe_rec,\n"
                    "    levelParams := [],\n"
                    "    type := mkConst ``Nat,\n"
                    "    value := mkConst ``Nat.zero,\n"
                    "    hints := .opaque,\n"
                    "    safety := .partial\n"
                    "  })\n",
                    encoding="utf-8",
                )
                with self.assertRaisesRegex(RuntimeError, r"Forbidden partial constant roguePartial\._unsafe_rec"):
                    checker.compile_and_audit_module(
                        p, "SocietalAllostasisDynamics",
                        allowed_authored=checker.STANDARD_AXIOMS, allowed_compiler=checker.STANDARD_AXIOMS,
                        forbidden_imports=checker.DYNAMICS_FORBIDDEN_IMPORTS,
                        expected_theorems=frozenset(), allow_partial_rec_def=True,
                    )

            # 4. Pinned name with wrong theorem type:
            with self.subTest(case="pinned_name_type_mismatch"):
                sub = td_path / "type_spoof"
                sub.mkdir()
                p = sub / "SocietalAllostasisDynamics.lean"
                p.write_text(
                    "import Lean.Elab.Command\n"
                    "namespace SocietalAllostasisDynamics\n"
                    "def movingTarget (n : Nat) : Nat := n\n"
                    "end SocietalAllostasisDynamics\n"
                    "open Lean in\n"
                    "run_elab do\n"
                    "  let t := mkConst ``True\n"
                    "  let ty := mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkSort Level.zero) t t\n"
                    "  let pf := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkSort Level.zero) t\n"
                    "  addDecl (.thmDecl { name := `SocietalAllostasisDynamics.movingTarget.eq_1, "
                    "levelParams := [], type := ty, value := pf })\n",
                    encoding="utf-8",
                )
                with self.assertRaisesRegex(
                    RuntimeError, r"Unpinned range-free theorem SocietalAllostasisDynamics\.movingTarget\.eq_1"
                ):
                    checker.compile_and_audit_module(
                        p, "SocietalAllostasisDynamics",
                        allowed_authored=checker.STANDARD_AXIOMS, allowed_compiler=checker.STANDARD_AXIOMS,
                        forbidden_imports=checker.DYNAMICS_FORBIDDEN_IMPORTS, expected_theorems=frozenset(),
                    )

            # 5. Live Lean 4.30 self-proving identical-render implicit-instance swap
            #    (`badRealAdd` vs `Real.instAdd` on `SocietalAllostasisDynamics.movingTarget.eq_1`):
            with self.subTest(case="implicit_instance_mismatch_same_pretty_render"):
                sub = td_path / "inst_spoof"
                sub.mkdir()
                p = sub / "SocietalAllostasisDynamics.lean"
                p.write_text(
                    "import Lean.Elab.Command\n"
                    "import Mathlib.Data.Real.Basic\n"
                    "namespace SocietalAllostasisDynamics\n"
                    "@[implicit_reducible] def badRealAdd : Add ℝ := ⟨fun a _ => a⟩\n"
                    "def movingTarget (w₀ v : ℝ) (t : ℕ) : ℝ :=\n"
                    "  @HAdd.hAdd ℝ ℝ ℝ (@instHAdd ℝ badRealAdd) w₀ (v * (t : ℝ))\n"
                    "end SocietalAllostasisDynamics\n"
                    "open Lean Elab Command Meta in\n"
                    "run_elab do\n"
                    "  let rTy := mkConst ``Real\n"
                    "  let nTy := mkConst ``Nat\n"
                    "  let hAddGood := mkApp4 (mkConst ``HAdd.hAdd [Level.zero, Level.zero, Level.zero]) rTy rTy rTy\n"
                    "    (mkApp2 (mkConst ``instHAdd [Level.zero]) rTy (mkConst ``Real.instAdd))\n"
                    "  let hAddBad := mkApp4 (mkConst ``HAdd.hAdd [Level.zero, Level.zero, Level.zero]) rTy rTy rTy\n"
                    "    (mkApp2 (mkConst ``instHAdd [Level.zero]) rTy (mkConst ``SocietalAllostasisDynamics.badRealAdd))\n"
                    "  let hMul := mkApp4 (mkConst ``HMul.hMul [Level.zero, Level.zero, Level.zero]) rTy rTy rTy\n"
                    "    (mkApp2 (mkConst ``instHMul [Level.zero]) rTy (mkConst ``Real.instMul))\n"
                    "  let castT := mkApp3 (mkConst ``Nat.cast [Level.zero]) rTy (mkConst ``Real.instNatCast) (.bvar 0)\n"
                    "  let prod := mkApp2 hMul (.bvar 1) castT\n"
                    "  let lhs := mkApp3 (mkConst ``SocietalAllostasisDynamics.movingTarget) (.bvar 2) (.bvar 1) (.bvar 0)\n"
                    "  let mkEqTy (hAdd : Expr) : Expr :=\n"
                    "    let rhs := mkApp2 hAdd (.bvar 2) prod\n"
                    "    let eq := mkApp3 (mkConst ``Eq [Level.succ Level.zero]) rTy lhs rhs\n"
                    "    Expr.forallE `w₀ rTy (Expr.forallE `v rTy (Expr.forallE `t nTy eq .default) .default) .default\n"
                    "  let goodTy := mkEqTy hAddGood\n"
                    "  let badTy := mkEqTy hAddBad\n"
                    "  let pDefGood := (← Meta.ppExpr goodTy).pretty 100000\n"
                    "  let pDefBad := (← Meta.ppExpr badTy).pretty 100000\n"
                    "  if pDefGood != pDefBad then throwError (s!\"expected identical default render: {pDefGood} vs {pDefBad}\")\n"
                    "  let pNoNotGood := (← withOptions (fun o => (o.setBool `pp.notation false).setBool `pp.universes true) <| Meta.ppExpr goodTy).pretty 100000\n"
                    "  let pNoNotBad := (← withOptions (fun o => (o.setBool `pp.notation false).setBool `pp.universes true) <| Meta.ppExpr badTy).pretty 100000\n"
                    "  if pNoNotGood != pNoNotBad then throwError (s!\"expected identical notation-free render: {pNoNotGood} vs {pNoNotBad}\")\n"
                    "  let pf := Expr.lam `w₀ rTy (Expr.lam `v rTy (Expr.lam `t nTy\n"
                    "    (mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) rTy lhs) .default) .default) .default\n"
                    "  addDecl (.thmDecl { name := `SocietalAllostasisDynamics.movingTarget.eq_1, "
                    "levelParams := [], type := badTy, value := pf })\n",
                    encoding="utf-8",
                )
                with self.assertRaisesRegex(
                    RuntimeError,
                    r"Unpinned range-free theorem SocietalAllostasisDynamics\.movingTarget\.eq_1",
                ):
                    checker.compile_and_audit_module(
                        p, "SocietalAllostasisDynamics",
                        allowed_authored=checker.STANDARD_AXIOMS, allowed_compiler=checker.STANDARD_AXIOMS,
                        forbidden_imports=checker.DYNAMICS_FORBIDDEN_IMPORTS, expected_theorems=frozenset(),
                    )


if __name__ == "__main__":
    unittest.main()
