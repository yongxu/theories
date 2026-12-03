#!/usr/bin/env python3
"""Negative tamper tests for `check_evolutionary_way.py` (`-O`-safe, zero bare `assert`).

Every negative test asserts the SPECIFIC expected rejection reason via `assertRaisesRegex` so an
unrelated compile or audit error can never falsely pass a tamper check. Covers both Core (L1) and
Dynamics (L2) policies, escape tokens, live Lean 4.30 `run_elab`/`addDecl` injections (`.eq_1`,
`.eq_def`, `[propext]` `.eq_2`, empty Core inventory, pinned-name type mismatch, and a live
self-proving identical-render implicit-instance swap on `EvolutionaryWayDynamics.V_key.eq_1`).
"""
from __future__ import annotations

from pathlib import Path
import re
from subprocess import CompletedProcess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import check_evolutionary_way as checker  # noqa: E402


CORE = "EvolutionaryWayCore"
DYNAMICS = "EvolutionaryWayDynamics"


def audit_const(name, pin, *, kind="theorem", has_range=False, induct=False,
                definition=False, referenced=False, field=False):
    parent, levels, pretty, expr, axioms = pin
    flags = (has_range, induct, definition, referenced, False, False, False, field)
    return "\t".join(("AUDIT_CONST", kind, name, *(str(flag).lower() for flag in flags),
                      parent, levels, ",".join(axioms), pretty, expr))


def mock_audit(module, lines, *, expected_theorems=frozenset(), **policy):
    """Exercise the real audit parser and policy with only the two Lean processes replaced."""
    compiled = CompletedProcess([], 0, stdout="", stderr="")
    audited = CompletedProcess([], 0, stdout="\n".join(lines), stderr="")
    with patch.object(checker, "run_lean_cmd", side_effect=[compiled, audited]):
        return checker.compile_and_audit_module(
            Path(module + ".lean"), module,
            allowed_authored=frozenset() if module == CORE else checker.STANDARD_AXIOMS,
            allowed_compiler=frozenset({"propext"}) if module == CORE else checker.STANDARD_AXIOMS,
            forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS if module == CORE else checker.DYNAMICS_FORBIDDEN_IMPORTS,
            expected_theorems=expected_theorems, **policy,
        )


class TestEvolutionaryWayTampers(unittest.TestCase):
    def test_1_rejects_sorry_and_admit_tokens(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_es1_tamper_") as td:
            p = Path(td) / "BadSorry.lean"
            for token in ("sorry", "admit"):
                p.write_text(f"theorem t : True := by {token}\n", encoding="utf-8")
                with self.subTest(token=token):
                    with self.assertRaisesRegex(RuntimeError, rf"Forbidden token.*{token}"):
                        checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_2_rejects_private_axiom_and_native_decide(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_es1_tamper_") as td:
            p1 = Path(td) / "BadAxiom.lean"
            p1.write_text("private axiom cheat : False\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*axiom"):
                checker.scan_source(p1, checker.CORE_FORBIDDEN_IMPORTS)

            p2 = Path(td) / "BadNative.lean"
            p2.write_text("theorem t : 1 + 1 = 2 := by native_decide\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*native_decide"):
                checker.scan_source(p2, checker.CORE_FORBIDDEN_IMPORTS)

    def test_3_rejects_escape_tokens_including_notation_and_unexpander(self) -> None:
        cases = [
            ("unsafe def f : Nat := 0\n", r"unsafe"),
            ("@[extern \"c_fn\"] def f : Nat := 0\n", r"extern"),
            ("@[implemented_by f] def g : Nat := 0\n", r"implemented_by"),
            ("opaque x : Nat := 0\n", r"opaque"),
            ("partial def loop (n : Nat) : Nat := loop n\n", r"partial"),
            ("def bad := skipKernelTC\n", r"skipKernelTC"),
            ("notation \"foo\" => 0\n", r"notation"),
            ("@[app_unexpander Nat.add] def u := 0\n", r"app_unexpander"),
            ("@[app_delab Nat.add] def d := 0\n", r"app_delab"),
        ]
        with tempfile.TemporaryDirectory(prefix="_es1_tamper_") as td:
            for idx, (src, pat) in enumerate(cases):
                p = Path(td) / f"Escape{idx}.lean"
                p.write_text(src, encoding="utf-8")
                for policy in (checker.CORE_FORBIDDEN_IMPORTS, checker.DYNAMICS_FORBIDDEN_IMPORTS):
                    with self.subTest(token=pat, policy=policy):
                        with self.assertRaisesRegex(RuntimeError, rf"Forbidden token.*{pat}"):
                            checker.scan_source(p, policy)

    def test_4_rejects_line_comment_masking_block_comment(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_es1_tamper_") as td:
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
        with tempfile.TemporaryDirectory(prefix="_es1_tamper_") as td:
            p1 = Path(td) / "BadCoreImport.lean"
            p1.write_text("import\n  Mathlib.Data.Real.Basic\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'Mathlib\.Data\.Real\.Basic'"):
                checker.scan_source(p1, checker.CORE_FORBIDDEN_IMPORTS)

            p2 = Path(td) / "BadDynImport.lean"
            p2.write_text("import QuantumOperatorLayer\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'QuantumOperatorLayer'"):
                checker.scan_source(p2, checker.DYNAMICS_FORBIDDEN_IMPORTS)

    def test_6_rejects_propext_in_zero_axiom_core(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_es1_tamper_") as td:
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

    def test_7_rejects_custom_axiom_in_dynamics(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_es1_tamper_") as td:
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

    def test_8_rejects_missing_expected_theorem(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_es1_tamper_") as td:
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

    def test_9_rejects_unclosed_block_comment(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_es1_tamper_") as td:
            p = Path(td) / "Unclosed.lean"
            p.write_text("/- unclosed comment\ntheorem ok : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Unclosed block comment"):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_10_compiler_helper_and_aux_proof_require_pinned_kernel_expr(self) -> None:
        helper = checker.is_compiler_helper
        for kind in ("ctor", "recursor"):
            self.assertTrue(helper("T.mk", kind, False, True, False))
            self.assertFalse(helper("T.mk", kind, True, True, False))
        for suffix in (".inj", ".sizeOf_spec", ".noConfusion"):
            self.assertTrue(helper("T.mk" + suffix, "theorem", False, True, False, CORE))
        self.assertFalse(helper("T.mk.injEq", "theorem", False, True, False, CORE))
        self.assertEqual(checker.PINNED_EQ_HELPER_INVENTORY[CORE], {})
        self.assertEqual(checker.PINNED_AUX_PROOF_INVENTORY[CORE], {})
        for suffix in checker.DEF_EQ_SUFFIXES:
            self.assertFalse(helper("EvolutionaryWay.f" + suffix, "theorem", False, False, True, CORE))

        name = "EvolutionaryWay.BiosphereState.mk.injEq"
        pin = checker.PINNED_INDUCT_PROPEXT_INVENTORY[CORE][name]
        self.assertTrue(helper(name, "theorem", False, True, False, CORE, *pin))
        self.assertFalse(helper(name, "theorem", False, False, False, CORE, *pin))
        self.assertFalse(helper(name, "theorem", True, True, False, CORE, *pin))
        parent, levels, pretty, expr, axs = pin
        for tampered_name, tampered_pin in (
            ("T.mk.injEq", pin),
            (name, ("Wrong.mk", levels, pretty, expr, axs)),
            (name, (parent, levels, pretty, 'C(S(A,"True"),[])', axs)),
            (name, (parent, levels, pretty, expr, [])),
        ):
            with self.subTest(name=tampered_name, parent=tampered_pin[0], axioms=tampered_pin[-1]):
                self.assertFalse(helper(tampered_name, "theorem", False, True, False, CORE, *tampered_pin))
                if tampered_pin[-1]:
                    row = audit_const(tampered_name, tampered_pin, induct=True)
                    with self.assertRaisesRegex(RuntimeError, r"Disallowed axioms.*propext.*" + re.escape(tampered_name)):
                        mock_audit(CORE, [row])

        name = "EvolutionaryWayDynamics.V_key.eq_1"
        pin = checker.PINNED_EQ_HELPER_INVENTORY[DYNAMICS][name]
        parent, levels, pretty, expr, axs = pin
        instance = 'C(S(S(A,"Real"),"instSub"),[])'
        self.assertIn(instance, expr)
        self.assertIn('C(S(S(A,"Real"),"instDivInvMonoid"),[])', expr)
        self.assertTrue(helper(name, "theorem", False, False, True, DYNAMICS, *pin))
        self.assertFalse(helper(name, "theorem", False, False, True, CORE, *pin))
        self.assertFalse(helper(name, "theorem", True, False, True, DYNAMICS, *pin))
        # A single string component containing a dot differs from two components.
        for tampered in (
            (parent, levels, pretty, expr.replace(instance, 'C(S(A,"Real.instSub"),[])'), axs),
            (parent, levels, pretty, expr.replace(instance, 'C(S(S(A,"Real"),"badSub"),[])'), axs),
            (parent, levels, pretty, expr, []),
        ):
            self.assertFalse(helper(name, "theorem", False, False, True, DYNAMICS, *tampered))

        name = "EvolutionaryWayDynamics.AnytimeBound._proof_1"
        parent, levels, pretty, expr, axs = checker.PINNED_AUX_PROOF_INVENTORY[DYNAMICS][name]
        self.assertIn('C(S(S(A,"Nat"),"AtLeastTwo"),[])', expr)
        args = (DYNAMICS, name, "theorem", False, True)
        self.assertTrue(checker.is_pinned_aux_proof(*args, True, parent, levels, pretty, expr, axs))
        self.assertFalse(checker.is_pinned_aux_proof(*args, False, parent, levels, pretty, expr, axs))
        self.assertFalse(checker.is_pinned_aux_proof(*args, True, parent, levels, pretty, expr, []))
        self.assertFalse(checker.is_pinned_aux_proof(*args, True, parent, levels, pretty, expr + "x", axs))

        name = "EvolutionaryWay.SubstrateMorphism.comm"
        pin = checker.PINNED_STRUCT_PROJ_INVENTORY[CORE][name]
        metadata = dict(has_range=True, induct=True, field=True)
        receipt = mock_audit(CORE, [audit_const(name, pin, **metadata)])
        self.assertEqual(receipt["struct_prop_projections"], {name: []})
        for flag in metadata:
            with self.subTest(missing_flag=flag):
                row = audit_const(name, pin, **{**metadata, flag: False})
                with self.assertRaisesRegex(RuntimeError, "Unexpected authored theorems.*" + re.escape(name)):
                    mock_audit(CORE, [row])

    def test_11_rejects_programmatic_run_elab_proof_injection(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_es1_tamper_") as td:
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
                "  addDecl (.thmDecl { name := `EvolutionaryWay.fake._proof_1, "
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

    def test_12_rejects_unpinned_and_implicit_instance_swapped_eq_helpers_live(self) -> None:
        """Live Lean 4.30 regressions covering `.eq_1` / `.eq_def` zero-axiom paths, `[propext]`
        `.eq_2`, empty Core equation inventory, pinned-name type mismatch, AND a live self-proving
        implicit-instance swap (`badRealSub` vs `Real.instSub`) whose default and notation-free
        pretty-prints are byte-for-byte identical to `EvolutionaryWayDynamics.V_key.eq_1`."""
        with tempfile.TemporaryDirectory(prefix="_es1_tamper_") as td:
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
                    "  addDecl (.thmDecl { name := `realParent.eq_1, levelParams := [], type := ty, value := pf })\n",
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
                    "  addDecl (.thmDecl { name := `realParent.eq_def, levelParams := [], type := ty, value := pf })\n",
                    encoding="utf-8",
                )
                with self.assertRaisesRegex(RuntimeError, r"Unexpected authored theorems.*realParent\.eq_def"):
                    checker.compile_and_audit_module(
                        p, "LiveEqDefZero",
                        allowed_authored=frozenset(), allowed_compiler=frozenset({"propext"}),
                        forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS, expected_theorems=frozenset(),
                    )

            with self.subTest(case="eq_2_propext_spoof"):
                p = td_path / "LiveEq2Propext.lean"
                p.write_text(
                    "import Lean.Elab.Command\n"
                    "def realParent (n : Nat) : Nat := n\n"
                    "open Lean in\n"
                    "run_elab do\n"
                    "  let t := mkConst ``True\n"
                    "  let ty := mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkSort Level.zero) t t\n"
                    "  let pf := mkApp3 (mkConst ``propext) t t (mkApp (mkConst ``Iff.rfl) t)\n"
                    "  addDecl (.thmDecl { name := `realParent.eq_2, levelParams := [], type := ty, value := pf })\n",
                    encoding="utf-8",
                )
                with self.assertRaisesRegex(RuntimeError, r"Disallowed axioms.*propext.*realParent\.eq_2"):
                    checker.compile_and_audit_module(
                        p, "LiveEq2Propext",
                        allowed_authored=frozenset(), allowed_compiler=frozenset({"propext"}),
                        forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS, expected_theorems=frozenset(),
                    )

            with self.subTest(case="implicit_instance_mismatch_same_pretty_render"):
                sub = td_path / "inst_spoof"
                sub.mkdir()
                p = sub / "EvolutionaryWayDynamics.lean"
                p.write_text(
                    "import Lean.Elab.Command\n"
                    "import Mathlib.Data.Real.Basic\n"
                    "namespace EvolutionaryWayDynamics\n"
                    "@[implicit_reducible] def badRealSub : Sub ℝ := ⟨fun a _ => a⟩\n"
                    "noncomputable def V_key (γ gKey : ℝ) : ℝ :=\n"
                    "  @HDiv.hDiv ℝ ℝ ℝ (@instHDiv ℝ (@DivInvMonoid.toDiv ℝ Real.instDivInvMonoid))\n"
                    "    gKey (@HSub.hSub ℝ ℝ ℝ (@instHSub ℝ badRealSub) 1 γ)\n"
                    "end EvolutionaryWayDynamics\n"
                    "open Lean Elab Command Meta in\n"
                    "run_elab do\n"
                    "  let rTy := mkConst ``Real\n"
                    "  let oneR := mkApp3 (mkConst ``OfNat.ofNat [Level.zero]) rTy (.lit (.natVal 1))\n"
                    "    (mkApp2 (mkConst ``One.toOfNat1 [Level.zero]) rTy (mkConst ``Real.instOne))\n"
                    "  let hDiv := mkApp4 (mkConst ``HDiv.hDiv [Level.zero, Level.zero, Level.zero]) rTy rTy rTy\n"
                    "    (mkApp2 (mkConst ``instHDiv [Level.zero]) rTy\n"
                    "      (mkApp2 (mkConst ``DivInvMonoid.toDiv [Level.zero]) rTy (mkConst ``Real.instDivInvMonoid)))\n"
                    "  let hSubGood := mkApp4 (mkConst ``HSub.hSub [Level.zero, Level.zero, Level.zero]) rTy rTy rTy\n"
                    "    (mkApp2 (mkConst ``instHSub [Level.zero]) rTy (mkConst ``Real.instSub))\n"
                    "  let hSubBad := mkApp4 (mkConst ``HSub.hSub [Level.zero, Level.zero, Level.zero]) rTy rTy rTy\n"
                    "    (mkApp2 (mkConst ``instHSub [Level.zero]) rTy (mkConst ``EvolutionaryWayDynamics.badRealSub))\n"
                    "  let lhs := mkApp2 (mkConst ``EvolutionaryWayDynamics.V_key) (.bvar 1) (.bvar 0)\n"
                    "  let mkEqTy (hSub : Expr) : Expr :=\n"
                    "    let rhs := mkApp2 hDiv (.bvar 0) (mkApp2 hSub oneR (.bvar 1))\n"
                    "    let eq := mkApp3 (mkConst ``Eq [Level.succ Level.zero]) rTy lhs rhs\n"
                    "    Expr.forallE `γ rTy (Expr.forallE `gKey rTy eq .default) .default\n"
                    "  let goodTy := mkEqTy hSubGood\n"
                    "  let badTy := mkEqTy hSubBad\n"
                    "  let pDefGood := (← Meta.ppExpr goodTy).pretty 100000\n"
                    "  let pDefBad := (← Meta.ppExpr badTy).pretty 100000\n"
                    "  if pDefGood != pDefBad then throwError (s!\"expected identical default render: {pDefGood} vs {pDefBad}\")\n"
                    "  let pNoNotGood := (← withOptions (fun o => (o.setBool `pp.notation false).setBool `pp.universes true) <| Meta.ppExpr goodTy).pretty 100000\n"
                    "  let pNoNotBad := (← withOptions (fun o => (o.setBool `pp.notation false).setBool `pp.universes true) <| Meta.ppExpr badTy).pretty 100000\n"
                    "  if pNoNotGood != pNoNotBad then throwError (s!\"expected identical notation-free render: {pNoNotGood} vs {pNoNotBad}\")\n"
                    "  let pf := Expr.lam `γ rTy (Expr.lam `gKey rTy\n"
                    "    (mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) rTy lhs) .default) .default\n"
                    "  addDecl (.thmDecl { name := `EvolutionaryWayDynamics.V_key.eq_1, levelParams := [], type := badTy, value := pf })\n",
                    encoding="utf-8",
                )
                with self.assertRaisesRegex(
                    RuntimeError,
                    r"Unexpected authored theorems.*EvolutionaryWayDynamics\.V_key\.eq_1",
                ):
                    checker.compile_and_audit_module(
                        p,
                        "EvolutionaryWayDynamics",
                        allowed_authored=checker.STANDARD_AXIOMS,
                        allowed_compiler=checker.STANDARD_AXIOMS,
                        forbidden_imports=checker.DYNAMICS_FORBIDDEN_IMPORTS,
                        expected_theorems=frozenset(),
                    )


    def test_13_rejects_missing_pinned_inventories_and_exact_axiom_mismatch(self) -> None:
        families = (
            ("equation helpers", checker.PINNED_EQ_HELPER_INVENTORY, dict(definition=True)),
            ("auxiliary proofs", checker.PINNED_AUX_PROOF_INVENTORY, dict(definition=True, referenced=True)),
            ("structure projections", checker.PINNED_STRUCT_PROJ_INVENTORY, dict(has_range=True, induct=True, field=True)),
            (".mk.injEq helpers", checker.PINNED_INDUCT_PROPEXT_INVENTORY, dict(induct=True)),
        )
        for module, counts in ((CORE, (0, 0, 2, 8)), (DYNAMICS, (3, 3, 0, 0))):
            expected_axioms = frozenset() if module == CORE else checker.STANDARD_AXIOMS
            policy = dict(enforce_pinned_inventories=True, expected_theorem_axioms=expected_axioms,
                          expected_theorems=frozenset({"t"}))
            ordinary = ("", "", "", "", [])
            theorem_pin = ("", "", "True", 'C(S(A,"True"),[])', sorted(expected_axioms))
            rows = {
                "sourceDef": audit_const("sourceDef", ordinary, kind="def", has_range=True),
                "_sizeOf_1": audit_const("_sizeOf_1", ordinary, kind="def"),
                "t": audit_const("t", theorem_pin, has_range=True),
            }
            for family, inventory, flags in families:
                for name, pin in inventory[module].items():
                    rows[name] = audit_const(name, pin, **flags)
            receipt = mock_audit(module, rows.values(), **policy)
            self.assertEqual(tuple(receipt[key] for key in (
                "pinned_eq_helper_count", "pinned_aux_proof_count", "struct_prop_projection_count",
                "pinned_induct_propext_count")), counts)
            self.assertEqual(receipt["source_associated_defs_and_types"], {"sourceDef": []})
            self.assertEqual(receipt["generated_non_helper_constants"], {"_sizeOf_1": []})
            self.assertEqual(receipt["authored_theorems"], {"t": sorted(expected_axioms)})
            for family, inventory, _ in families:
                for name in inventory[module]:
                    with self.subTest(module=module, missing=name):
                        incomplete = [row for key, row in rows.items() if key != name]
                        message = f"Pinned {family} mismatch in {module}.lean: missing={[name]}"
                        with self.assertRaisesRegex(RuntimeError, re.escape(message)):
                            mock_audit(module, incomplete, **policy)
            missing_dr_rows = dict(rows)
            missing_dr_rows["t"] = audit_const("t", theorem_pin, has_range=False)
            with self.assertRaisesRegex(
                RuntimeError,
                rf"Authored theorem\(s\) in {re.escape(module)}\.lean missing direct source declaration range: \['t'\]",
            ):
                mock_audit(module, missing_dr_rows.values(), **policy)
            if module == DYNAMICS:
                rows["t"] = audit_const("t", (*theorem_pin[:4], []), has_range=True)
                with self.assertRaisesRegex(RuntimeError, r"Theorem axiom mismatch for t: expected .*propext.*got \[\]"):
                    mock_audit(module, rows.values(), **policy)

    def test_14_frozen_path_and_es1_boundary_enforcement(self) -> None:
        lean = "experiments/integrated-correction/general-framework/generative-basis/lean/"
        authorized = {
            lean + "evolutionary-way/EvolutionaryWayCore.lean",
            "papers/evolution-selecting-the-way-and-conscience/README.md",
        }
        self.assertEqual(checker.validate_changed_paths(authorized), sorted(authorized))
        frozen = (
            lean + "becoming/Becoming/PremiseRecognition.lean",
            "_process/FOUNDATION-FREEZE-v1.json", lean + "lakefile.toml", "papers/CATALOG.json",
            lean + "operational-space/README.md", lean + "quantum-operator-layer/README.md",
            lean + "periphery-manifest.json", lean + "lean-architecture.json", "papers/README.md",
            *(lean + package + "/README.md" for package in
              ("affective-attractors", "cognitive-attractors", "interconnected-becoming")),
        )
        outside = ("theories/becoming/ONE-PAGE.md", lean + "evolutionary-way-other/test.py",
                   "papers/evolution-selecting-the-way-and-conscience-old/README.md")
        for paths, reason in ((frozen, "Frozen paths modified"), (outside, "Paths outside ES1 allowlist")):
            for path in paths:
                with self.subTest(changed=path):
                    with self.assertRaisesRegex(RuntimeError, re.escape(f"{reason}: {[path]}")):
                        checker.validate_changed_paths(authorized | {path})

        roots = checker.CORE_ALLOWED_IMPORT_ROOTS
        for tag in ("AUDIT_IMPORT", "AUDIT_TRANS_IMPORT"):
            allowed = [f"{tag}\t{root}.Example" for root in roots]
            mock_audit(CORE, allowed, allowed_import_roots=roots)
            for root in ("GenerativeViability", "BecomingExtra"):
                module = root + ".Example"
                with self.subTest(tag=tag, module=module):
                    message = f"Disallowed transitive import root {root!r} ({module!r}) in {CORE}.lean"
                    with self.assertRaisesRegex(RuntimeError, re.escape(message)):
                        mock_audit(CORE, [*allowed, f"{tag}\t{module}"], allowed_import_roots=roots)
            with self.assertRaisesRegex(RuntimeError, r"Kernel-reported forbidden .* import 'Mathlib.Example'"):
                mock_audit(CORE, [f"{tag}\tMathlib.Example"], allowed_import_roots=roots | {"Mathlib"})


if __name__ == "__main__":
    unittest.main()
