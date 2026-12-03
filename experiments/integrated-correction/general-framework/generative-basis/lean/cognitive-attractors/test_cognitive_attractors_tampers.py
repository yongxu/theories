#!/usr/bin/env python3
"""Negative tamper tests for `check_cognitive_attractors.py` (`-O`-safe, zero bare `assert`).

Every negative test asserts the SPECIFIC expected rejection reason via `assertRaisesRegex` so an
unrelated compile or audit error can never falsely pass a tamper check. Covers both Core (L1) and
PhaseTransitions (L2) policies plus escape tokens (`unsafe`, `@[extern]`, `@[implemented_by]`,
`opaque`, `partial`, `skipKernelTC`).
"""
from __future__ import annotations

from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import check_cognitive_attractors as checker  # noqa: E402


class TestCognitiveAttractorsTampers(unittest.TestCase):
    def test_1_rejects_sorry_token(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_ea2_tamper_") as td:
            p = Path(td) / "BadSorry.lean"
            for token in ("sorry", "admit"):
                p.write_text(f"theorem t : True := by {token}\n", encoding="utf-8")
                with self.subTest(token=token):
                    with self.assertRaisesRegex(RuntimeError, rf"Forbidden token.*{token}"):
                        checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_2_rejects_private_axiom_and_native_decide(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_ea2_tamper_") as td:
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
        ]
        with tempfile.TemporaryDirectory(prefix="_ea2_tamper_") as td:
            for idx, (src, pat) in enumerate(cases):
                p = Path(td) / f"Escape{idx}.lean"
                p.write_text(src, encoding="utf-8")
                for policy in (checker.CORE_FORBIDDEN_IMPORTS, checker.PHASE_FORBIDDEN_IMPORTS):
                    with self.subTest(token=pat, policy=policy):
                        with self.assertRaisesRegex(RuntimeError, rf"Forbidden token.*{pat}"):
                            checker.scan_source(p, policy)

    def test_4_rejects_line_comment_masking_block_comment(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_ea2_tamper_") as td:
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
            escaped_newline = 'def text := "one\\\ntwo"\n'
            self.assertEqual(
                checker.strip_comments_lexical(escaped_newline).count("\n"),
                escaped_newline.count("\n"),
            )

    def test_5_rejects_forbidden_core_mathlib_and_phase_quantum_imports(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_ea2_tamper_") as td:
            p1 = Path(td) / "BadCoreImport.lean"
            p1.write_text("import\n  Mathlib.Data.Real.Basic\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'Mathlib\.Data\.Real\.Basic'"):
                checker.scan_source(p1, checker.CORE_FORBIDDEN_IMPORTS)

            p2 = Path(td) / "BadPhaseImport.lean"
            p2.write_text("import QuantumOperatorLayer\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'QuantumOperatorLayer'"):
                checker.scan_source(p2, checker.PHASE_FORBIDDEN_IMPORTS)

    def test_6_rejects_propext_in_zero_axiom_core(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_ea2_tamper_") as td:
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
        with tempfile.TemporaryDirectory(prefix="_ea2_tamper_") as td:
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
        with tempfile.TemporaryDirectory(prefix="_ea2_tamper_") as td:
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
        with tempfile.TemporaryDirectory(prefix="_ea2_tamper_") as td:
            p = Path(td) / "Unclosed.lean"
            p.write_text("/- unclosed comment\ntheorem ok : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Unclosed block comment"):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_10_compiler_helper_requires_both_no_decl_range_and_known_pattern(self) -> None:
        helper = checker.is_compiler_helper
        for kind in ("ctor", "recursor"):
            self.assertTrue(helper("T.mk", kind, False, True, False))
            self.assertFalse(helper("T.mk", kind, True, True, False))
        self.assertTrue(helper("T.mk.injEq", "theorem", False, True, False))
        self.assertFalse(helper("T.mk.injEq", "theorem", True, True, False))
        self.assertFalse(helper("T.mk.injEq", "theorem", False, False, True))
        for suffix in checker.DEF_EQ_SUFFIXES:
            self.assertTrue(helper("f" + suffix, "theorem", False, False, True, True))
            self.assertFalse(helper("f" + suffix, "theorem", False, False, True, False))
            self.assertFalse(helper("f" + suffix, "theorem", False, True, False, True))
            self.assertFalse(helper("f" + suffix, "def", False, False, True, True))
            self.assertFalse(helper("f" + suffix, "theorem", True, False, True, True))
        for suffix in ("._proof_1", "._match_1", "._simp_1", ".eq_10", ".eq_1.extra"):
            self.assertFalse(helper("f" + suffix, "theorem", False, False, True, True))

    def test_11_rejects_programmatic_run_elab_proof_injection(self) -> None:
        name = "CognitiveAttractors.fake._proof_1"
        self.assertFalse(checker.is_compiler_helper(name, "theorem", False, False, False))
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / "AuditFixture.lean"
            for token in ("run_elab", "addDecl", "run_cmd", "addAndCompile", "macro_rules",
                          "macro", "elab_rules", "elab", "syntax"):
                with self.subTest(token=token):
                    path.write_text(token + "\n")
                    with self.assertRaisesRegex(RuntimeError, "Forbidden token.*" + token):
                        checker.scan_source(path, checker.CORE_FORBIDDEN_IMPORTS)

            # Live Lean 4 programmatic-declaration injection test (referee's exact attack):
            # bypasses scan_source and verifies compile_and_audit_module rejects the injected
            # range-free `CognitiveAttractors.fake._proof_1` with `[propext]`.
            live_attack = Path(td) / "LiveProgAttack.lean"
            live_attack.write_text(
                "import Lean.Elab.Command\n"
                "open Lean in\n"
                "run_elab do\n"
                "  let t := mkConst ``True\n"
                "  let ty := mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkSort Level.zero) t t\n"
                "  let pf := mkApp3 (mkConst ``propext) t t (mkApp (mkConst ``Iff.rfl) t)\n"
                "  addDecl (.thmDecl { name := `CognitiveAttractors.fake._proof_1, "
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

    def test_12_rejects_unregistered_eq_suffix_with_valid_same_module_def(self) -> None:
        """Distinguishes a kernel-registered equation companion from an unregistered range-free
        declaration sharing the exact `.eq_2` suffix and a real same-module `def` parent."""
        with tempfile.TemporaryDirectory(prefix="_ea2_tamper_") as td:
            live_eq_attack = Path(td) / "LiveEqSpoof.lean"
            live_eq_attack.write_text(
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
                    live_eq_attack,
                    "LiveEqSpoof",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset({"propext"}),
                    forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset(),
                )
            # Even with 0 axioms, unregistered `realParent.eq_2` must NOT hide as a compiler helper:
            live_eq_zero = Path(td) / "LiveEqSpoofZero.lean"
            live_eq_zero.write_text(
                "import Lean.Elab.Command\n"
                "def realParent (n : Nat) : Nat := n\n"
                "open Lean in\n"
                "run_elab do\n"
                "  let t := mkConst ``True\n"
                "  let ty := mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkSort Level.zero) t t\n"
                "  let pf := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkSort Level.zero) t\n"
                "  addDecl (.thmDecl { name := `realParent.eq_2, "
                "levelParams := [], type := ty, value := pf })\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, r"Unexpected authored theorems.*realParent\.eq_2"):
                checker.compile_and_audit_module(
                    live_eq_zero,
                    "LiveEqSpoofZero",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset({"propext"}),
                    forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset(),
                )


if __name__ == "__main__":
    unittest.main()
