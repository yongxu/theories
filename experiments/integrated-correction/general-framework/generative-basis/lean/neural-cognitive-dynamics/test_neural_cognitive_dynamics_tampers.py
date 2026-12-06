#!/usr/bin/env python3
"""Negative tamper tests for `check_neural_cognitive_dynamics.py` (`-O`-safe, zero bare `assert`)."""
from __future__ import annotations

from pathlib import Path
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import check_neural_cognitive_dynamics as checker  # noqa: E402


class TestNeuralCognitiveDynamicsTampers(unittest.TestCase):
    def test_01_rejects_sorry_token(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "BadSorry.lean"
            p.write_text("theorem t : True := by sorry\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*sorry"):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_02_rejects_axiom_and_native_decide(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "BadAxiom.lean"
            p1.write_text("private axiom cheat : False\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*axiom"):
                checker.scan_source(p1, checker.CORE_FORBIDDEN_IMPORTS)

            p2 = Path(td) / "BadNative.lean"
            p2.write_text("theorem t : 1 + 1 = 2 := by native_decide\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*native_decide"):
                checker.scan_source(p2, checker.CORE_FORBIDDEN_IMPORTS)

    def test_03_rejects_escape_tokens(self) -> None:
        cases = [
            ("unsafe def f : Nat := 0\n", r"unsafe"),
            ("@[extern \"c_fn\"] def f : Nat := 0\n", r"extern"),
            ("@[implemented_by f] def g : Nat := 0\n", r"implemented_by"),
            ("opaque x : Nat := 0\n", r"opaque"),
            ("partial def loop (n : Nat) : Nat := loop n\n", r"partial"),
            ("def bad := skipKernelTC\n", r"skipKernelTC"),
        ]
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            for idx, (src, pat) in enumerate(cases):
                p = Path(td) / f"Escape{idx}.lean"
                p.write_text(src, encoding="utf-8")
                with self.assertRaisesRegex(RuntimeError, pat):
                    checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_04_rejects_line_comment_masking_block_comment(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "BadMask.lean"
            p.write_text("-- /-\ntheorem sneaky : False := sorry\n-- -/\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*sorry"):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_05_rejects_mathlib_in_l1_and_quantum_in_l2(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "BadL1.lean"
            p1.write_text("import\n  Mathlib.Data.Real.Basic\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'Mathlib\.Data\.Real\.Basic'"):
                checker.scan_source(p1, checker.CORE_FORBIDDEN_IMPORTS)

            p2 = Path(td) / "BadL1Op.lean"
            p2.write_text("import OperationalSpace.WillemsDissipative\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'OperationalSpace\.WillemsDissipative'"):
                checker.scan_source(p2, checker.CORE_FORBIDDEN_IMPORTS)

            p3 = Path(td) / "BadL2.lean"
            p3.write_text("import QuantumOperatorLayer\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'QuantumOperatorLayer'"):
                checker.scan_source(p3, checker.PHASE_FORBIDDEN_IMPORTS)

    def test_06_rejects_propext_leak_in_l1(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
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

    def test_07_rejects_custom_axiom_in_l2(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "CustomAx.lean"
            p.write_text(
                "axiom bogusAx : False\ntheorem bogus : False := bogusAx\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, r"Forbidden axiom declaration bogusAx"):
                checker.compile_and_audit_module(
                    p,
                    "CustomAx",
                    allowed_authored=checker.STANDARD_AXIOMS,
                    allowed_compiler=checker.STANDARD_AXIOMS,
                    forbidden_imports=checker.PHASE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"bogus"}),
                )

    def test_08_rejects_missing_expected_theorem(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "MissingThm.lean"
            p.write_text("theorem onlyOne : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Expected theorems missing.*dualTimescale_viable_kernel"):
                checker.compile_and_audit_module(
                    p,
                    "MissingThm",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset({"propext"}),
                    forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"onlyOne", "dualTimescale_viable_kernel"}),
                )

    def test_09_rejects_unclosed_block_comment(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "Unclosed.lean"
            p.write_text("/- unclosed\ntheorem ok : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Unclosed block comment"):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_10_compiler_helper_classification(self) -> None:
        self.assertFalse(checker.is_compiler_helper("NeuralCognitiveDynamics.sneaky", "theorem", False, False))
        self.assertFalse(checker.is_compiler_helper("NeuralCognitiveDynamics.DualState.mk.injEq", "theorem", True, True))
        self.assertFalse(checker.is_compiler_helper("NeuralCognitiveDynamics.foo._proof_1", "theorem", True, False))
        self.assertTrue(checker.is_compiler_helper("NeuralCognitiveDynamics.DualState.mk.injEq", "theorem", False, True))

    def test_11_world_model_bridge_registered_and_missing_rejected(self) -> None:
        mods = {spec["mod"]: spec for spec in checker.MODULE_SPECS}
        self.assertIn("NeuralCognitiveDynamics.WorldModelBridge", mods)
        self.assertEqual(mods["NeuralCognitiveDynamics.WorldModelBridge"]["layer"], "L2")
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "MissingBridge.lean"
            p.write_text("theorem ok : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Expected theorems missing.*int_aliasing_embeds_to_real_blindness_wall"):
                checker.compile_and_audit_module(
                    p,
                    "MissingBridge",
                    allowed_authored=checker.STANDARD_AXIOMS,
                    allowed_compiler=checker.STANDARD_AXIOMS,
                    forbidden_imports=checker.PHASE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"ok", "int_aliasing_embeds_to_real_blindness_wall"}),
                )


if __name__ == "__main__":
    unittest.main()
