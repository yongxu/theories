#!/usr/bin/env python3
"""Negative tamper tests for `check_probability_closure.py` (`-B -O`-safe, zero bare `assert`).

Every negative test asserts the SPECIFIC expected rejection reason via `assertRaisesRegex` so an
unrelated error can never falsely pass a tamper check.
"""
from __future__ import annotations

from pathlib import Path
import os
from subprocess import CompletedProcess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import check_probability_closure as checker  # noqa: E402


def mock_audit(mod_name: str, lines: list[str], *, is_l1: bool, is_root: bool, expected: frozenset[str]):
    compiled = CompletedProcess([], 0, stdout="", stderr="")
    audited = CompletedProcess([], 0, stdout="\n".join(lines), stderr="")
    with tempfile.TemporaryDirectory(prefix="_fpc2_mock_") as td:
        b = Path(td)
        src = b / "Mock.lean"
        src.write_text("-- mock\n", encoding="utf-8")
        with patch.object(checker, "run_lean_cmd", side_effect=[compiled, audited]), \
             patch.object(checker, "sha256_file", return_value="0" * 64), \
             patch.object(Path, "relative_to", return_value=Path("probability-closure/Mock.lean")):
            return checker.audit_module_in_build_dir(
                b, src, mod_name, is_l1=is_l1, is_root=is_root, expected_theorems=expected
            )


class TestProbabilityClosureTampers(unittest.TestCase):
    def test_1_rejects_sorry_and_admit(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_fpc2_tamper_") as td:
            p = Path(td) / "Bad.lean"
            for tok in ("sorry", "admit"):
                p.write_text(f"theorem t : True := by {tok}\n", encoding="utf-8")
                with self.subTest(tok=tok):
                    with self.assertRaisesRegex(RuntimeError, rf"Forbidden token.*{tok}"):
                        checker.scan_source(p, checker.L1_FORBIDDEN_IMPORTS)

    def test_2_rejects_axiom_private_lemma_class_and_escapes(self) -> None:
        cases = [
            ("axiom cheat : False\n", r"axiom"),
            ("theorem t : 1 + 1 = 2 := by native_decide\n", r"native_decide"),
            ("unsafe def f : Nat := 0\n", r"unsafe"),
            ("@[extern \"c_fn\"] def f : Nat := 0\n", r"extern"),
            ("@[implemented_by f] def g : Nat := 0\n", r"implemented_by"),
            ("opaque x : Nat := 0\n", r"opaque"),
            ("partial def loop (n : Nat) : Nat := loop n\n", r"partial"),
            ("def bad := skipKernelTC\n", r"skipKernelTC"),
            ("private theorem hid : True := trivial\n", r"private"),
            ("lemma l : True := trivial\n", r"lemma"),
            ("class C (α : Type) where\n", r"class"),
            ("notation \"foo\" => 0\n", r"notation"),
        ]
        with tempfile.TemporaryDirectory(prefix="_fpc2_tamper_") as td:
            for idx, (src, pat) in enumerate(cases):
                p = Path(td) / f"Esc{idx}.lean"
                p.write_text(src, encoding="utf-8")
                with self.subTest(pat=pat):
                    with self.assertRaisesRegex(RuntimeError, rf"Forbidden token.*{pat}"):
                        checker.scan_source(p, checker.L2_FORBIDDEN_IMPORTS)

    def test_3_rejects_line_comment_masking_block_comment(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_fpc2_tamper_") as td:
            p = Path(td) / "Mask.lean"
            p.write_text("-- /-\ntheorem sneaky : False := sorry\n-- -/\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*sorry"):
                checker.scan_source(p, checker.L1_FORBIDDEN_IMPORTS)

            harmless = '/- outer\n/- sorry axiom -/\n-/\n-- admit\ndef s := "escaped \\" sorry"\n'
            p.write_text(harmless, encoding="utf-8")
            checker.scan_source(p, checker.L1_FORBIDDEN_IMPORTS)

    def test_4_rejects_forbidden_l1_and_l2_imports(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_fpc2_tamper_") as td:
            p1 = Path(td) / "BadL1.lean"
            p1.write_text("import\n  Mathlib.Data.Real.Basic\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'Mathlib\.Data\.Real\.Basic'"):
                checker.scan_source(p1, checker.L1_FORBIDDEN_IMPORTS)

            p2 = Path(td) / "BadL2.lean"
            p2.write_text("import QuantumOperatorLayer\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'QuantumOperatorLayer'"):
                checker.scan_source(p2, checker.L2_FORBIDDEN_IMPORTS)

    def test_5_rejects_non_import_in_root_umbrella(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_fpc2_tamper_") as td:
            p = Path(td) / "BadRoot.lean"
            p.write_text("import ProbabilityClosure.CausalCore\ndef extra : Nat := 1\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"must contain only `import ProbabilityClosure\.\*`"):
                checker.scan_source(p, checker.L2_FORBIDDEN_IMPORTS, import_only=True)

    def test_6_rejects_l1_authored_propext_leak_in_kernel_audit(self) -> None:
        lines = [
            "AUDIT_IMPORT\tBecoming.Kernel.Modal",
            "AUDIT_CONST\ttheorem\tProbabilityClosure.CausalCore.t1\ttrue\tfalse\tfalse\tfalse\tfalse\tfalse\tpropext",
        ]
        with self.assertRaisesRegex(RuntimeError, r"Disallowed axioms \['propext'\] on authored theorem"):
            mock_audit(
                "ProbabilityClosure.CausalCore",
                lines,
                is_l1=True,
                is_root=False,
                expected=frozenset({"ProbabilityClosure.CausalCore.t1"}),
            )

    def test_7_rejects_l1_kernel_disallowed_transitive_import(self) -> None:
        lines = [
            "AUDIT_TRANS_IMPORT\tMathlib.Tactic",
        ]
        with self.assertRaisesRegex(RuntimeError, r"Disallowed L1 import root 'Mathlib'"):
            mock_audit(
                "ProbabilityClosure.CausalCore",
                lines,
                is_l1=True,
                is_root=False,
                expected=frozenset(),
            )

    def test_8_rejects_l2_nonstandard_axiom_and_missing_theorem(self) -> None:
        lines_ax = [
            "AUDIT_CONST\ttheorem\tProbabilityClosure.CausalSCM.t1\ttrue\tfalse\tfalse\tfalse\tfalse\tfalse\tsorryAx",
        ]
        with self.assertRaisesRegex(RuntimeError, r"Disallowed axioms \['sorryAx'\]"):
            mock_audit(
                "ProbabilityClosure.CausalSCM",
                lines_ax,
                is_l1=False,
                is_root=False,
                expected=frozenset({"ProbabilityClosure.CausalSCM.t1"}),
            )

        lines_miss = [
            "AUDIT_IMPORT\tObservationalChannels.ObservationalFidelity",
        ]
        with self.assertRaisesRegex(RuntimeError, r"Missing expected theorems"):
            mock_audit(
                "ProbabilityClosure.CausalSCM",
                lines_miss,
                is_l1=False,
                is_root=False,
                expected=frozenset({"ProbabilityClosure.CausalSCM.t1"}),
            )

    def test_9_rejects_live_lean_confounded_rel_scm(self) -> None:
        olean_root = os.environ.get("BECOMING_OLEAN_ROOT")
        extra_path = Path(olean_root) if olean_root else None
        if extra_path is None:
            lake_olean = (
                checker.LEAN_ROOT / ".lake" / "build" / "lib" / "lean" / "ProbabilityClosure" / "CausalCore.olean"
            )
            if not lake_olean.is_file():
                self.skipTest("No compiled ProbabilityClosure.CausalCore.olean available without BECOMING_OLEAN_ROOT")
        snippet = (
            "import ProbabilityClosure.CausalCore\n"
            "open ProbabilityClosure.CausalCore\n"
            "#check @rel_confounding_refutes_obs_closed_cert\n"
            "example : DoHelpsEverywhere relConfoundedModel := by\n"
            "  intro _\n"
            "  exact ⟨rfl, rfl⟩\n"
        )
        with tempfile.TemporaryDirectory(prefix="_fpc2_live_tamper_") as td:
            p = Path(td) / "NegRelSCM.lean"
            p.write_text(snippet, encoding="utf-8")
            proc = checker.run_lean_cmd([str(p)], extra_lean_path=extra_path)
        combined = proc.stdout + "\n" + proc.stderr
        self.assertNotEqual(proc.returncode, 0, "Confounded RelSCM unexpectedly satisfied DoHelpsEverywhere!")
        self.assertIn("rel_confounding_refutes_obs_closed_cert", combined)
        for bad_err in ("unknown identifier", "unknown constant", "bad import", "object file"):
            self.assertNotIn(bad_err, combined)


if __name__ == "__main__":
    unittest.main()
