#!/usr/bin/env python3
"""Negative tamper & anti-drift contract tests for `CharacterPolymorphism` (`-O`-safe, zero bare `assert`)."""
from __future__ import annotations

import copy
import json
from pathlib import Path
import re
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import check_character_polymorphism as checker  # noqa: E402


class CharacterPolymorphismTamperTests(unittest.TestCase):
    def setUp(self) -> None:
        self.core_path = HERE / "CharacterPolymorphism" / "Core.lean"
        self.info_path = HERE / "CharacterPolymorphism" / "InformationBounds.lean"
        self.root_path = HERE / "CharacterPolymorphism.lean"
        self.core_src = self.core_path.read_text(encoding="utf-8")
        self.info_src = self.info_path.read_text(encoding="utf-8")
        self.root_src = self.root_path.read_text(encoding="utf-8")

    def test_01_rejects_sorry(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "TamperSorry.lean"
            p.write_text(self.core_src + "\ntheorem bad_sorry : True := sorry\n", encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_02_rejects_custom_axiom(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "TamperAxiom.lean"
            p.write_text(self.core_src + "\naxiom bad_custom_ax : False\n", encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_03_rejects_native_decide(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "TamperNativeDecide.lean"
            p.write_text(
                self.core_src + "\ntheorem bad_nd : (1 : Nat) = 1 := by native_decide\n",
                encoding="utf-8",
            )
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_04_rejects_mathlib_import_in_core(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "TamperMathlibCore.lean"
            p.write_text("import Mathlib.Data.Nat.Basic\n" + self.core_src, encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

            p2 = Path(td) / "TamperOpSpaceCore.lean"
            p2.write_text("import OperationalSpace.RelativeEntropyDPI\n" + self.core_src, encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p2, checker.CORE_FORBIDDEN_IMPORTS)

    def test_05_rejects_unused_underscore_premise_gate2(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "TamperGate2.lean"
            p.write_text(
                self.core_src + "\ntheorem bad_unused_premise (_hUnused : True) : True := trivial\n",
                encoding="utf-8",
            )
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_06_rejects_hollow_firewall2_gate3a(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "TamperGate3aPrim.lean"
            p.write_text(
                self.core_src + "\ntheorem bad_firewall_not_entails (n : Nat) : n = n := rfl\n",
                encoding="utf-8",
            )
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

            p2 = Path(td) / "TamperGate3aTrue.lean"
            p2.write_text(
                self.core_src
                + "\ntheorem bad_firewall_true (d : CharacterPolymorphism.Core.LexicalEncodingDynamics Bool Bool Bool) : True := trivial\n",
                encoding="utf-8",
            )
            with self.assertRaises(RuntimeError):
                checker.scan_source(p2, checker.CORE_FORBIDDEN_IMPORTS)

    def test_07_rejects_bare_tuple_conjunction_gate3b(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "TamperGate3b.lean"
            p.write_text(
                self.core_src
                + "\ntheorem bad_master_tuple : True ∧ True ∧ True ∧ True := ⟨trivial, trivial, trivial, trivial⟩\n",
                encoding="utf-8",
            )
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_08_rejects_broken_sha256_receipt(self) -> None:
        fake_modules = [
            {"module": spec["module"], "sha256": "0" * 64}
            for spec in checker.MODULE_SPECS
        ]
        source_paths = {spec["module"]: spec["rel_path"] for spec in checker.MODULE_SPECS}
        good_sha = {spec["module"]: "0" * 64 for spec in checker.MODULE_SPECS}
        base_receipt = {
            "package": "CharacterPolymorphism",
            "bridge_module": "CharacterPolymorphism",
            "status": "passed",
            "toolchain": checker.TOOLCHAIN,
            "tampers_checked": True,
            "scope": checker.SCOPE,
            "source_paths": source_paths,
            "source_sha256": good_sha,
            "modules": fake_modules,
        }
        # Valid copy passes verify_receipt_matches
        checker.verify_receipt_matches(base_receipt, fake_modules, source_paths, good_sha)

        # Broken SHA-256 fails
        broken_sha_receipt = copy.deepcopy(base_receipt)
        broken_sha_receipt["source_sha256"]["CharacterPolymorphism.Core"] = "f" * 64
        with self.assertRaises(RuntimeError):
            checker.verify_receipt_matches(broken_sha_receipt, fake_modules, source_paths, good_sha)

        # Tampers not checked fails
        untampered_receipt = copy.deepcopy(base_receipt)
        untampered_receipt["tampers_checked"] = False
        with self.assertRaises(RuntimeError):
            checker.verify_receipt_matches(untampered_receipt, fake_modules, source_paths, good_sha)

        # Missing Gate 4 limitation scope fails
        weak_scope_receipt = copy.deepcopy(base_receipt)
        weak_scope_receipt["scope"] = "L1-L3-constructive (short)"
        with self.assertRaises(RuntimeError):
            checker.verify_receipt_matches(weak_scope_receipt, fake_modules, source_paths, good_sha)

    def test_09_rejects_local_path_leak_and_unclosed_comment(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "TamperPath.lean"
            leak = "-- path: " + checker.LOCAL_PATH_NEEDLE + "example/file.lean\n"
            p1.write_text(leak + self.core_src, encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p1, checker.CORE_FORBIDDEN_IMPORTS)

            p2 = Path(td) / "TamperComment.lean"
            p2.write_text(self.core_src + "\n/- unclosed block comment\n", encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p2, checker.CORE_FORBIDDEN_IMPORTS)

    def test_10_rejects_market_word_declaration(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "TamperMarket.lean"
            p.write_text(self.core_src + "\ntheorem bad_budget_theorem : True := trivial\n", encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_11_semantic_lean_tamper_rejected_by_kernel(self) -> None:
        target = "(hk : 2 ≤ k) (hOp : 0 < opCost) :"
        replacement = "(hk : 1 ≤ k) (hOp : 0 < opCost) :"
        self.assertIn(target, self.core_src, "Semantic tamper anchor missing from Core.lean")
        mutated = self.core_src.replace(target, replacement, 1)
        with tempfile.TemporaryDirectory(prefix="_cp1_tamper_", dir=str(HERE)) as td:
            mut_file = Path(td) / "CoreTamper.lean"
            mut_file.write_text(mutated, encoding="utf-8")
            res = checker.run_lean_cmd([str(mut_file)])
            combined = res.stdout + "\n" + res.stderr
            self.assertNotEqual(res.returncode, 0, "Weakened compression premise unexpectedly compiled!")
            self.assertRegex(
                combined,
                rf"{re.escape(mut_file.name)}:\d+:\d+:\s*error:",
                f"Expected Lean proof error in {mut_file.name}, got:\n{combined}",
            )

    def test_12_rejects_forbidden_keywords_and_unnamed_instance(self) -> None:
        bad_snippets = [
            "lemma bad_lemma : True := trivial\n",
            "class BadClass (α : Type) where val : α\n",
            "private theorem bad_priv : True := trivial\n",
            "opaque badOpaque : Nat\n",
            "instance : Inhabited Unit := ⟨()⟩\n",
        ]
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            for idx, snippet in enumerate(bad_snippets):
                p = Path(td) / f"TamperKw{idx}.lean"
                p.write_text(self.core_src + "\n" + snippet, encoding="utf-8")
                with self.assertRaises(RuntimeError, msg=f"Snippet unexpectedly accepted: {snippet!r}"):
                    checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)


if __name__ == "__main__":
    unittest.main()
