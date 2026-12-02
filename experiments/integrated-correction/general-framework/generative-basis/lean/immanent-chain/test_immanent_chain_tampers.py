#!/usr/bin/env python3
"""Negative tamper tests for hardened `check_immanent_chain.py` (`-O`-safe)."""
from __future__ import annotations

from pathlib import Path
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check_immanent_chain as chk  # noqa: E402


class TestImmanentChainTampers(unittest.TestCase):
    def _tmp(self, content: str) -> Path:
        tf = tempfile.NamedTemporaryFile("w", suffix=".lean", dir=str(HERE), encoding="utf-8", delete=False)
        tf.write(content)
        tf.close()
        return Path(tf.name)

    def test_01_sorry_rejected(self) -> None:
        p = self._tmp("theorem bad : True := by sorry\n")
        try:
            with self.assertRaises(RuntimeError):
                chk.scan_source(p)
        finally:
            p.unlink(missing_ok=True)

    def test_02_private_axiom_and_comment_bypass_rejected(self) -> None:
        p = self._tmp("-- /-\nprivate axiom sneaky : False\n-- -/\n")
        try:
            with self.assertRaises(RuntimeError):
                chk.scan_source(p)
        finally:
            p.unlink(missing_ok=True)

    def test_03_import_all_and_public_import_rejected(self) -> None:
        p = self._tmp("public import all QuantumOperatorLayer\n")
        try:
            with self.assertRaises(RuntimeError):
                chk.scan_source(p)
        finally:
            p.unlink(missing_ok=True)

    def test_04_native_decide_rejected(self) -> None:
        p = self._tmp("theorem bad : 1 = 1 := by native_decide\n")
        try:
            with self.assertRaises(RuntimeError):
                chk.scan_source(p)
        finally:
            p.unlink(missing_ok=True)

    def test_05_unreferenced_root_and_namespaced_def_propext_leak_caught(self) -> None:
        p = self._tmp(
            "def sneaky_root_leak : True = True := propext Iff.rfl\n"
            "namespace Tst\n"
            "theorem ok_thm : True := trivial\n"
            "end Tst\n"
        )
        try:
            with self.assertRaises(RuntimeError):
                chk.compile_and_audit_module(p, "TamperTestMod", frozenset(), frozenset({"propext"}), {"Tst.ok_thm"})
        finally:
            p.unlink(missing_ok=True)

    def test_06_multiline_import_and_spaced_extern_rejected(self) -> None:
        p1 = self._tmp("public\nimport\n  all\n  QuantumOperatorLayer\n")
        p2 = self._tmp('@[ extern "c_fn" ] def bad : Nat := 0\n')
        p3 = self._tmp('@[inline, implemented_by Nat.succ] def bad2 (n : Nat) : Nat := n\n')
        try:
            for p in (p1, p2, p3):
                with self.assertRaises(RuntimeError):
                    chk.scan_source(p)
        finally:
            for p in (p1, p2, p3):
                p.unlink(missing_ok=True)

    def test_07_authored_helper_suffix_and_proof_spoof_rejected(self) -> None:
        # Both suffix spoofing (`fake.injEq`) and `.proof_` spoofing (`fake.proof_1`) on source-ranged
        # declarations without an inductive parent MUST be classified as authored and rejected under `[]`.
        self.assertFalse(chk.is_compiler_helper("Tst.fake.proof_1", "theorem", True, False))
        self.assertFalse(chk.is_compiler_helper("Tst.fake._aux", "theorem", True, False))
        self.assertFalse(chk.is_compiler_helper("Tst.fake.match_1", "theorem", True, False))
        p1 = self._tmp(
            "namespace Tst\n"
            "theorem ok_thm : True := trivial\n"
            "theorem fake.injEq : True = True := propext Iff.rfl\n"
            "end Tst\n"
        )
        p2 = self._tmp(
            "namespace Tst\n"
            "theorem ok_thm : True := trivial\n"
            "theorem fake.proof_1 : True = True := propext Iff.rfl\n"
            "end Tst\n"
        )
        try:
            with self.assertRaises(RuntimeError):
                chk.compile_and_audit_module(p1, "TamperSpoofInjMod", frozenset(), frozenset({"propext"}), {"Tst.ok_thm"})
            with self.assertRaises(RuntimeError):
                chk.compile_and_audit_module(p2, "TamperSpoofProofMod", frozenset(), frozenset({"propext"}), {"Tst.ok_thm"})
        finally:
            p1.unlink(missing_ok=True)
            p2.unlink(missing_ok=True)


if __name__ == "__main__":
    unittest.main(verbosity=2)
