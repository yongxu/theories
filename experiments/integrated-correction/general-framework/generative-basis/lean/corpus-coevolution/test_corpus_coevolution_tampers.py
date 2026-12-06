#!/usr/bin/env python3
"""Unit tests verifying positive and negative tamper controls for CorpusCoevolution."""

from __future__ import annotations

import json
import pathlib
import sys
import tempfile
import unittest

PKG_DIR = pathlib.Path(__file__).resolve().parent
if str(PKG_DIR) not in sys.path:
    sys.path.insert(0, str(PKG_DIR))

import check_corpus_coevolution as checker  # noqa: E402


class TestCorpusCoevolutionTampers(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.toolchain = checker.read_toolchain()
        cls.lean_bin = checker.find_lean_bin(cls.toolchain)
        cls.base_texts = checker.load_module_texts()

    def test_positive_control(self) -> None:
        reports, counts = checker.compile_and_audit(self.lean_bin, self.base_texts)
        self.assertGreater(counts["theorem"], 0)
        for mod_name, rep in reports.items():
            self.assertEqual(rep["union_axioms"], [], mod_name)

    def _assert_tamper_rejected(self, injection: str) -> None:
        mutated = dict(self.base_texts)
        target = "CorpusCoevolution.Boundaries"
        mutated[target] = mutated[target] + injection
        with self.assertRaises(AssertionError):
            checker.compile_and_audit(self.lean_bin, mutated)

    def test_tamper_broken_proof_rejected(self) -> None:
        self._assert_tamper_rejected("\ntheorem coev_tamper_broken : 1 = 2 := rfl\n")

    def test_tamper_custom_axiom_rejected(self) -> None:
        self._assert_tamper_rejected("\naxiom coev_tamper_axiom : False\n")

    def test_tamper_forbidden_import_rejected(self) -> None:
        mutated = dict(self.base_texts)
        mutated["CorpusCoevolution.Boundaries"] = (
            "import Mathlib.Data.Nat.Basic\n" + mutated["CorpusCoevolution.Boundaries"]
        )
        with self.assertRaises(AssertionError):
            checker.compile_and_audit(self.lean_bin, mutated)

    def test_tamper_propext_rejected(self) -> None:
        self._assert_tamper_rejected(
            "\ntheorem coev_tamper_propext : True = (1 = 1) := propext ⟨fun _ => rfl, fun _ => trivial⟩\n"
        )

    def test_tamper_sorry_rejected(self) -> None:
        self._assert_tamper_rejected("\ntheorem coev_tamper_sorry : False := by sorry\n")

    def test_tamper_market_word_rejected(self) -> None:
        self._assert_tamper_rejected("\ndef coev_tamper_cost : Nat := 1\n")

    def test_tamper_kernel_bridge_broken_proof_rejected(self) -> None:
        mutated = dict(self.base_texts)
        target = "CorpusCoevolution.KernelBridge"
        mutated[target] = mutated[target] + "\ntheorem coev_kb_tamper_broken : 1 = 2 := rfl\n"
        with self.assertRaises(AssertionError):
            checker.compile_and_audit(self.lean_bin, mutated)

    def test_tamper_kernel_bridge_propext_rejected(self) -> None:
        mutated = dict(self.base_texts)
        target = "CorpusCoevolution.KernelBridge"
        mutated[target] = (
            mutated[target]
            + "\ntheorem coev_kb_tamper_propext : True = (1 = 1) := propext ⟨fun _ => rfl, fun _ => trivial⟩\n"
        )
        with self.assertRaises(AssertionError):
            checker.compile_and_audit(self.lean_bin, mutated)

    def test_tamper_receipt_hash_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            bad_receipt = pathlib.Path(tmp) / "bad-receipt.json"
            payload = {
                "status": "passed",
                "tampers_checked": True,
                "zero_axiom_core": True,
                "axioms": [],
                "file_sha256": {"CorpusCoevolution.lean": "0" * 64},
            }
            bad_receipt.write_text(json.dumps(payload), encoding="utf-8")
            with self.assertRaises(AssertionError):
                checker.verify_receipt(bad_receipt)


if __name__ == "__main__":
    unittest.main()
