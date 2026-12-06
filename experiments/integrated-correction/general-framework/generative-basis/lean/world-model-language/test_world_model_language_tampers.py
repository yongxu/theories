#!/usr/bin/env python3
"""Unit tests verifying positive and negative tamper controls for WorldModelLanguage."""

from __future__ import annotations

import pathlib
import sys
import unittest

PKG_DIR = pathlib.Path(__file__).resolve().parent
if str(PKG_DIR) not in sys.path:
    sys.path.insert(0, str(PKG_DIR))

import check_world_model_language as checker  # noqa: E402


class TestWorldModelLanguageTampers(unittest.TestCase):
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
        target = "WorldModelLanguage.LanguageToLearning"
        mutated[target] = mutated[target] + injection
        with self.assertRaises(AssertionError):
            checker.compile_and_audit(self.lean_bin, mutated)

    def test_tamper_broken_proof_rejected(self) -> None:
        self._assert_tamper_rejected("\ntheorem wml_tamper_broken : 1 = 2 := rfl\n")

    def test_tamper_custom_axiom_rejected(self) -> None:
        self._assert_tamper_rejected("\naxiom wml_tamper_axiom : False\n")

    def test_tamper_path_leak_rejected(self) -> None:
        self._assert_tamper_rejected("\n-- " + "/" + "Users/fake/leak\n")

    def test_tamper_propext_rejected(self) -> None:
        self._assert_tamper_rejected(
            "\ntheorem wml_tamper_propext : True = (1 = 1) := propext ⟨fun _ => rfl, fun _ => trivial⟩\n"
        )

    def test_tamper_sorry_rejected(self) -> None:
        self._assert_tamper_rejected("\ntheorem wml_tamper_sorry : False := by sorry\n")

    def test_tamper_colanguage_broken_proof_rejected(self) -> None:
        mutated = dict(self.base_texts)
        target = "WorldModelLanguage.CoLanguage"
        mutated[target] = mutated[target] + "\ntheorem wml_colang_tamper_broken : 1 = 2 := rfl\n"
        with self.assertRaises(AssertionError):
            checker.compile_and_audit(self.lean_bin, mutated)

    def test_tamper_nonlinear_broken_proof_rejected(self) -> None:
        mutated = dict(self.base_texts)
        target = "WorldModelLanguage.NonlinearDecomposition"
        mutated[target] = mutated[target] + "\ntheorem wml_nonlinear_tamper_broken : 1 = 2 := rfl\n"
        with self.assertRaises(AssertionError):
            checker.compile_and_audit(self.lean_bin, mutated)

    def test_tamper_minimax_broken_proof_rejected(self) -> None:
        mutated = dict(self.base_texts)
        target = "WorldModelLanguage.CompressionSlackMinimax"
        mutated[target] = mutated[target] + "\ntheorem wml_minimax_tamper_broken : 1 = 2 := rfl\n"
        with self.assertRaises(AssertionError):
            checker.compile_and_audit(self.lean_bin, mutated)

    def test_tamper_kernel_folding_broken_proof_rejected(self) -> None:
        mutated = dict(self.base_texts)
        target = "WorldModelLanguage.KernelFolding"
        mutated[target] = mutated[target] + "\ntheorem wml_folding_tamper_broken : 1 = 2 := rfl\n"
        with self.assertRaises(AssertionError):
            checker.compile_and_audit(self.lean_bin, mutated)

    def test_tamper_performative_broken_proof_rejected(self) -> None:
        mutated = dict(self.base_texts)
        target = "WorldModelLanguage.PerformativeCoadaptation"
        mutated[target] = mutated[target] + "\ntheorem wml_performative_tamper_broken : 1 = 2 := rfl\n"
        with self.assertRaises(AssertionError):
            checker.compile_and_audit(self.lean_bin, mutated)

    def test_tamper_attention_icl_broken_proof_rejected(self) -> None:
        mutated = dict(self.base_texts)
        target = "WorldModelLanguage.AttentionRoutingICL"
        mutated[target] = mutated[target] + "\ntheorem wml_attention_icl_tamper_broken : 1 = 2 := rfl\n"
        with self.assertRaises(AssertionError):
            checker.compile_and_audit(self.lean_bin, mutated)

    def test_tamper_signaling_broken_proof_rejected(self) -> None:
        mutated = dict(self.base_texts)
        target = "WorldModelLanguage.IncentiveGroundedSignaling"
        mutated[target] = mutated[target] + "\ntheorem wml_signaling_tamper_broken : 1 = 2 := rfl\n"
        with self.assertRaises(AssertionError):
            checker.compile_and_audit(self.lean_bin, mutated)


if __name__ == "__main__":
    unittest.main()
