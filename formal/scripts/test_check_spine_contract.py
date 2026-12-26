#!/usr/bin/env python3
"""Unit tests for `formal/scripts/check_spine_contract.py`."""
from __future__ import annotations

from pathlib import Path
import sys
import unittest

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import check_spine_contract as csc  # noqa: E402

REPO_ROOT = SCRIPTS_DIR.parents[1]


class TestCheckSpineContract(unittest.TestCase):
    def setUp(self) -> None:
        self.contract_path = REPO_ROOT / csc.CONTRACT_REL
        self.spine_path = REPO_ROOT / csc.SPINE_REL
        self.real_text = self.contract_path.read_text(encoding="utf-8")

    def test_real_contract_passes(self) -> None:
        errors = csc.check_repo(REPO_ROOT)
        self.assertEqual(errors, [], f"expected zero errors on real contract, got: {errors}")
        self.assertEqual(csc.main(["--root", str(REPO_ROOT), "--quiet"]), 0)
        self.assertGreaterEqual(len(csc.PINNED_MANIFEST["declarations"]), 13)

    def test_injected_sorry_fails(self) -> None:
        tampered = self.real_text.replace(
            "@Dao.Alignment.Spine.lockInDichotomyOnSpine",
            "sorry",
            1,
        )
        errors = csc.check_contract_text(tampered, spine_path=self.spine_path)
        self.assertTrue(
            any("forbidden token 'sorry'" in e for e in errors),
            f"expected forbidden sorry diagnostic, got: {errors}",
        )

    def test_injected_admit_and_native_decide_fail(self) -> None:
        for tok in ("admit", "native_decide", "unsafe"):
            tampered = self.real_text.replace(
                "@Dao.Alignment.Spine.lockInDichotomyOnSpine",
                tok,
                1,
            )
            errors = csc.check_contract_text(tampered, spine_path=self.spine_path)
            self.assertTrue(
                any(f"forbidden token '{tok}'" in e for e in errors),
                f"expected forbidden {tok} diagnostic, got: {errors}",
            )

    def test_injected_axiom_fails(self) -> None:
        tampered = self.real_text + "\naxiom injectedFakeAxiom : False\n"
        errors = csc.check_contract_text(tampered, spine_path=self.spine_path)
        self.assertTrue(
            any("forbidden token 'axiom'" in e for e in errors),
            f"expected forbidden axiom diagnostic, got: {errors}",
        )

    def test_weakened_signature_fails(self) -> None:
        # Quietly weaken `↔` to `→` in lockInDichotomyOnSpine
        old_fragment = "((∃ T, Locked p (compoundingTraj p defectSched s₀ T)) ↔ p.counterStep < p.reinvest)"
        self.assertIn(old_fragment, self.real_text)
        weakened = self.real_text.replace(
            old_fragment,
            "((∃ T, Locked p (compoundingTraj p defectSched s₀ T)) → p.counterStep < p.reinvest)",
            1,
        )
        errors = csc.check_contract_text(weakened, spine_path=self.spine_path)
        self.assertTrue(
            any("signature drift on 'challenge_lockInDichotomyOnSpine'" in e for e in errors),
            f"expected signature drift diagnostic, got: {errors}",
        )
        self.assertTrue(
            any("contract file SHA-256 drift" in e for e in errors),
            f"expected file SHA-256 drift diagnostic, got: {errors}",
        )

    def test_missing_binding_fails(self) -> None:
        # Delete the challenge_lockInDichotomyOnSpine theorem block
        target_block = (
            "theorem challenge_lockInDichotomyOnSpine :\n"
            "    ∀ (p : CompoundingParams) (defectSched : Nat → Bool) (s₀ : CompoundingState),\n"
            "      ¬ Locked p s₀ → Wins s₀ →\n"
            "      ((∃ T, Locked p (compoundingTraj p defectSched s₀ T)) ↔ p.counterStep < p.reinvest) :=\n"
            "  @Dao.Alignment.Spine.lockInDichotomyOnSpine\n"
        )
        self.assertIn(target_block, self.real_text)
        dropped = self.real_text.replace(target_block, "", 1)
        errors = csc.check_contract_text(dropped, spine_path=self.spine_path)
        self.assertTrue(
            any("missing pinned challenge binding 'challenge_lockInDichotomyOnSpine'" in e for e in errors),
            f"expected missing binding diagnostic, got: {errors}",
        )

    def test_wrong_target_or_tactic_body_fails(self) -> None:
        wrong_target = self.real_text.replace(
            "@Dao.Alignment.Spine.lockInDichotomyOnSpine",
            "@Dao.Alignment.Spine.releaseWindowVsObservationLag",
            1,
        )
        errors = csc.check_contract_text(wrong_target, spine_path=self.spine_path)
        self.assertTrue(
            any("binds '@Dao.Alignment.Spine.releaseWindowVsObservationLag'" in e for e in errors),
            f"expected wrong target diagnostic, got: {errors}",
        )

        tactic_body = self.real_text.replace(
            "@Dao.Alignment.Spine.lockInDichotomyOnSpine",
            "by exact @Dao.Alignment.Spine.lockInDichotomyOnSpine",
            1,
        )
        errors2 = csc.check_contract_text(tactic_body, spine_path=self.spine_path)
        self.assertTrue(
            any("body must be exact '@Dao.Alignment.Spine.lockInDichotomyOnSpine'" in e for e in errors2),
            f"expected tactic body rejection, got: {errors2}",
        )

    def test_pre_colon_binder_rejected(self) -> None:
        shifted = self.real_text.replace(
            "theorem challenge_lockInDichotomyOnSpine :",
            "theorem challenge_lockInDichotomyOnSpine (h : False) :",
            1,
        )
        errors = csc.check_contract_text(shifted, spine_path=self.spine_path)
        self.assertTrue(
            any("no pre-colon binders" in e for e in errors),
            f"expected pre-colon binder rejection, got: {errors}",
        )

    def test_forbidden_imports_rejected(self) -> None:
        for bad_imp in ("import Mathlib.Data.Nat.Basic", "import Lean"):
            tampered = bad_imp + "\n" + self.real_text
            errors = csc.check_contract_text(tampered, spine_path=self.spine_path)
            self.assertTrue(
                any("forbidden import" in e for e in errors),
                f"expected forbidden import diagnostic for {bad_imp!r}, got: {errors}",
            )

    def test_disallowed_helper_def_rejected(self) -> None:
        tampered = self.real_text.replace(
            "end Dao.Test.SpineChallengeContract",
            "def helperBypass : Nat := 0\n\nend Dao.Test.SpineChallengeContract",
            1,
        )
        errors = csc.check_contract_text(tampered, spine_path=self.spine_path)
        self.assertTrue(
            any("disallowed declaration keyword 'def'" in e for e in errors),
            f"expected disallowed def diagnostic, got: {errors}",
        )

    def test_disallowed_set_option_and_indented_decl_rejected(self) -> None:
        bad_opt = self.real_text.replace(
            "set_option autoImplicit false",
            "set_option autoImplicit false\nset_option debug.skipKernelTC true",
            1,
        )
        errors = csc.check_contract_text(bad_opt, spine_path=self.spine_path)
        self.assertTrue(
            any("disallowed set_option 'set_option debug.skipKernelTC true'" in e for e in errors),
            f"expected disallowed set_option diagnostic, got: {errors}",
        )

        indented = self.real_text.replace(
            "universe u v w x y z",
            "universe u v w x y z\n  theorem sneaky : True := trivial",
            1,
        )
        errors2 = csc.check_contract_text(indented, spine_path=self.spine_path)
        self.assertTrue(
            any("<indented:theorem>" in e for e in errors2),
            f"expected indented theorem rejection, got: {errors2}",
        )

    def test_comment_scrubbing_avoids_token_false_positive_but_catches_file_drift(self) -> None:
        tampered = self.real_text + "\n-- harmless note mentioning sorry and axiom in a comment\n"
        errors = csc.check_contract_text(tampered, spine_path=self.spine_path)
        self.assertFalse(
            any("forbidden token" in e for e in errors),
            f"comment text should not trigger forbidden token error: {errors}",
        )
        self.assertTrue(
            any("contract file SHA-256 drift" in e for e in errors),
            f"unpinned comment edit must still trigger file SHA-256 drift: {errors}",
        )


if __name__ == "__main__":
    unittest.main()
