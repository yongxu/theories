#!/usr/bin/env python3
"""Negative tamper tests for `check_language_emergence_grounding.py` (`-B -O`-safe, zero bare `assert`)."""
from __future__ import annotations

import os
from pathlib import Path
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import check_language_emergence_grounding as checker  # noqa: E402


class TestLanguageEmergenceGroundingTampers(unittest.TestCase):
    def test_01_rejects_sorry_and_admit_tokens(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "BadSorry.lean"
            p1.write_text("theorem t : True := by sorry\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*sorry"):
                checker.scan_source(p1, checker.CORE_FORBIDDEN_IMPORTS)

            p2 = Path(td) / "BadAdmit.lean"
            p2.write_text("theorem t : True := by admit\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*admit"):
                checker.scan_source(p2, checker.CORE_FORBIDDEN_IMPORTS)

    def test_02_rejects_axiom_and_native_decide(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "BadAxiom.lean"
            p1.write_text("axiom cheat : False\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*axiom"):
                checker.scan_source(p1, checker.CORE_FORBIDDEN_IMPORTS)

            p2 = Path(td) / "BadNative.lean"
            p2.write_text("theorem t : 1 + 1 = 2 := by native_decide\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*native_decide"):
                checker.scan_source(p2, checker.CORE_FORBIDDEN_IMPORTS)

    def test_03_rejects_classical_funext_by_cases_and_lemma_in_l1(self) -> None:
        cases = [
            ("theorem bad_funext : True := by funext\n", r"funext"),
            ("theorem bad_cases : True := by by_cases h : True\n", r"by_cases"),
            ("theorem bad_classical : True := Classical.em True |>.elim (fun _ => trivial) (fun _ => trivial)\n", r"Classical"),
            ("lemma bad_lemma : True := trivial\n", r"lemma"),
        ]
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            for idx, (src, pat) in enumerate(cases):
                p = Path(td) / f"L1Disallowed{idx}.lean"
                p.write_text(src, encoding="utf-8")
                with self.assertRaisesRegex(RuntimeError, pat):
                    checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_04_rejects_forbidden_imports_in_l1(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            cases = [
                ("BadMathlib.lean", "import\n  Mathlib.Data.Real.Basic\n", r"Forbidden import 'Mathlib\.Data\.Real\.Basic'"),
                ("BadUniversal.lean", "import UniversalKernel.Base\n", r"Forbidden import 'UniversalKernel\.Base'"),
                ("BadOpSpace.lean", "import OperationalSpace.Core\n", r"Forbidden import 'OperationalSpace\.Core'"),
                ("BadLean.lean", "import Lean.Data.Json\n", r"Forbidden import 'Lean\.Data\.Json'"),
            ]
            for fname, src, pat in cases:
                p = Path(td) / fname
                p.write_text(src, encoding="utf-8")
                with self.assertRaisesRegex(RuntimeError, pat):
                    checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_05_rejects_line_comment_masking_block_comment_and_unclosed(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "BadMask.lean"
            p1.write_text("-- /-\ntheorem sneaky : False := sorry\n-- -/\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*sorry"):
                checker.scan_source(p1, checker.CORE_FORBIDDEN_IMPORTS)

            p2 = Path(td) / "Unclosed.lean"
            p2.write_text("/- unclosed\ntheorem ok : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Unclosed block comment"):
                checker.scan_source(p2, checker.CORE_FORBIDDEN_IMPORTS)

    def test_06_rejects_home_path_and_anti_drift_gate_tampers(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "HomePath.lean"
            needle = "/" + "Users" + "/someone/secret\n"
            p.write_text(f"-- {needle}theorem ok : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Absolute home path"):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

        bad_fw_bp = [("bad/Bad.lean", "def foo_firewall_helper : Nat := 0\n")]
        with self.assertRaisesRegex(RuntimeError, r"Gate 3c"):
            checker.check_anti_drift_on_package(bad_fw_bp, enforce_expected=False)

        bad_unused = [("bad/Bad.lean", "theorem foo (_hUnused : Nat) : True := trivial\n")]
        with self.assertRaisesRegex(RuntimeError, r"Gate 2"):
            checker.check_anti_drift_on_package(bad_unused, enforce_expected=False)

        bad_fw2 = [
            (
                "bad/BadFW.lean",
                "theorem bad_not_entails : ¬ (∀ (d : Nat) (b : Bool), (0 < d) → (b = true)) := sorry\n",
            )
        ]
        with self.assertRaisesRegex(RuntimeError, r"Gate 3a"):
            checker.check_anti_drift_on_package(bad_fw2, enforce_expected=False)

    def test_07_rejects_gate3b_four_conjunct_tuple_theorem(self) -> None:
        bad_tuple = [
            ("bad/BadTuple.lean", "theorem bloated : True ∧ True ∧ True ∧ True := ⟨trivial, trivial, trivial, trivial⟩\n")
        ]
        with self.assertRaisesRegex(RuntimeError, r"Gate 3b"):
            checker.check_anti_drift_on_package(bad_tuple, enforce_expected=False)

    def test_08_compiler_helper_classification(self) -> None:
        self.assertFalse(checker.is_compiler_helper("LanguageEmergenceGrounding.sneaky", "theorem", False, False))
        self.assertFalse(checker.is_compiler_helper("LanguageEmergenceGrounding.State.mk.injEq", "theorem", True, True))
        self.assertFalse(checker.is_compiler_helper("LanguageEmergenceGrounding.foo._proof_1", "theorem", True, False))
        self.assertTrue(checker.is_compiler_helper("LanguageEmergenceGrounding.State.mk.injEq", "theorem", False, True))

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0",
        "Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2",
    )
    def test_09_rejects_propext_leak_in_l1(self) -> None:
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

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0",
        "Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2",
    )
    def test_10_rejects_quot_sound_leak_in_l1(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "QuotLeak.lean"
            p.write_text(
                "def trivRel : Nat → Nat → Prop := fun _ _ => True\n"
                "theorem qleak : Quot.mk trivRel 0 = Quot.mk trivRel 1 := Quot.sound trivial\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, r"Disallowed axioms \['Quot\.sound'\] on authored theorem qleak"):
                checker.compile_and_audit_module(
                    p,
                    "QuotLeak",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset({"propext"}),
                    forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"qleak"}),
                )

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0",
        "Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2",
    )
    def test_11_rejects_missing_expected_theorem(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "MissingThm.lean"
            p.write_text("theorem onlyOne : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(
                RuntimeError, r"Expected theorems missing.*language_emergence_grounding_unified_witness"
            ):
                checker.compile_and_audit_module(
                    p,
                    "MissingThm",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset({"propext"}),
                    forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"onlyOne", "language_emergence_grounding_unified_witness"}),
                )

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0",
        "Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2",
    )
    def test_12_rejects_transitive_forbidden_import_in_kernel(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            td_path = Path(td)
            helper_lean = td_path / "SneakyImport.lean"
            helper_lean.write_text("import Lean.Data.Position\ntheorem ok : True := trivial\n", encoding="utf-8")
            helper_olean = td_path / "SneakyImport.olean"
            comp = checker.run_lean_cmd(
                ["-DwarningAsError=true", "-o", str(helper_olean), str(helper_lean)],
                extra_lean_paths=[td_path],
            )
            checker.require(comp.returncode == 0, f"Helper compile failed: {comp.stderr}")

            top_lean = td_path / "CleanTop.lean"
            top_lean.write_text("import SneakyImport\ntheorem cleanTop : True := ok\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Transitive kernel import violation 'Lean\.Data\.Position'"):
                checker.compile_and_audit_module(
                    top_lean,
                    "CleanTop",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset({"propext"}),
                    forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"cleanTop"}),
                    staging_dir=td_path,
                )

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0",
        "Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2",
    )
    def test_13_rejects_broken_proof_in_kernel_bridge(self) -> None:
        becoming_olean_dir = checker.resolve_becoming_olean_dir()
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            td_path = Path(td)
            checker.ensure_wml_oleans(td_path, becoming_olean_dir)
            for mod_name, rel_path in (
                (
                    "LanguageEmergenceGrounding.CompositionalBottleneck",
                    "language-emergence-grounding/LanguageEmergenceGrounding/CompositionalBottleneck.lean",
                ),
                (
                    "LanguageEmergenceGrounding.MultiGenCorpusRenewal",
                    "language-emergence-grounding/LanguageEmergenceGrounding/MultiGenCorpusRenewal.lean",
                ),
                (
                    "LanguageEmergenceGrounding.DeterministicGroundingBridge",
                    "language-emergence-grounding/LanguageEmergenceGrounding/DeterministicGroundingBridge.lean",
                ),
            ):
                src = checker.LEAN_ROOT / rel_path
                olean = td_path.joinpath(*mod_name.split(".")).with_suffix(".olean")
                olean.parent.mkdir(parents=True, exist_ok=True)
                comp = checker.run_lean_cmd(
                    ["-DwarningAsError=true", "-o", str(olean), str(src)],
                    extra_lean_paths=[td_path, becoming_olean_dir],
                )
                checker.require(comp.returncode == 0, f"Prereq compile failed for {mod_name}: {comp.stderr}")

            kb_src = (
                checker.LEAN_ROOT
                / "language-emergence-grounding/LanguageEmergenceGrounding/KernelBridge.lean"
            ).read_text(encoding="utf-8")
            tamper_kb = td_path / "KernelBridgeTamper.lean"
            tamper_kb.write_text(
                kb_src + "\ntheorem kb_tamper_broken : 1 = 2 := rfl\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, r"Compile failed"):
                checker.compile_and_audit_module(
                    tamper_kb,
                    "LanguageEmergenceGrounding.KernelBridge",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset({"propext"}),
                    forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"leg_kernel_modal_exact_fold"}),
                    extra_lean_paths=[becoming_olean_dir],
                    staging_dir=td_path,
                )


if __name__ == "__main__":
    unittest.main()
