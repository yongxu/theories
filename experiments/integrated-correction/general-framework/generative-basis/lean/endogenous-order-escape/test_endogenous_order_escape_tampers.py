#!/usr/bin/env python3
"""Negative tamper tests for `check_endogenous_order_escape.py` (`-B -O`-safe, zero bare `assert`)."""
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

import check_endogenous_order_escape as checker  # noqa: E402


class TestEndogenousOrderEscapeTampers(unittest.TestCase):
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

    def test_03_rejects_classical_funext_by_cases_private_and_lemma_in_l1(self) -> None:
        cases = [
            ("theorem bad_funext : True := by funext\n", r"funext"),
            ("theorem bad_cases : True := by by_cases h : True\n", r"by_cases"),
            ("theorem bad_classical : True := Classical.em True |>.elim (fun _ => trivial) (fun _ => trivial)\n", r"Classical"),
            ("private theorem bad_priv : True := trivial\n", r"private"),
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
        self.assertFalse(checker.is_compiler_helper("EndogenousOrderEscape.sneaky", "theorem", False, False))
        self.assertFalse(checker.is_compiler_helper("EndogenousOrderEscape.BareState.mk.injEq", "theorem", True, True))
        self.assertFalse(checker.is_compiler_helper("EndogenousOrderEscape.foo._proof_1", "theorem", True, False))
        self.assertTrue(checker.is_compiler_helper("EndogenousOrderEscape.BareState.mk.injEq", "theorem", False, True))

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
                RuntimeError, r"Expected theorems missing.*induced_dyn_order_iff_veto_guarded"
            ):
                checker.compile_and_audit_module(
                    p,
                    "MissingThm",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset({"propext"}),
                    forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"onlyOne", "induced_dyn_order_iff_veto_guarded"}),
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

    def test_13_rejects_crux2_submodule_tampers_and_verifies_module_specs(self) -> None:
        mods = {spec["mod"] for spec in checker.MODULE_SPECS}
        for req_mod in (
            "EndogenousOrderEscape.AntiScalingReversal",
            "EndogenousOrderEscape.AntiGoodhartWisdom",
            "EndogenousOrderEscape.SafeRaceTransition",
            "EndogenousOrderEscape.CruxDeepClosureBridge",
            "EndogenousOrderEscape",
        ):
            self.assertIn(req_mod, mods)
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            cases = [
                ("AntiScalingTamper.lean", "import Mathlib.Data.Nat.Basic\ntheorem asr_tamper : True := trivial\n", r"Forbidden import"),
                ("AntiGoodhartTamper.lean", "theorem agw_tamper : True := by sorry\n", r"Forbidden token.*sorry"),
                ("SafeRaceTamper.lean", "theorem srt_tamper : True := by native_decide\n", r"Forbidden token.*native_decide"),
                ("CruxBridgeTamper.lean", "private theorem cdb_tamper : True := trivial\n", r"Forbidden token.*private"),
            ]
            for fname, src, pat in cases:
                p = Path(td) / fname
                p.write_text(src, encoding="utf-8")
                with self.assertRaisesRegex(RuntimeError, pat):
                    checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0",
        "Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2",
    )
    def test_14_rejects_missing_crux2_expected_theorem(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "MissingCrux2Thm.lean"
            p.write_text("theorem asr_dummy : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(
                RuntimeError, r"Expected theorems missing.*asr_scaling_limit_drops_separable_oneWay"
            ):
                checker.compile_and_audit_module(
                    p,
                    "MissingCrux2Thm",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset({"propext"}),
                    forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"asr_dummy", "asr_scaling_limit_drops_separable_oneWay"}),
                )

    def test_15_rejects_dmf1_submodule_tampers_and_verifies_module_specs(self) -> None:
        mods = {spec["mod"] for spec in checker.MODULE_SPECS}
        for req_mod in (
            "EndogenousOrderEscape.DeNovoVetoAndNucleation",
            "EndogenousOrderEscape.OpenMirrorGovernanceMechanics",
        ):
            self.assertIn(req_mod, mods)
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            cases = [
                ("DeNovoTamper.lean", "import Mathlib.Data.Fin.Basic\ntheorem dnv_tamper : True := trivial\n", r"Forbidden import"),
                ("NucleationFunext.lean", "theorem nuc_tamper : True := by funext\n", r"Forbidden token.*funext"),
                ("OpenMirrorTamper.lean", "theorem omg_tamper : True := by sorry\n", r"Forbidden token.*sorry"),
                ("OpenMirrorClassical.lean", "theorem omg_cls : True := by by_cases h : True\n", r"Forbidden token.*by_cases"),
            ]
            for fname, src, pat in cases:
                p = Path(td) / fname
                p.write_text(src, encoding="utf-8")
                with self.assertRaisesRegex(RuntimeError, pat):
                    checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0",
        "Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2",
    )
    def test_16_rejects_missing_dmf1_expected_theorems(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "MissingDnvThm.lean"
            p1.write_text("theorem dnv_dummy : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(
                RuntimeError, r"Expected theorems missing.*deNovo_viability_coordinate_identification"
            ):
                checker.compile_and_audit_module(
                    p1,
                    "MissingDnvThm",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset({"propext"}),
                    forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"dnv_dummy", "deNovo_viability_coordinate_identification"}),
                )

            p2 = Path(td) / "MissingOmgThm.lean"
            p2.write_text("theorem omg_dummy : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(
                RuntimeError, r"Expected theorems missing.*tiered_scoped_mirror_enables_repair_and_blocks_capture"
            ):
                checker.compile_and_audit_module(
                    p2,
                    "MissingOmgThm",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset({"propext"}),
                    forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"omg_dummy", "tiered_scoped_mirror_enables_repair_and_blocks_capture"}),
                )

    def test_17_rejects_ieo1_submodule_tampers_and_verifies_module_specs(self) -> None:
        mods = {spec["mod"] for spec in checker.MODULE_SPECS}
        for req_mod in (
            "EndogenousOrderEscape.IterativeStructureIdentification",
            "EndogenousOrderEscape.SelfIteratingOrderMembraneLoop",
        ):
            self.assertIn(req_mod, mods)
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            cases = [
                ("IsiTamperImport.lean", "import Mathlib.Data.Nat.Basic\ntheorem isi_tamper : True := trivial\n", r"Forbidden import"),
                ("IsiTamperLemma.lean", "lemma isi_bad : True := trivial\n", r"Forbidden token.*lemma"),
                ("SiomTamperSorry.lean", "theorem siom_tamper : True := by sorry\n", r"Forbidden token.*sorry"),
                ("SiomTamperFunext.lean", "theorem siom_fn : True := by funext\n", r"Forbidden token.*funext"),
            ]
            for fname, src, pat in cases:
                p = Path(td) / fname
                p.write_text(src, encoding="utf-8")
                with self.assertRaisesRegex(RuntimeError, pat):
                    checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_18_rejects_ieo1_anti_drift_and_home_path_tampers(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "SiomHomeLeak.lean"
            needle = "/" + "Users" + "/someone/ieo_secret\n"
            p.write_text(f"-- {needle}theorem siom_ok : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Absolute home path"):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

        bad_isi_unused = [("bad/BadIsi.lean", "theorem isi_unused (_hFake : Nat) : True := trivial\n")]
        with self.assertRaisesRegex(RuntimeError, r"Gate 2"):
            checker.check_anti_drift_on_package(bad_isi_unused, enforce_expected=False)

        bad_siom_fw = [
            (
                "bad/BadSiomFW.lean",
                "theorem siom_bad_not_entails : ¬ (∀ (d : Nat) (b : Bool), (0 < d) → (b = true)) := sorry\n",
            )
        ]
        with self.assertRaisesRegex(RuntimeError, r"Gate 3a"):
            checker.check_anti_drift_on_package(bad_siom_fw, enforce_expected=False)

        bad_siom_tuple = [
            ("bad/BadSiomTuple.lean", "theorem siom_bloated : True ∧ True ∧ True ∧ True := ⟨trivial, trivial, trivial, trivial⟩\n")
        ]
        with self.assertRaisesRegex(RuntimeError, r"Gate 3b"):
            checker.check_anti_drift_on_package(bad_siom_tuple, enforce_expected=False)

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0",
        "Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2",
    )
    def test_19_rejects_missing_isi_expected_theorems(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "MissingIsiThm.lean"
            p.write_text("theorem isi_dummy : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(
                RuntimeError, r"Expected theorems missing.*isi_pair_probe_recovers_entangled_pair"
            ):
                checker.compile_and_audit_module(
                    p,
                    "MissingIsiThm",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset({"propext"}),
                    forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"isi_dummy", "isi_pair_probe_recovers_entangled_pair"}),
                )

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0",
        "Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2",
    )
    def test_20_rejects_missing_siom_expected_theorems(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "MissingSiomThm.lean"
            p.write_text("theorem siom_dummy : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(
                RuntimeError,
                r"Expected theorems missing.*siom_de_novo_feedback_loop_bootstraps_wide_order_and_membrane",
            ):
                checker.compile_and_audit_module(
                    p,
                    "MissingSiomThm",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset({"propext"}),
                    forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({
                        "siom_dummy",
                        "siom_de_novo_feedback_loop_bootstraps_wide_order_and_membrane",
                    }),
                )


if __name__ == "__main__":
    unittest.main()
