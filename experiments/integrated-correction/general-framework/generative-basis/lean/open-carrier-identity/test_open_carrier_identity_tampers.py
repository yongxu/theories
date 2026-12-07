#!/usr/bin/env python3
"""Adversarial negative tamper & hygiene test suite for `OpenCarrierIdentity` (`Row OCB1`, `-B -O`-safe)."""
from __future__ import annotations

import ast
import os
from pathlib import Path
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import check_open_carrier_identity as checker  # noqa: E402


class TestOpenCarrierIdentityTampers(unittest.TestCase):
    def setUp(self) -> None:
        self.sml_src = (HERE / "OpenCarrierIdentity" / "SplitMergeLineage.lean").read_text(encoding="utf-8")
        self.ipb_src = (HERE / "OpenCarrierIdentity" / "IdentityPhaseBoundary.lean").read_text(encoding="utf-8")
        self.ocw_src = (HERE / "OpenCarrierIdentity" / "OpenCarrierWidening.lean").read_text(encoding="utf-8")
        self.mts_src = (HERE / "OpenCarrierIdentity" / "MixedTradeoffScale.lean").read_text(encoding="utf-8")
        self.root_src = (HERE / "OpenCarrierIdentity.lean").read_text(encoding="utf-8")

    def test_01_rejects_sorry_and_admit(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "TamperSorry.lean"
            p1.write_text(self.sml_src + "\ntheorem bad_sorry : True := sorry\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*sorry"):
                checker.scan_source(p1, "OpenCarrierIdentity.SplitMergeLineage")

            p2 = Path(td) / "TamperAdmit.lean"
            p2.write_text(self.ocw_src + "\ntheorem bad_admit : True := by admit\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*admit"):
                checker.scan_source(p2, "OpenCarrierIdentity.OpenCarrierWidening")

    def test_02_rejects_axiom_and_native_decide(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "TamperAxiom.lean"
            p1.write_text(self.ipb_src + "\naxiom bad_ax : False\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*axiom"):
                checker.scan_source(p1, "OpenCarrierIdentity.IdentityPhaseBoundary")

            p2 = Path(td) / "TamperNative.lean"
            p2.write_text(self.root_src + "\ntheorem bad_nat : 1 + 1 = 2 := by native_decide\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*native_decide"):
                checker.scan_source(p2, "OpenCarrierIdentity")

    def test_03_rejects_classical_funext_by_cases_lemma_private_unsafe(self) -> None:
        cases = [
            ("\ntheorem bad_funext : True := by funext\n", r"funext"),
            ("\ntheorem bad_cases : True := by by_cases h : True\n", r"by_cases"),
            ("\ntheorem bad_classical : True := Classical.em True |>.elim (fun _ => trivial) (fun _ => trivial)\n", r"Classical"),
            ("\nlemma bad_lemma : True := trivial\n", r"lemma"),
            ("\nprivate theorem bad_priv : True := trivial\n", r"private"),
            ("\nunsafe def bad_uns : Nat := 0\n", r"unsafe"),
            ("\nopaque bad_opq : Nat := 0\n", r"opaque"),
            ("\npartial def bad_part : Nat → Nat | n => bad_part n\n", r"partial"),
        ]
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            for idx, (snippet, pat) in enumerate(cases):
                p = Path(td) / f"TamperL1_{idx}.lean"
                p.write_text(self.sml_src + snippet, encoding="utf-8")
                with self.assertRaisesRegex(RuntimeError, pat):
                    checker.scan_source(p, "OpenCarrierIdentity.SplitMergeLineage")

    def test_04_rejects_mathlib_universal_quantum_and_disallowed_imports(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "TamperMathlib.lean"
            p1.write_text("import\n  Mathlib.Data.Nat.Basic\n" + self.sml_src, encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'Mathlib\.Data\.Nat\.Basic'"):
                checker.scan_source(p1, "OpenCarrierIdentity.SplitMergeLineage")

            p2 = Path(td) / "TamperUniversal.lean"
            p2.write_text("import UniversalKernel.Base\n" + self.ipb_src, encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'UniversalKernel\.Base'"):
                checker.scan_source(p2, "OpenCarrierIdentity.IdentityPhaseBoundary")

            p3 = Path(td) / "TamperQuantum.lean"
            p3.write_text("import QuantumOperatorLayer.Core\n" + self.ocw_src, encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'QuantumOperatorLayer\.Core'"):
                checker.scan_source(p3, "OpenCarrierIdentity.OpenCarrierWidening")

            p4 = Path(td) / "TamperDisallowed.lean"
            p4.write_text("import OpenCarrierEmergence.CarrierDynamics\n" + self.root_src, encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Disallowed import 'OpenCarrierEmergence\.CarrierDynamics'"):
                checker.scan_source(p4, "OpenCarrierIdentity")

    def test_05_rejects_line_comment_masking_and_unclosed_comment(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "TamperMask.lean"
            p1.write_text(self.sml_src + "\n-- /-\ntheorem sneaky : False := sorry\n-- -/\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*sorry"):
                checker.scan_source(p1, "OpenCarrierIdentity.SplitMergeLineage")

            p2 = Path(td) / "TamperUnclosed.lean"
            p2.write_text("/- unclosed\ntheorem ok : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Unclosed block comment"):
                checker.scan_source(p2, "OpenCarrierIdentity.SplitMergeLineage")

    def test_06_rejects_market_words_and_home_path(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "TamperMarket.lean"
            p1.write_text(self.ocw_src + "\ndef totalBudget : Nat := 0\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"MARKET_WORDS"):
                checker.scan_source(p1, "OpenCarrierIdentity.OpenCarrierWidening")

            p2 = Path(td) / "TamperHome.lean"
            needle = "/" + "Users" + "/someone/secret\n"
            p2.write_text(f"-- {needle}" + self.sml_src, encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Absolute home path"):
                checker.scan_source(p2, "OpenCarrierIdentity.SplitMergeLineage")

    def test_07_rejects_gate3c_firewall_and_gate2_underscore_binder(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "TamperFW.lean"
            p1.write_text(self.root_src + "\ntheorem sneaky_firewall_decl : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Gate 3c"):
                checker.scan_source(p1, "OpenCarrierIdentity")

            p2 = Path(td) / "TamperGate2.lean"
            p2.write_text(self.sml_src + "\ntheorem unused_prem (_hUnused : Nat) : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Gate 2"):
                checker.scan_source(p2, "OpenCarrierIdentity.SplitMergeLineage")

        bad_pkg_u = [("bad/Bad.lean", "theorem bad_u (_hUnused : Nat) : True := trivial\n")]
        with self.assertRaisesRegex(RuntimeError, r"Gate 2"):
            checker.check_anti_drift_on_package(bad_pkg_u)

        bad_pkg_fw = [("bad/Bad.lean", "def helper_firewall_node : Nat := 0\n")]
        with self.assertRaisesRegex(RuntimeError, r"Gate 3c"):
            checker.check_anti_drift_on_package(bad_pkg_fw)

    def test_08_rejects_gate3b_tuple_conjunction_and_gate3a_empty_not_entails(self) -> None:
        bad_tuple = [
            ("bad/BadTuple.lean", "theorem bloated : True ∧ True ∧ True ∧ True := ⟨trivial, trivial, trivial, trivial⟩\n")
        ]
        with self.assertRaisesRegex(RuntimeError, r"Gate 3b"):
            checker.check_anti_drift_on_package(bad_tuple)

        bad_fw2 = [
            ("bad/BadFW2.lean", "theorem empty_not_entails (P : Nat → Prop) : (∀ n, P n) → P 0 := fun h => h 0\n")
        ]
        with self.assertRaisesRegex(RuntimeError, r"Gate 3a"):
            checker.check_anti_drift_on_package(bad_fw2)

    def test_09_rejects_bare_assert_python_hygiene(self) -> None:
        bad_py = "def f(x):\n    assert x > 0\n    return x\n"
        tree = ast.parse(bad_py)
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        with self.assertRaisesRegex(RuntimeError, r"Bare assert"):
            checker.require(not asserts, "Bare assert found in sample.py")

    @unittest.skipIf(os.environ.get("EXACT_LEAN") == "0", "EXACT_LEAN=0 static-only mode")
    def test_10_rejects_propext_leak_in_kernel_audit(self) -> None:
        stdlib_dir = checker._lean_stdlib_dir()
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            tmp_dir = Path(td)
            tamper_file = tmp_dir / "PropextLeak.lean"
            tamper_file.write_text(
                "theorem leak : (True ∧ True) = True := propext ⟨fun h => h.1, fun h => ⟨h, h⟩⟩\n",
                encoding="utf-8",
            )
            audit_file = tmp_dir / "PropextAudit.lean"
            audit_file.write_text(
                """import Lean.Elab.Command
import Lean.Util.CollectAxioms
import PropextLeak

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let axs ← liftCoreM <| Lean.collectAxioms `leak
  IO.println (String.intercalate "," (axs.toList.map Name.toString))
""",
                encoding="utf-8",
            )
            c1 = checker.run_lean_direct(
                ["-o", str(tmp_dir / "PropextLeak.olean"), str(tamper_file)],
                [tmp_dir],
                stdlib_dir,
            )
            self.assertEqual(c1.returncode, 0, c1.stdout + c1.stderr)
            c2 = checker.run_lean_direct([str(audit_file)], [tmp_dir], stdlib_dir)
            self.assertEqual(c2.returncode, 0, c2.stdout + c2.stderr)
            axs = [a for a in c2.stdout.strip().split(",") if a]
            self.assertIn("propext", axs)
            with self.assertRaisesRegex(RuntimeError, r"Non-empty axioms.*propext"):
                checker.require(len(axs) == 0, f"Non-empty axioms: {axs}")

    @unittest.skipIf(os.environ.get("EXACT_LEAN") == "0", "EXACT_LEAN=0 static-only mode")
    def test_11_rejects_quot_sound_and_classical_choice_in_kernel_audit(self) -> None:
        stdlib_dir = checker._lean_stdlib_dir()
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            tmp_dir = Path(td)
            tamper_file = tmp_dir / "QuotClassLeak.lean"
            tamper_file.write_text(
                "def trivRel : Nat → Nat → Prop := fun _ _ => True\n"
                "theorem qleak : Quot.mk trivRel 0 = Quot.mk trivRel 1 := Quot.sound trivial\n"
                "theorem cleak : ∀ P : Prop, P ∨ ¬ P := fun P => Classical.em P\n",
                encoding="utf-8",
            )
            audit_file = tmp_dir / "QuotClassAudit.lean"
            audit_file.write_text(
                """import Lean.Elab.Command
import Lean.Util.CollectAxioms
import QuotClassLeak

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let axs1 ← liftCoreM <| Lean.collectAxioms `qleak
  let axs2 ← liftCoreM <| Lean.collectAxioms `cleak
  IO.println ("Q:" ++ String.intercalate "," (axs1.toList.map Name.toString))
  IO.println ("C:" ++ String.intercalate "," (axs2.toList.map Name.toString))
""",
                encoding="utf-8",
            )
            c1 = checker.run_lean_direct(
                ["-o", str(tmp_dir / "QuotClassLeak.olean"), str(tamper_file)],
                [tmp_dir],
                stdlib_dir,
            )
            self.assertEqual(c1.returncode, 0, c1.stdout + c1.stderr)
            c2 = checker.run_lean_direct([str(audit_file)], [tmp_dir], stdlib_dir)
            self.assertEqual(c2.returncode, 0, c2.stdout + c2.stderr)
            lines = {ln.split(":", 1)[0]: ln.split(":", 1)[1].split(",") for ln in c2.stdout.splitlines() if ":" in ln}
            self.assertIn("Quot.sound", lines.get("Q", []))
            self.assertIn("Classical.choice", lines.get("C", []))
            with self.assertRaisesRegex(RuntimeError, r"Non-empty axioms"):
                checker.require(False, f"Non-empty axioms: {lines}")

    def test_12_rejects_stale_receipt_hash_and_verifies_clean_sources(self) -> None:
        self.assertFalse((HERE / "lakefile.toml").exists())
        live_sha = {m: checker.sha256_file(HERE / rel) for m, rel in checker.MODULES}
        fake_sha = {m: "0" * 64 for m, _ in checker.MODULES}
        with self.assertRaisesRegex(RuntimeError, r"source_sha256 mismatch"):
            checker.require(fake_sha == live_sha, "Stale receipt source_sha256 mismatch")
        for mod_name, rel_src in checker.MODULES:
            checker.scan_source(HERE / rel_src, mod_name)

    def test_13_compiler_helper_classification(self) -> None:
        self.assertFalse(checker.is_compiler_helper("OpenCarrierIdentity.sneaky", "theorem", False, False))
        self.assertFalse(checker.is_compiler_helper("OpenCarrierIdentity.CarrierStep.mk.injEq", "theorem", True, True))
        self.assertFalse(checker.is_compiler_helper("OpenCarrierIdentity.foo._proof_1", "theorem", True, False))
        self.assertTrue(checker.is_compiler_helper("OpenCarrierIdentity.CarrierStep.mk.injEq", "theorem", False, True))
        self.assertTrue(checker.is_compiler_helper("OpenCarrierIdentity.CarrierStep.mk", "ctor", True, True))

    def test_14_mixed_tradeoff_scale_rejects_sorry_axiom_and_bad_imports(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "TamperMtsSorry.lean"
            p1.write_text(self.mts_src + "\ntheorem bad_mts_sorry : True := sorry\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*sorry"):
                checker.scan_source(p1, "OpenCarrierIdentity.MixedTradeoffScale")

            p2 = Path(td) / "TamperMtsAxiom.lean"
            p2.write_text(self.mts_src + "\naxiom bad_mts_ax : False\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*axiom"):
                checker.scan_source(p2, "OpenCarrierIdentity.MixedTradeoffScale")

            p3 = Path(td) / "TamperMtsMathlib.lean"
            p3.write_text("import Mathlib.Order.Basic\n" + self.mts_src, encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'Mathlib\.Order\.Basic'"):
                checker.scan_source(p3, "OpenCarrierIdentity.MixedTradeoffScale")

            p4 = Path(td) / "TamperMtsDisallowed.lean"
            p4.write_text("import Becoming.ClosedCapture\n" + self.mts_src, encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Disallowed import 'Becoming\.ClosedCapture'"):
                checker.scan_source(p4, "OpenCarrierIdentity.MixedTradeoffScale")

    def test_15_mixed_tradeoff_scale_rejects_market_words_and_gate3c(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "TamperMtsMarket.lean"
            p1.write_text(self.mts_src + "\ndef totalFeeMargin : Nat := 1\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"MARKET_WORDS"):
                checker.scan_source(p1, "OpenCarrierIdentity.MixedTradeoffScale")

            p2 = Path(td) / "TamperMtsFW.lean"
            p2.write_text(self.mts_src + "\ntheorem mts_firewall_bad : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Gate 3c"):
                checker.scan_source(p2, "OpenCarrierIdentity.MixedTradeoffScale")

    def test_16_mixed_tradeoff_scale_rejects_gate2_and_gate3b_tampers(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "TamperMtsGate2.lean"
            p1.write_text(self.mts_src + "\ntheorem mts_unused (_hUnused : Nat) : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Gate 2"):
                checker.scan_source(p1, "OpenCarrierIdentity.MixedTradeoffScale")

        bad_pkg = [
            ("open-carrier-identity/OpenCarrierIdentity/MixedTradeoffScale.lean",
             self.mts_src + "\ntheorem mts_tuple_bad : True ∧ True ∧ True ∧ True := ⟨trivial, trivial, trivial, trivial⟩\n")
        ]
        with self.assertRaisesRegex(RuntimeError, r"Gate 3b"):
            checker.check_anti_drift_on_package(bad_pkg)

    def test_17_mixed_tradeoff_scale_rejects_missing_expected_theorem_and_dup_primitive(self) -> None:
        lean_files = [
            (f"open-carrier-identity/{rel}", (HERE / rel).read_text(encoding="utf-8"))
            for _, rel in checker.MODULES
        ]
        mutated = [
            (path, src.replace("mixed_parts_incomparable_without_explicit_premise", "renamed_incomp")
             if path.endswith("MixedTradeoffScale.lean") else src)
            for path, src in lean_files
        ]
        with self.assertRaisesRegex(RuntimeError, r"Expected theorems missing"):
            checker.check_anti_drift_on_package(mutated)

        if str(checker.REPO_ROOT) not in sys.path:
            sys.path.insert(0, str(checker.REPO_ROOT))
        from tools.research import living_lenses  # noqa: E402
        for prim, pat in living_lenses.DUP_PATTERNS.items():
            self.assertIsNone(
                pat.search(self.mts_src),
                f"MixedTradeoffScale.lean must not redefine {prim}",
            )
            self.assertIsNotNone(
                pat.search(self.mts_src + f"\ndef {prim} : Prop := True\n"),
                f"Duplicate primitive detector failed on {prim}",
            )


if __name__ == "__main__":
    unittest.main()
