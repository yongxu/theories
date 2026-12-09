#!/usr/bin/env python3
"""Adversarial negative tamper & hygiene test suite for `ExchangeLawRepresentation` (`Row EXR1`, `-B -O`-safe)."""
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

import check_exchange_law_representation as checker  # noqa: E402


class TestExchangeLawRepresentationTampers(unittest.TestCase):
    def setUp(self) -> None:
        self.m1_src = (
            HERE / "ExchangeLawRepresentation" / "LocalExchangeCharacterization.lean"
        ).read_text(encoding="utf-8")
        self.m2_src = (
            HERE / "ExchangeLawRepresentation" / "RepresentationObstructionWalls.lean"
        ).read_text(encoding="utf-8")
        self.m3_src = (
            HERE / "ExchangeLawRepresentation" / "GeneralizedUnfoldingSpine.lean"
        ).read_text(encoding="utf-8")
        self.m4_src = (
            HERE / "ExchangeLawRepresentation" / "GrammarLiftingBoundary.lean"
        ).read_text(encoding="utf-8")
        self.m5_src = (
            HERE / "ExchangeLawRepresentation" / "OrderedScaleLifting.lean"
        ).read_text(encoding="utf-8")
        self.m6_src = (
            HERE / "ExchangeLawRepresentation" / "CausalConeSelectionBarrier.lean"
        ).read_text(encoding="utf-8")
        self.root_src = (HERE / "ExchangeLawRepresentation.lean").read_text(encoding="utf-8")

    def test_01_rejects_sorry_and_admit(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "TamperSorry.lean"
            p1.write_text(self.m1_src + "\ntheorem bad_sorry : True := sorry\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*sorry"):
                checker.scan_source(p1, "ExchangeLawRepresentation.LocalExchangeCharacterization")

            p2 = Path(td) / "TamperAdmit.lean"
            p2.write_text(self.m2_src + "\ntheorem bad_admit : True := by admit\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*admit"):
                checker.scan_source(p2, "ExchangeLawRepresentation.RepresentationObstructionWalls")

    def test_02_rejects_axiom_and_native_decide(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "TamperAxiom.lean"
            p1.write_text(self.m3_src + "\naxiom bad_ax : False\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*axiom"):
                checker.scan_source(p1, "ExchangeLawRepresentation.GeneralizedUnfoldingSpine")

            p2 = Path(td) / "TamperNative.lean"
            p2.write_text(self.root_src + "\ntheorem bad_nat : 1 + 1 = 2 := by native_decide\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*native_decide"):
                checker.scan_source(p2, "ExchangeLawRepresentation")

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
                p.write_text(self.m4_src + snippet, encoding="utf-8")
                with self.assertRaisesRegex(RuntimeError, pat):
                    checker.scan_source(p, "ExchangeLawRepresentation.GrammarLiftingBoundary")

    def test_04_rejects_mathlib_universal_quantum_and_disallowed_imports(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "TamperMathlib.lean"
            p1.write_text("import\n  Mathlib.Data.Nat.Basic\n" + self.m1_src, encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'Mathlib\.Data\.Nat\.Basic'"):
                checker.scan_source(p1, "ExchangeLawRepresentation.LocalExchangeCharacterization")

            p2 = Path(td) / "TamperUniversal.lean"
            p2.write_text("import UniversalKernel.Base\n" + self.m2_src, encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'UniversalKernel\.Base'"):
                checker.scan_source(p2, "ExchangeLawRepresentation.RepresentationObstructionWalls")

            p3 = Path(td) / "TamperDisallowed.lean"
            p3.write_text("import Becoming.Optimum\n" + self.root_src, encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Disallowed import 'Becoming\.Optimum'"):
                checker.scan_source(p3, "ExchangeLawRepresentation")

            p4 = Path(td) / "TamperDisallowedScale.lean"
            p4.write_text("import Becoming.Selection\n" + self.m5_src, encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Disallowed import 'Becoming\.Selection'"):
                checker.scan_source(p4, "ExchangeLawRepresentation.OrderedScaleLifting")

            p5 = Path(td) / "TamperDisallowedCone.lean"
            p5.write_text("import Becoming.RegimeMargin\n" + self.m6_src, encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Disallowed import 'Becoming\.RegimeMargin'"):
                checker.scan_source(p5, "ExchangeLawRepresentation.CausalConeSelectionBarrier")

    def test_05_rejects_gate2_gate3c_and_market_words(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "TamperGate2.lean"
            p1.write_text(self.m1_src + "\ntheorem bad_g2 (_hUnused : True) : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Gate 2 underscore binder"):
                checker.scan_source(p1, "ExchangeLawRepresentation.LocalExchangeCharacterization")

            p2 = Path(td) / "TamperGate3c.lean"
            p2.write_text(self.m4_src + "\ntheorem bad_firewall_name : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Gate 3c forbidden 'firewall'"):
                checker.scan_source(p2, "ExchangeLawRepresentation.GrammarLiftingBoundary")

            p3 = Path(td) / "TamperMarket.lean"
            p3.write_text(self.m3_src + "\ndef totalBudgetValue : Nat := 0\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"MARKET_WORDS"):
                checker.scan_source(p3, "ExchangeLawRepresentation.GeneralizedUnfoldingSpine")

    def test_06_rejects_empty_firewall2_and_raw_tuple_conjunction(self) -> None:
        if str(checker.REPO_ROOT) not in sys.path:
            sys.path.insert(0, str(checker.REPO_ROOT))
        from tools.research.tests import test_anti_drift_gates as gates  # noqa: E402

        empty_fw = "theorem bad_not_entails (P Q : Prop) : ¬ (P → Q) := sorry\n"
        thms = gates.scan_theorems([("TamperFW2.lean", empty_fw)])
        self.assertTrue(gates.find_empty_firewall2(thms))

        tup_src = "theorem bad_tup (A B C D : Prop) (a : A) (b : B) (c : C) (d : D) : A ∧ B ∧ C ∧ D := ⟨a, b, c, d⟩\n"
        thms_tup = gates.scan_theorems([("TamperTup.lean", tup_src)])
        self.assertTrue(gates.find_tuple_conjunctions(thms_tup))

    def test_07_python_hygiene_and_lean_kernel_rejects_propext(self) -> None:
        checker.check_python_hygiene()
        if os.environ.get("EXACT_LEAN") == "0":
            return
        stdlib_dir = checker._lean_stdlib_dir()
        extra_search = checker._lake_lib_search_dirs()
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            tmp_dir = Path(td)
            p = tmp_dir / "PropextProbe.lean"
            p.write_text(
                "theorem uses_propext (P Q : Prop) (h : P ↔ Q) : P = Q := propext h\n",
                encoding="utf-8",
            )
            out_olean = tmp_dir / "PropextProbe.olean"
            comp = checker.run_lean_direct(["-o", str(out_olean), str(p)], [tmp_dir] + extra_search, stdlib_dir)
            self.assertEqual(comp.returncode, 0)
            drv = tmp_dir / "PropextCheck.lean"
            drv.write_text(
                "import Lean.Elab.Command\nimport Lean.Util.CollectAxioms\nimport PropextProbe\n"
                "open Lean Elab Command in\n#eval show CommandElabM Unit from do\n"
                "  let axs ← liftCoreM <| Lean.collectAxioms `uses_propext\n"
                "  IO.println (String.intercalate \",\" (axs.toList.map Name.toString))\n",
                encoding="utf-8",
            )
            res = checker.run_lean_direct([str(drv)], [tmp_dir] + extra_search, stdlib_dir)
            self.assertEqual(res.returncode, 0)
            self.assertIn("propext", res.stdout)


    def test_08_new_modules_tampers_ordered_scale_and_causal_cone(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "TamperScaleSorry.lean"
            p1.write_text(self.m5_src + "\ntheorem bad_scale_sorry : True := sorry\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*sorry"):
                checker.scan_source(p1, "ExchangeLawRepresentation.OrderedScaleLifting")

            p2 = Path(td) / "TamperScaleAxiom.lean"
            p2.write_text(self.m5_src + "\naxiom bad_scale_ax : False\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*axiom"):
                checker.scan_source(p2, "ExchangeLawRepresentation.OrderedScaleLifting")

            p3 = Path(td) / "TamperScaleMarket.lean"
            p3.write_text(self.m5_src + "\ndef totalBudgetMargin : Nat := 0\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"MARKET_WORDS"):
                checker.scan_source(p3, "ExchangeLawRepresentation.OrderedScaleLifting")

            p4 = Path(td) / "TamperConeClassical.lean"
            p4.write_text(
                self.m6_src + "\ntheorem bad_cone_cl : True := Classical.em True |>.elim (fun _ => trivial) (fun _ => trivial)\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, r"Classical"):
                checker.scan_source(p4, "ExchangeLawRepresentation.CausalConeSelectionBarrier")

            p5 = Path(td) / "TamperConeGate2.lean"
            p5.write_text(self.m6_src + "\ntheorem bad_cone_g2 (_hUnused : True) : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Gate 2 underscore binder"):
                checker.scan_source(p5, "ExchangeLawRepresentation.CausalConeSelectionBarrier")

            p6 = Path(td) / "TamperConeGate3c.lean"
            p6.write_text(self.m6_src + "\ntheorem bad_cone_firewall : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Gate 3c forbidden 'firewall'"):
                checker.scan_source(p6, "ExchangeLawRepresentation.CausalConeSelectionBarrier")


if __name__ == "__main__":
    unittest.main()
