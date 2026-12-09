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
        self.m7_src = (
            HERE / "ExchangeLawRepresentation" / "AdjointLiftTower.lean"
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

    def test_08_adjoint_lift_rejects_duplicate_core_decls_and_bad_imports(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            for idx, snippet in enumerate([
                "\ndef FiberSplit : Prop := True\n",
                "\ndef ParamIndep : Prop := True\n",
                "\ndef FinitePrefixGuard : Prop := True\n",
            ]):
                p = Path(td) / f"TamperDup_{idx}.lean"
                p.write_text(self.m7_src + snippet, encoding="utf-8")
                with self.assertRaisesRegex(RuntimeError, r"Duplicate forbidden declaration"):
                    checker.scan_source(p, "ExchangeLawRepresentation.AdjointLiftTower")

            p_imp = Path(td) / "TamperLiftImport.lean"
            p_imp.write_text("import Mathlib.Logic.Basic\n" + self.m7_src, encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'Mathlib\.Logic\.Basic'"):
                checker.scan_source(p_imp, "ExchangeLawRepresentation.AdjointLiftTower")

    def test_09_adjoint_lift_hypothesis_sharpness_lean_rejects_dropped_premises(self) -> None:
        if os.environ.get("EXACT_LEAN") == "0":
            return
        stdlib_dir = checker._lean_stdlib_dir()
        extra_search = checker._lake_lib_search_dirs()
        direct_l1_roots = sorted({
            imp
            for imps in checker.ALLOWED_IMPORTS.values()
            for imp in imps
            if not imp.startswith(checker.PACKAGE)
        })
        l1_deps = checker._topological_l1_deps(direct_l1_roots)
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            tmp_dir = Path(td)
            lean_paths = [tmp_dir] + extra_search
            for dep_mod, dep_src in l1_deps:
                rel_olean = dep_mod.replace(".", "/") + ".olean"
                if any((lib_dir / rel_olean).is_file() for lib_dir in extra_search):
                    continue
                out_olean = tmp_dir / rel_olean
                out_olean.parent.mkdir(parents=True, exist_ok=True)
                comp = checker.run_lean_direct(["-o", str(out_olean), str(dep_src)], lean_paths, stdlib_dir)
                self.assertEqual(comp.returncode, 0)

            for mod_name, rel_src in checker.MODULES:
                if mod_name == "ExchangeLawRepresentation":
                    continue
                out_olean = tmp_dir / (mod_name.replace(".", "/") + ".olean")
                out_olean.parent.mkdir(parents=True, exist_ok=True)
                comp_mod = checker.run_lean_direct(
                    ["-o", str(out_olean), str(HERE / rel_src)],
                    lean_paths,
                    stdlib_dir,
                )
                self.assertEqual(comp_mod.returncode, 0, comp_mod.stdout + comp_mod.stderr)

            # Semantic countermodel verifying `hEdgeBisim` is strictly necessary in
            # `adjoint_lift_restores_exact_viability_cert`: two states with identical
            # `liftedObs` both satisfy `backProjectedGuard`, yet non-bisimilar edges split `UnfoldingViable`.
            bisim_countermodel = tmp_dir / "BisimNecessaryWitness.lean"
            bisim_countermodel.write_text(
                "import ExchangeLawRepresentation.AdjointLiftTower\n"
                "open ExchangeLawRepresentation.AdjointLiftTower\n"
                "open ExchangeLawRepresentation.GeneralizedUnfoldingSpine\n"
                "open Becoming.Kernel.Modal\n"
                "def nonBisimU : RelationalUnfolding where\n"
                "  Carrier := Fin 3\n"
                "  edge a b := (a.val = 0 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 2)\n"
                "  Summary := Bool\n"
                "  obs a := a.val < 2\n"
                "def nonBisimLift : AdjointLift (Fin 3) Bool nonBisimU.obs where\n"
                "  AuxCarrier := Bool\n"
                "  AuxSummary := Bool\n"
                "  lift a := a.val < 2\n"
                "  auxObs b := b\n"
                "theorem bisim_hypothesis_strictly_necessary :\n"
                "    FiberSplit nonBisimLift.liftedObs\n"
                "      (UnfoldingViable nonBisimU (nonBisimLift.backProjectedGuard (fun b => b = true) (fun b => b = true))) := by\n"
                "  refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, rfl, ?_, ?_⟩\n"
                "  · refine (unfolding_gfp_viability_iff_closed_invariant nonBisimU _ _).mpr ?_\n"
                "    refine ⟨fun x => x.val = 0, rfl, ?_, ?_⟩\n"
                "    · intro x hx; dsimp [AdjointLift.backProjectedGuard, nonBisimLift, nonBisimU]; rw [hx]; exact ⟨rfl, rfl⟩\n"
                "    · intro x y hEdge hx\n"
                "      rcases hEdge with ⟨_, hY⟩ | ⟨hX, _⟩ | ⟨hX, _⟩\n"
                "      · exact hY\n"
                "      · exact absurd (hx.symm.trans hX) (by decide)\n"
                "      · exact absurd (hx.symm.trans hX) (by decide)\n"
                "  · intro hViab\n"
                "    obtain ⟨K, hK1, hWithin, hStep⟩ := (unfolding_gfp_viability_iff_closed_invariant nonBisimU _ _).mp hViab\n"
                "    have hK2 : K ⟨2, by decide⟩ := hStep ⟨1, by decide⟩ ⟨2, by decide⟩ (Or.inr (Or.inl ⟨rfl, rfl⟩)) hK1\n"
                "    have hG2 := hWithin ⟨2, by decide⟩ hK2\n"
                "    exact Bool.noConfusion hG2.1\n",
                encoding="utf-8",
            )
            res_cm = checker.run_lean_direct([str(bisim_countermodel)], lean_paths, stdlib_dir)
            self.assertEqual(res_cm.returncode, 0, res_cm.stdout + res_cm.stderr)

            sharpness_probes = [
                (
                    "DropSeparatesSplit.lean",
                    "import ExchangeLawRepresentation.AdjointLiftTower\n"
                    "open ExchangeLawRepresentation.AdjointLiftTower\n"
                    "theorem drop_sep (X Q : Type) (obs : X → Q) (A : AdjointLift X Q obs) "
                    "(P : X → Prop) [∀ x, Decidable (P x)] (hSplit : Becoming.Kernel.Modal.FiberSplit obs P) : "
                    "AdjointLiftBreakWitness A P := "
                    "adjoint_lift_breaks_base_fiberSplit A P hSplit (by decide)\n",
                ),
                (
                    "DropEdgeBisim.lean",
                    "import ExchangeLawRepresentation.AdjointLiftTower\n"
                    "open ExchangeLawRepresentation.AdjointLiftTower\n"
                    "open ExchangeLawRepresentation.GeneralizedUnfoldingSpine\n"
                    "theorem drop_bisim (U : RelationalUnfolding.{0, 0}) "
                    "(A : AdjointLift U.Carrier U.Summary U.obs) "
                    "(bg : U.Summary → Prop) (ag : A.AuxSummary → Prop) "
                    "(hSplit : Becoming.Kernel.Modal.FiberSplit U.obs (UnfoldingViable U (A.backProjectedGuard bg ag))) : "
                    "ExactViabilityCertWitness U A (A.backProjectedGuard bg ag) := "
                    "adjoint_lift_restores_exact_viability_cert U A bg ag hSplit (fun _ _ _ _ _ => by exact False.elim ?_)\n",
                ),
                (
                    "DropUncoupled.lean",
                    "import ExchangeLawRepresentation.AdjointLiftTower\n"
                    "open ExchangeLawRepresentation.AdjointLiftTower\n"
                    "theorem drop_uncoupled (X Q : Type) (obs : X → Q) (A : AdjointLift X Q obs) "
                    "(P : X → Prop) (hSplit : Becoming.Kernel.Modal.FiberSplit obs P) : "
                    "Becoming.Kernel.Modal.FiberSplit A.liftedObs P := "
                    "(uncoupled_lift_preserves_fiberSplit_wall A P hSplit (fun _ _ _ => rfl)).1\n",
                ),
                (
                    "DropPrefixClosed.lean",
                    "import ExchangeLawRepresentation.AdjointLiftTower\n"
                    "open ExchangeLawRepresentation.AdjointLiftTower\n"
                    "theorem drop_prefix_closed (T : Nat) : "
                    "¬ ((∀ tr, LiftStreamConsistent tr → LiftStreamConsistent tr) ∧ "
                    "(∀ tr, LiftStreamConsistent tr → LiftStreamConsistent tr)) := "
                    "finite_prefix_cannot_certify_lift_completeness T LiftStreamConsistent "
                    "(fun _ h _ _ => h)\n",
                ),
            ]
            for fname, src in sharpness_probes:
                probe_path = tmp_dir / fname
                probe_path.write_text(src, encoding="utf-8")
                res_probe = checker.run_lean_direct([str(probe_path)], lean_paths, stdlib_dir)
                self.assertNotEqual(
                    res_probe.returncode,
                    0,
                    f"Sharpness probe {fname} unexpectedly compiled without required hypothesis!",
                )


    def test_10_new_modules_tampers_ordered_scale_and_causal_cone(self) -> None:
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
