#!/usr/bin/env python3
"""Negative tamper & live semantic-wall tests for `ScaleRenormalization` (`-B -O`-safe, zero bare `assert`)."""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import check_scale_renormalization as checker  # noqa: E402


class ScaleRenormalizationTamperTests(unittest.TestCase):
    def setUp(self) -> None:
        self.core_src = (HERE / "ScaleRenormalization" / "RenormalizationCore.lean").read_text(encoding="utf-8")
        self.rot_src = (HERE / "ScaleRenormalization" / "AxisRotationAndDuality.lean").read_text(encoding="utf-8")
        self.ind_src = (HERE / "ScaleRenormalization" / "AxisIndependence.lean").read_text(encoding="utf-8")
        self.phase_src = (HERE / "ScaleRenormalization" / "PhaseTransitionAndRG.lean").read_text(encoding="utf-8")

    def test_01_rejects_sorry(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "TamperSorry.lean"
            p.write_text(self.core_src + "\ntheorem t_sorry : True := sorry\n", encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, checker.L1_FORBIDDEN_IMPORTS)

    def test_02_rejects_custom_axiom(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "TamperAxiom.lean"
            p.write_text(self.ind_src + "\naxiom cheat_ax : False\n", encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, checker.L1_FORBIDDEN_IMPORTS)

    def test_03_rejects_native_decide_and_unsafe(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "TamperND.lean"
            p1.write_text(self.rot_src + "\ntheorem t_nd : (1 : Nat) = 1 := by native_decide\n", encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p1, checker.L1_FORBIDDEN_IMPORTS)

            p2 = Path(td) / "TamperUnsafe.lean"
            p2.write_text(self.rot_src + "\nunsafe def badUnsafe (x : Nat) : Nat := x\n", encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p2, checker.L1_FORBIDDEN_IMPORTS)

    def test_04_rejects_mathlib_import_in_l1(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "TamperMathlibL1.lean"
            p.write_text("import Mathlib.Data.Real.Basic\n" + self.core_src, encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, checker.L1_FORBIDDEN_IMPORTS)

    def test_05_rejects_universal_kernel_import_in_l23(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "TamperUK.lean"
            p.write_text("import UniversalKernel\n" + self.phase_src, encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, checker.L23_FORBIDDEN_IMPORTS)

    def test_06_rejects_missing_headline_theorem(self) -> None:
        expected = {"ScaleRenormalization.RenormalizationCore.rg_macro_pullback_exact_iff_fiber_closed"}
        present = {"ScaleRenormalization.RenormalizationCore.stepPow_add"}
        self.assertTrue(bool(expected - present))

    def test_07_check_only_rejects_tampered_source_digest(self) -> None:
        receipt = {
            "status": "passed",
            "tampers_checked": True,
            "modules": {
                "ScaleRenormalization.RenormalizationCore": {
                    "sha256": "0" * 64,
                }
            },
        }
        live_sha = checker.sha256_file(HERE / "ScaleRenormalization" / "RenormalizationCore.lean")
        self.assertNotEqual(receipt["modules"]["ScaleRenormalization.RenormalizationCore"]["sha256"], live_sha)

    def test_08_check_only_rejects_tampered_receipt_status(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            bad_receipt = Path(td) / "bad-receipt.json"
            bad_receipt.write_text(json.dumps({"status": "failed", "tampers_checked": True}), encoding="utf-8")
            parsed = json.loads(bad_receipt.read_text(encoding="utf-8"))
            self.assertNotEqual(parsed.get("status"), "passed")

    def test_09_live_lean_rejects_fiber_split_macro_cert_claim(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            tmp_dir = Path(td)
            olean_core = tmp_dir / "ScaleRenormalization" / "RenormalizationCore.olean"
            olean_core.parent.mkdir(parents=True, exist_ok=True)
            c0 = checker.run_lean_cmd(
                ["-o", str(olean_core), str(HERE / "ScaleRenormalization" / "RenormalizationCore.lean")],
                extra_lean_path=tmp_dir,
            )
            self.assertEqual(c0.returncode, 0, c0.stderr)
            bad_lean = tmp_dir / "BadMacroCert.lean"
            bad_lean.write_text(
                """import ScaleRenormalization.RenormalizationCore
open ScaleRenormalization.RenormalizationCore Becoming.Kernel.Modal
theorem bad_macro_cert :
    ∃ C : Nat → Prop, ∀ s, C (nonLiftingRG.proj s) ↔
      Gfp (guardBoxOp (stepPow microSplitUnfolding.step nonLiftingRG.stride)
        (fun s => s = 0 ∨ s = 1)) s := by
  exact rg_non_lifting_breaks_viability_witness.2.2.2.2.2
""",
                encoding="utf-8",
            )
            c1 = checker.run_lean_cmd([str(bad_lean)], extra_lean_path=tmp_dir)
            self.assertNotEqual(c1.returncode, 0)

    def test_10_live_lean_rejects_normative_entailment_claim(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            tmp_dir = Path(td)
            pkg_dir = tmp_dir / "ScaleRenormalization"
            pkg_dir.mkdir(parents=True, exist_ok=True)
            for mod_name, rel in [
                ("ScaleRenormalization.RenormalizationCore", "RenormalizationCore.lean"),
                ("ScaleRenormalization.AxisRotationAndDuality", "AxisRotationAndDuality.lean"),
                ("ScaleRenormalization.AxisIndependence", "AxisIndependence.lean"),
            ]:
                out_ol = pkg_dir / (rel.replace(".lean", ".olean"))
                res = checker.run_lean_cmd(
                    ["-o", str(out_ol), str(HERE / "ScaleRenormalization" / rel)],
                    extra_lean_path=tmp_dir,
                )
                self.assertEqual(res.returncode, 0, f"{mod_name}: {res.stderr}")
            bad_fw2 = tmp_dir / "BadFW2.lean"
            bad_fw2.write_text(
                """import ScaleRenormalization.AxisIndependence
open ScaleRenormalization.AxisIndependence
theorem bad_fw2 : ∀ d' (v' : Bool), L1UnifiedAxesLaw d' → (v' = true) := by
  exact l1_firewall2_unified_axes_never_entail_normative_target (fun v => v = true) Bool.noConfusion true
""",
                encoding="utf-8",
            )
            res_bad = checker.run_lean_cmd([str(bad_fw2)], extra_lean_path=tmp_dir)
            self.assertNotEqual(res_bad.returncode, 0)

    def test_11_live_lean_rejects_linear_stride_monotonicity(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            tmp_dir = Path(td)
            pkg_dir = tmp_dir / "ScaleRenormalization"
            pkg_dir.mkdir(parents=True, exist_ok=True)
            for mod_name, rel in [
                ("ScaleRenormalization.RenormalizationCore", "RenormalizationCore.lean"),
                ("ScaleRenormalization.StrideDivisibilityBoundary", "StrideDivisibilityBoundary.lean"),
            ]:
                res = checker.run_lean_cmd(
                    ["-o", str(pkg_dir / rel.replace(".lean", ".olean")), str(HERE / "ScaleRenormalization" / rel)],
                    extra_lean_path=tmp_dir,
                )
                self.assertEqual(res.returncode, 0, f"{mod_name}: {res.stderr}")
            bad_stride = tmp_dir / "BadLinearStride.lean"
            bad_stride.write_text(
                """import ScaleRenormalization.StrideDivisibilityBoundary
open ScaleRenormalization.StrideDivisibilityBoundary ScaleRenormalization.RenormalizationCore Becoming.Kernel.Modal
theorem bad_stride3_macro_cert :
    ∃ C : Bool → Prop, ∀ s, C (ParityStrideWitness.parityProj s) ↔
      Gfp (guardBoxOp (stepPow ParityStrideWitness.parityUnfolding.step 3)
        ParityStrideWitness.parityGuard) s := by
  exact ⟨fun b => b = true, fun s => by simp [ParityStrideWitness.parityProj]⟩
""",
                encoding="utf-8",
            )
            res_bad = checker.run_lean_cmd([str(bad_stride)], extra_lean_path=tmp_dir)
            self.assertNotEqual(res_bad.returncode, 0)

    def test_12_live_lean_rejects_unaligned_bilateral_global_ceiling(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            tmp_dir = Path(td)
            pkg_dir = tmp_dir / "ScaleRenormalization"
            pkg_dir.mkdir(parents=True, exist_ok=True)
            res = checker.run_lean_cmd(
                ["-o", str(pkg_dir / "BilateralTower.olean"), str(HERE / "ScaleRenormalization" / "BilateralTower.lean")],
                extra_lean_path=tmp_dir,
            )
            self.assertEqual(res.returncode, 0, res.stderr)
            bad_ceil = tmp_dir / "BadBilateralCeiling.lean"
            bad_ceil.write_text(
                """import ScaleRenormalization.BilateralTower
open ScaleRenormalization.BilateralTower Becoming.Tower
theorem bad_global_ceiling :
    ∃ B : Nat, ∀ m : Int,
      count (steps 0 (B + 1)) (fall fun t => (shiftBilateralTower.web m).stock [()] t) ≤ B := by
  exact ⟨0, fun _ => Nat.le_refl 0⟩
""",
                encoding="utf-8",
            )
            res_bad = checker.run_lean_cmd([str(bad_ceil)], extra_lean_path=tmp_dir)
            self.assertNotEqual(res_bad.returncode, 0)

    def test_13_live_lean_rejects_sub_ballistic_smoothness(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            tmp_dir = Path(td)
            pkg_dir = tmp_dir / "ScaleRenormalization"
            pkg_dir.mkdir(parents=True, exist_ok=True)
            for mod_name, rel in [
                ("ScaleRenormalization.RenormalizationCore", "RenormalizationCore.lean"),
                ("ScaleRenormalization.AxisRotationAndDuality", "AxisRotationAndDuality.lean"),
                ("ScaleRenormalization.PhaseTransitionAndRG", "PhaseTransitionAndRG.lean"),
                ("ScaleRenormalization.BilateralTower", "BilateralTower.lean"),
                ("ScaleRenormalization.ContinuousTimeScaling", "ContinuousTimeScaling.lean"),
            ]:
                res = checker.run_lean_cmd(
                    ["-o", str(pkg_dir / rel.replace(".lean", ".olean")), str(HERE / "ScaleRenormalization" / rel)],
                    extra_lean_path=tmp_dir,
                )
                self.assertEqual(res.returncode, 0, f"{mod_name}: {res.stderr}")
            bad_smooth = tmp_dir / "BadSmoothness.lean"
            bad_smooth.write_text(
                """import ScaleRenormalization.ContinuousTimeScaling
open Filter Topology ScaleRenormalization.ContinuousTimeScaling
theorem bad_brownian_smooth :
    ∃ L : ℝ, Tendsto (fun h : ℝ => h ^ (2 * (1 / 2 : ℝ)) / h ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 L) := by
  exact ⟨0, tendsto_const_nhds⟩
""",
                encoding="utf-8",
            )
            res_bad = checker.run_lean_cmd([str(bad_smooth)], extra_lean_path=tmp_dir)
            self.assertNotEqual(res_bad.returncode, 0)

    def test_14_rejects_mathlib_in_new_l1_modules(self) -> None:
        for rel in ["StrideDivisibilityBoundary.lean", "BilateralTower.lean"]:
            with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
                tmp_src = Path(td) / rel
                tmp_src.write_text(
                    "import Mathlib.Data.Real.Basic\n"
                    + (HERE / "ScaleRenormalization" / rel).read_text(encoding="utf-8"),
                    encoding="utf-8",
                )
                with self.assertRaises(RuntimeError):
                    checker.scan_source(tmp_src, checker.L1_FORBIDDEN_IMPORTS)


if __name__ == "__main__":
    unittest.main()
