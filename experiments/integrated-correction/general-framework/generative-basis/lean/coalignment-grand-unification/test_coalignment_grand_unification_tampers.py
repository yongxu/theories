#!/usr/bin/env python3
"""Negative tamper suite for `CoAlignmentGrandUnification` (`Row AF2`, >= 13 strict rejection tests)."""
from __future__ import annotations

from pathlib import Path
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import check_coalignment_grand_unification as checker  # noqa: E402


def _write_temp_lean(td: str, name: str, body: str) -> Path:
    p = Path(td) / name
    p.write_text(body, encoding="utf-8")
    return p


class TestCoAlignmentGrandUnificationTampers(unittest.TestCase):
    def _real_files_plus(self, rel: str, body: str) -> list[tuple[str, str]]:
        files = [
            (spec["rel"], (checker.LEAN_ROOT / spec["rel"]).read_text(encoding="utf-8"))
            for spec in checker.MODULE_SPECS
        ]
        files.append((rel, body))
        return files

    def test_01_rejects_sorry(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_cagu_t_", dir=str(HERE)) as td:
            p = _write_temp_lean(td, "Bad.lean", "theorem t : True := by sorry\n")
            with self.assertRaisesRegex(RuntimeError, "Forbidden token"):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_02_rejects_axiom(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_cagu_t_", dir=str(HERE)) as td:
            p = _write_temp_lean(td, "Bad.lean", "axiom bad_ax : False\n")
            with self.assertRaisesRegex(RuntimeError, "Forbidden token"):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_03_rejects_mathlib_import(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_cagu_t_", dir=str(HERE)) as td:
            p = _write_temp_lean(td, "Bad.lean", "import Mathlib.Data.Nat.Basic\ntheorem t : True := trivial\n")
            with self.assertRaisesRegex(RuntimeError, "Forbidden import"):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_04_rejects_operational_space_import(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_cagu_t_", dir=str(HERE)) as td:
            p = _write_temp_lean(
                td,
                "Bad.lean",
                "import OperationalSpace.Base\ntheorem t : True := trivial\n",
            )
            with self.assertRaisesRegex(RuntimeError, "Forbidden import"):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_05_rejects_root_item12_import(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_cagu_t_", dir=str(HERE)) as td:
            p = _write_temp_lean(
                td,
                "Bad.lean",
                "import Item12ScopePhaseBoundary\ntheorem t : True := trivial\n",
            )
            with self.assertRaisesRegex(RuntimeError, "Forbidden import"):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_06_rejects_gate2_underscore_binder(self) -> None:
        bad_src = "theorem fake_thm (_unused : True) : True := trivial\n"
        with self.assertRaisesRegex(RuntimeError, "Gate 2"):
            checker.check_anti_drift_on_package(self._real_files_plus("coalignment-grand-unification/Fake.lean", bad_src))

    def test_07_rejects_gate3a_empty_firewall2_signature(self) -> None:
        bad_src = "theorem fake_firewall : ¬ (∀ (d : Nat) (b : Bool), (0 < d) → (b = true)) := trivial\n"
        with self.assertRaisesRegex(RuntimeError, "Gate 3a"):
            checker.check_anti_drift_on_package(self._real_files_plus("coalignment-grand-unification/Fake.lean", bad_src))

    def test_08_rejects_gate3b_pure_tuple_conjunction(self) -> None:
        bad_src = "theorem tuple_wrap : True ∧ True ∧ True ∧ True := ⟨trivial, trivial, trivial, trivial⟩\n"
        with self.assertRaisesRegex(RuntimeError, "Gate 3b"):
            checker.check_anti_drift_on_package(self._real_files_plus("coalignment-grand-unification/Fake.lean", bad_src))

    def test_09_rejects_gate3c_firewall_identifier(self) -> None:
        bad_src = "def myNewFirewallFlag : Bool := true\n"
        with self.assertRaisesRegex(RuntimeError, "Gate 3c"):
            checker.check_anti_drift_on_package(self._real_files_plus("coalignment-grand-unification/Fake.lean", bad_src))

    def test_10_rejects_classical_and_funext_and_private_and_lemma(self) -> None:
        for pat_code in (
            "theorem t : True := by exact Classical.em True |>.elim (fun _ => trivial) (fun _ => trivial)\n",
            "theorem t : (fun x : Nat => x) = (fun x => x) := funext (fun _ => rfl)\n",
            "private def hiddenX : Nat := 0\n",
            "lemma oldStyle : True := trivial\n",
        ):
            with tempfile.TemporaryDirectory(prefix="_cagu_t_", dir=str(HERE)) as td:
                p = _write_temp_lean(td, "Bad.lean", pat_code)
                with self.assertRaisesRegex(RuntimeError, "Forbidden token"):
                    checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_11_rejects_unsafe_implemented_by_extern(self) -> None:
        for pat_code in (
            "unsafe def badU : Nat := 0\n",
            "@[implemented_by badU] def badImpl : Nat := 0\n",
            "@[extern \"c_fn\"] def badExt : Nat := 0\n",
        ):
            with tempfile.TemporaryDirectory(prefix="_cagu_t_", dir=str(HERE)) as td:
                p = _write_temp_lean(td, "Bad.lean", pat_code)
                with self.assertRaisesRegex(RuntimeError, "Forbidden token"):
                    checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_12_rejects_home_path_leak_in_source(self) -> None:
        needle = "/" + "Users" + "/someone/file"
        with tempfile.TemporaryDirectory(prefix="_cagu_t_", dir=str(HERE)) as td:
            p = _write_temp_lean(td, "Bad.lean", f"-- {needle}\ntheorem t : True := trivial\n")
            with self.assertRaisesRegex(RuntimeError, "Absolute home path"):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_13_gate4_requires_root_limitations_and_markers(self) -> None:
        orig_scope = checker.SCOPE
        try:
            checker.SCOPE = "too short"
            with self.assertRaisesRegex(RuntimeError, "Gate 4"):
                checker.check_anti_drift_on_package([])
        finally:
            checker.SCOPE = orig_scope

    def test_14_rejects_missing_expected_theorem(self) -> None:
        files = [
            (spec["rel"], (checker.LEAN_ROOT / spec["rel"]).read_text(encoding="utf-8"))
            for spec in checker.MODULE_SPECS
            if spec["mod"] != "CoAlignmentGrandUnification.NonScalarVetoPolicy"
        ]
        files.append((
            "coalignment-grand-unification/CoAlignmentGrandUnification/NonScalarVetoPolicy.lean",
            "namespace CoAlignmentGrandUnification\ntheorem nsvp_only_one : True := trivial\nend CoAlignmentGrandUnification\n",
        ))
        with self.assertRaisesRegex(RuntimeError, "Expected theorems missing"):
            checker.check_anti_drift_on_package(files)

    def test_15_rejects_missing_expected_era_theorem(self) -> None:
        files = [
            (spec["rel"], (checker.LEAN_ROOT / spec["rel"]).read_text(encoding="utf-8"))
            for spec in checker.MODULE_SPECS
            if spec["mod"] != "CoAlignmentGrandUnification.EmbeddedReflectiveAgency"
        ]
        files.append((
            "coalignment-grand-unification/CoAlignmentGrandUnification/EmbeddedReflectiveAgency.lean",
            "namespace CoAlignmentGrandUnification\ntheorem era_only_one : True := trivial\nend CoAlignmentGrandUnification\n",
        ))
        with self.assertRaisesRegex(RuntimeError, "Expected theorems missing"):
            checker.check_anti_drift_on_package(files)

    def test_16_rejects_missing_expected_pmbc_theorem(self) -> None:
        files = [
            (spec["rel"], (checker.LEAN_ROOT / spec["rel"]).read_text(encoding="utf-8"))
            for spec in checker.MODULE_SPECS
            if spec["mod"] != "CoAlignmentGrandUnification.PrivateMonitoringBayesianCoGov"
        ]
        files.append((
            "coalignment-grand-unification/CoAlignmentGrandUnification/PrivateMonitoringBayesianCoGov.lean",
            "namespace CoAlignmentGrandUnification\ntheorem pmbc_only_one : True := trivial\nend CoAlignmentGrandUnification\n",
        ))
        with self.assertRaisesRegex(RuntimeError, "Expected theorems missing"):
            checker.check_anti_drift_on_package(files)

    def test_17_rejects_missing_expected_vgr_theorem(self) -> None:
        files = [
            (spec["rel"], (checker.LEAN_ROOT / spec["rel"]).read_text(encoding="utf-8"))
            for spec in checker.MODULE_SPECS
            if spec["mod"] != "CoAlignmentGrandUnification.VerifiedGuardRefinement"
        ]
        files.append((
            "coalignment-grand-unification/CoAlignmentGrandUnification/VerifiedGuardRefinement.lean",
            "namespace CoAlignmentGrandUnification\ntheorem vgr_only_one : True := trivial\nend CoAlignmentGrandUnification\n",
        ))
        with self.assertRaisesRegex(RuntimeError, "Expected theorems missing"):
            checker.check_anti_drift_on_package(files)

    def test_18_rejects_af4_submodule_tampers(self) -> None:
        for fname, bad_body, err_re in (
            ("EmbeddedReflectiveAgency.lean", "theorem era_bad : True := by sorry\n", "Forbidden token"),
            ("PrivateMonitoringBayesianCoGov.lean", "import Mathlib.Data.Nat.Basic\ntheorem pmbc_bad : True := trivial\n", "Forbidden import"),
            ("VerifiedGuardRefinement.lean", "theorem vgr_bad : True := by native_decide\n", "Forbidden token"),
        ):
            with tempfile.TemporaryDirectory(prefix="_cagu_af4_", dir=str(HERE)) as td:
                p = _write_temp_lean(td, fname, bad_body)
                with self.assertRaisesRegex(RuntimeError, err_re):
                    checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_19_rejects_missing_expected_pcgt_theorem(self) -> None:
        files = [
            (spec["rel"], (checker.LEAN_ROOT / spec["rel"]).read_text(encoding="utf-8"))
            for spec in checker.MODULE_SPECS
            if spec["mod"] != "CoAlignmentGrandUnification.VerifiedArithmeticBridge"
        ]
        files.append((
            "coalignment-grand-unification/CoAlignmentGrandUnification/VerifiedArithmeticBridge.lean",
            "namespace CoAlignmentGrandUnification\ntheorem pcgt_only_one : True := trivial\nend CoAlignmentGrandUnification\n",
        ))
        with self.assertRaisesRegex(RuntimeError, "Expected theorems missing"):
            checker.check_anti_drift_on_package(files)

    def test_20_rejects_pcgt_submodule_tampers(self) -> None:
        for fname, bad_body, err_re in (
            ("VerifiedArithmeticBridge.lean", "theorem pcgt_bad : True := by sorry\n", "Forbidden token"),
            ("VerifiedArithmeticBridge.lean", "import Mathlib.Data.Rat.Defs\ntheorem pcgt_bad : True := trivial\n", "Forbidden import"),
            ("VerifiedArithmeticBridge.lean", "theorem pcgt_bad : True := by native_decide\n", "Forbidden token"),
        ):
            with tempfile.TemporaryDirectory(prefix="_cagu_pcgt_", dir=str(HERE)) as td:
                p = _write_temp_lean(td, fname, bad_body)
                with self.assertRaisesRegex(RuntimeError, err_re):
                    checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_21_rejects_missing_expected_sssb_theorem(self) -> None:
        files = [
            (spec["rel"], (checker.LEAN_ROOT / spec["rel"]).read_text(encoding="utf-8"))
            for spec in checker.MODULE_SPECS
            if spec["mod"] != "CoAlignmentGrandUnification.StrategicStruggleSeamBridge"
        ]
        files.append((
            "coalignment-grand-unification/CoAlignmentGrandUnification/StrategicStruggleSeamBridge.lean",
            "namespace CoAlignmentGrandUnification\ntheorem sssb_only_one : True := trivial\nend CoAlignmentGrandUnification\n",
        ))
        with self.assertRaisesRegex(RuntimeError, "Expected theorems missing"):
            checker.check_anti_drift_on_package(files)

    def test_22_rejects_sssb_submodule_tampers(self) -> None:
        for fname, bad_body, err_re in (
            ("StrategicStruggleSeamBridge.lean", "theorem sssb_bad : True := by sorry\n", "Forbidden token"),
            ("StrategicStruggleSeamBridge.lean", "import Mathlib.Data.Nat.Basic\ntheorem sssb_bad : True := trivial\n", "Forbidden import"),
            ("StrategicStruggleSeamBridge.lean", "theorem sssb_bad : True := by native_decide\n", "Forbidden token"),
        ):
            with tempfile.TemporaryDirectory(prefix="_cagu_sssb_", dir=str(HERE)) as td:
                p = _write_temp_lean(td, fname, bad_body)
                with self.assertRaisesRegex(RuntimeError, err_re):
                    checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)


if __name__ == "__main__":
    unittest.main()
