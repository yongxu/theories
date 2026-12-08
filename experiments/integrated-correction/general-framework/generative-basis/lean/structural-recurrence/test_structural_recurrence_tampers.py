#!/usr/bin/env python3
"""Static and live Lean 4 (-j1) negative tamper controls for StructuralRecurrence (strictly -O-safe)."""
from __future__ import annotations

from pathlib import Path
import shutil
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
import check_structural_recurrence as csr  # noqa: E402


def _copy_pkg(dst: Path) -> None:
    (dst / "StructuralRecurrence").mkdir(parents=True, exist_ok=True)
    for _, rel_from_lean_root in csr.MODULES:
        rel_in_pkg = rel_from_lean_root.split("/", 1)[1]
        shutil.copy2(HERE / rel_in_pkg, dst / rel_in_pkg)


def run_all_controls(
    pkg_dir: Path | None = None,
    lean_bin: str | None = None,
    becoming_oleans: Path | None = None,
) -> dict[str, str]:
    pkg_dir = pkg_dir or HERE
    lean_bin = lean_bin or csr.find_lean_binary()
    becoming_oleans = becoming_oleans or csr.find_becoming_olean_dir()
    results: dict[str, str] = {}

    # 1. Positive control: unmodified package passes cleanly with 0 axioms.
    pos = csr.compile_and_audit(pkg_dir, lean_bin, becoming_oleans)
    results["positive_control"] = "passed" if not pos["errors"] else f"failed: {pos['errors']}"

    # 2. Tamper A: inject `sorry` into Core.lean (must be rejected by static scan and Lean).
    with tempfile.TemporaryDirectory(prefix="sr2_tamper_sorry_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        core = tdir / "StructuralRecurrence" / "Core.lean"
        core.write_text(
            core.read_text(encoding="utf-8")
            + "\ntheorem tamper_sorry : False := by sorry\n",
            encoding="utf-8",
        )
        res = csr.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_sorry_rejected"] = "passed" if res["errors"] else "failed: sorry accepted"

    # 3. Tamper B: inject custom `axiom` into Core.lean (must be rejected by scan & #print axioms).
    with tempfile.TemporaryDirectory(prefix="sr2_tamper_axiom_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        core = tdir / "StructuralRecurrence" / "Core.lean"
        core.write_text(
            core.read_text(encoding="utf-8")
            + "\nnamespace StructuralRecurrence\naxiom tamper_bad_ax : False\ntheorem tamper_uses_ax : False := tamper_bad_ax\nend StructuralRecurrence\n",
            encoding="utf-8",
        )
        res = csr.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_custom_axiom_rejected"] = "passed" if res["errors"] else "failed: custom axiom accepted"

    # 4. Tamper C: broken proof term in Witnesses.lean (must fail Lean compile).
    with tempfile.TemporaryDirectory(prefix="sr2_tamper_proof_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        wit = tdir / "StructuralRecurrence" / "Witnesses.lean"
        wit.write_text(
            wit.read_text(encoding="utf-8")
            + "\nnamespace StructuralRecurrence.Witnesses\ntheorem tamper_broken_type : True := Nat.zero\nend StructuralRecurrence.Witnesses\n",
            encoding="utf-8",
        )
        res = csr.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_broken_proof_rejected"] = "passed" if res["errors"] else "failed: type error accepted"

    # 5. Tamper D: absolute home-path leak check.
    with tempfile.TemporaryDirectory(prefix="sr2_tamper_path_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        root_f = tdir / "StructuralRecurrence.lean"
        root_f.write_text(
            root_f.read_text(encoding="utf-8")
            + f"\n-- {csr.PATH_LEAK}secret_leak\n",
            encoding="utf-8",
        )
        res = csr.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_path_leak_rejected"] = "passed" if res["errors"] else "failed: path leak accepted"

    # 6. Tamper E: inject `propext` usage into FullPictureBridge.lean (must be rejected by #print axioms).
    with tempfile.TemporaryDirectory(prefix="sr2_tamper_propext_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        fpb = tdir / "StructuralRecurrence" / "FullPictureBridge.lean"
        fpb.write_text(
            fpb.read_text(encoding="utf-8")
            + "\nnamespace StructuralRecurrence.FullPictureBridge\ntheorem tamper_propext_leak : (True ↔ True) → True = True := fun h => propext h\nend StructuralRecurrence.FullPictureBridge\n",
            encoding="utf-8",
        )
        res = csr.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_propext_rejected"] = "passed" if res["errors"] else "failed: propext accepted"

    # 7. Tamper F: inject `Quot.sound` usage into RoleEquivalence.lean (must be rejected by #print axioms).
    with tempfile.TemporaryDirectory(prefix="sr3_tamper_quot_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        re_file = tdir / "StructuralRecurrence" / "RoleEquivalence.lean"
        re_file.write_text(
            re_file.read_text(encoding="utf-8")
            + "\nnamespace StructuralRecurrence\ntheorem tamper_quot_leak : Quot.mk (fun _ _ : Bool => True) true = Quot.mk _ false := Quot.sound trivial\nend StructuralRecurrence\n",
            encoding="utf-8",
        )
        res = csr.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_quot_sound_rejected"] = "passed" if res["errors"] else "failed: Quot.sound accepted"

    # 8. Tamper G: inject `Classical.choice` usage into DynamicalVitality.lean (must be rejected by #print axioms).
    with tempfile.TemporaryDirectory(prefix="sr3_tamper_classical_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        dv_file = tdir / "StructuralRecurrence" / "DynamicalVitality.lean"
        dv_file.write_text(
            dv_file.read_text(encoding="utf-8")
            + "\nnamespace StructuralRecurrence\ntheorem tamper_classical_leak (P : Prop) : P ∨ ¬ P := Classical.em P\nend StructuralRecurrence\n",
            encoding="utf-8",
        )
        res = csr.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_classical_choice_rejected"] = "passed" if res["errors"] else "failed: Classical.choice accepted"

    # 9. Tamper H: synthetic shell regression and market-word static scan controls.
    shell_scan = csr.scan_module(
        "structural-recurrence/StructuralRecurrence/VitalitySpectrum.lean",
        "-- AI-written\ntheorem tamper_shell : True := let _ := ⟨True, False⟩; trivial\n",
    )
    results["tamper_shell_regression_rejected"] = (
        "passed" if shell_scan["errors"] else "failed: synthetic shell accepted"
    )
    market_scan = csr.scan_module(
        "structural-recurrence/StructuralRecurrence/DynamicalVitality.lean",
        "-- AI-written\ndef tamper_market_price : Nat := 0\n",
    )
    results["tamper_market_word_rejected"] = (
        "passed" if market_scan["errors"] else "failed: market word accepted"
    )

    # 10. Tamper I: Core forbidding Mathlib/Dynamics imports; Dynamics forbidding OperationalSpace.DonskerVaradhan & custom axioms.
    core_mathlib_scan = csr.scan_module(
        "structural-recurrence/StructuralRecurrence/Core.lean",
        "-- AI-written\nimport Mathlib.Tactic\ntheorem t : True := trivial\n",
    )
    results["tamper_core_mathlib_import_rejected"] = (
        "passed" if core_mathlib_scan["errors"] else "failed: core Mathlib import accepted"
    )
    core_dyn_scan = csr.scan_module(
        "structural-recurrence/StructuralRecurrence/Core.lean",
        "-- AI-written\nimport StructuralRecurrenceDynamics\ntheorem t : True := trivial\n",
    )
    results["tamper_core_dynamics_import_rejected"] = (
        "passed" if core_dyn_scan["errors"] else "failed: core Dynamics import accepted"
    )
    with tempfile.TemporaryDirectory(dir=str(pkg_dir)) as td:
        p_dv = Path(td) / "StaleDV.lean"
        p_dv.write_text("-- AI-written\nimport OperationalSpace.DonskerVaradhan\ntheorem t : True := trivial\n", encoding="utf-8")
        try:
            csr.scan_dynamics_source(p_dv)
            results["tamper_dynamics_stale_dv_rejected"] = "failed: OperationalSpace.DonskerVaradhan accepted"
        except RuntimeError:
            results["tamper_dynamics_stale_dv_rejected"] = "passed"

        p_ax = Path(td) / "DynAx.lean"
        p_ax.write_text("-- AI-written\naxiom bogusDynAx : False\ntheorem bogusDyn : False := bogusDynAx\n", encoding="utf-8")
        try:
            csr.compile_and_audit_dynamics_module(
                p_ax,
                "DynAx",
                allowed_authored=csr.STANDARD_AXIOMS,
                allowed_compiler=csr.STANDARD_AXIOMS,
                forbidden_imports=csr.DYNAMICS_FORBIDDEN_IMPORTS,
                expected_theorems=frozenset({"bogusDyn"}),
                lean_bin=lean_bin,
                extra_lean_paths=csr.discover_lean_paths(),
            )
            results["tamper_dynamics_custom_axiom_rejected"] = "failed: custom axiom accepted"
        except RuntimeError:
            results["tamper_dynamics_custom_axiom_rejected"] = "passed"

    return results


class StructuralRecurrenceTamperTests(unittest.TestCase):
    def test_all_tamper_controls_pass(self) -> None:
        res = run_all_controls()
        for name, verdict in res.items():
            self.assertEqual(verdict, "passed", f"{name}: {verdict}")


if __name__ == "__main__":
    unittest.main()
