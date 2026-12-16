#!/usr/bin/env python3
"""Static and live Lean 4 (-j1) negative tamper controls for UnificationFrontiers (strictly -O-safe)."""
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
import check_unification_frontiers as cuf  # noqa: E402


def _copy_pkg(dst: Path) -> None:
    (dst / "UnificationFrontiers").mkdir(parents=True, exist_ok=True)
    for _, rel_from_lean_root in cuf.MODULES:
        rel_in_pkg = rel_from_lean_root.split("/", 1)[1]
        shutil.copy2(HERE / rel_in_pkg, dst / rel_in_pkg)


def _has_error(res: dict, needle: str) -> bool:
    return any(needle in err for err in res["errors"])


def run_all_controls(
    pkg_dir: Path | None = None,
    lean_bin: str | None = None,
    becoming_oleans: Path | None = None,
) -> dict[str, str]:
    pkg_dir = pkg_dir or HERE
    lean_bin = lean_bin or cuf.find_lean_binary()
    becoming_oleans = becoming_oleans or cuf.find_becoming_olean_dir()
    results: dict[str, str] = {}

    # 1. Positive control: unmodified package passes cleanly with 0 axioms.
    pos = cuf.compile_and_audit(pkg_dir, lean_bin, becoming_oleans)
    results["positive_control"] = "passed" if not pos["errors"] else f"failed: {pos['errors']}"

    # 2. Tamper A: inject `sorry` into NonlinearEvalDeception.lean.
    with tempfile.TemporaryDirectory(prefix="uf1_tamper_sorry_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        target = tdir / "UnificationFrontiers" / "NonlinearEvalDeception.lean"
        target.write_text(
            target.read_text(encoding="utf-8")
            + "\nnamespace UnificationFrontiers.NonlinearDeception\ntheorem tamper_sorry : False := by sorry\nend UnificationFrontiers.NonlinearDeception\n",
            encoding="utf-8",
        )
        res = cuf.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_sorry_rejected"] = "passed" if _has_error(res, "sorry") else f"failed: {res['errors']}"

    # 3. Tamper B: inject custom `axiom` into IndividuationAndEmergence.lean.
    with tempfile.TemporaryDirectory(prefix="uf1_tamper_axiom_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        target = tdir / "UnificationFrontiers" / "IndividuationAndEmergence.lean"
        target.write_text(
            target.read_text(encoding="utf-8")
            + "\nnamespace UnificationFrontiers.IndividuationEmergence\naxiom tamper_bad_ax : False\ntheorem tamper_uses_ax : False := tamper_bad_ax\nend UnificationFrontiers.IndividuationEmergence\n",
            encoding="utf-8",
        )
        res = cuf.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_custom_axiom_rejected"] = (
            "passed" if _has_error(res, "forbidden axiom") else f"failed: {res['errors']}"
        )

    # 4. Tamper C: inject `propext` usage (caught by live #print axioms audit).
    with tempfile.TemporaryDirectory(prefix="uf1_tamper_propext_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        target = tdir / "UnificationFrontiers" / "NonlinearEvalDeception.lean"
        target.write_text(
            target.read_text(encoding="utf-8")
            + "\nnamespace UnificationFrontiers.NonlinearDeception\ntheorem tamper_propext_leak : (True ↔ True) → True = True := fun h => propext h\nend UnificationFrontiers.NonlinearDeception\n",
            encoding="utf-8",
        )
        res = cuf.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_propext_rejected"] = (
            "passed" if _has_error(res, "propext") else f"failed: {res['errors']}"
        )

    # 5. Tamper D: inject `Quot.sound` usage (caught by live #print axioms audit).
    with tempfile.TemporaryDirectory(prefix="uf1_tamper_quotsound_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        target = tdir / "UnificationFrontiers" / "IndividuationAndEmergence.lean"
        target.write_text(
            target.read_text(encoding="utf-8")
            + "\nnamespace UnificationFrontiers.IndividuationEmergence\ntheorem tamper_quot_sound_leak : Quot.mk (fun (_ _ : Nat) => True) 0 = Quot.mk (fun (_ _ : Nat) => True) 1 := Quot.sound trivial\nend UnificationFrontiers.IndividuationEmergence\n",
            encoding="utf-8",
        )
        res = cuf.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_quot_sound_rejected"] = (
            "passed" if _has_error(res, "Quot.sound") else f"failed: {res['errors']}"
        )

    # 6. Tamper E: inject `Classical.choice` usage (caught by live #print axioms audit).
    with tempfile.TemporaryDirectory(prefix="uf1_tamper_choice_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        target = tdir / "UnificationFrontiers" / "RelationalNecessity.lean"
        target.write_text(
            target.read_text(encoding="utf-8")
            + "\nnamespace UnificationFrontiers.RelationalNecessity\nnoncomputable def tamper_classical_choice_leak : Nat := Classical.choice ⟨0⟩\nend UnificationFrontiers.RelationalNecessity\n",
            encoding="utf-8",
        )
        res = cuf.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_classical_choice_rejected"] = (
            "passed" if _has_error(res, "Classical.choice") else f"failed: {res['errors']}"
        )

    # 7. Tamper F: inject MARKET_WORDS in declaration name.
    with tempfile.TemporaryDirectory(prefix="uf1_tamper_market_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        target = tdir / "UnificationFrontiers.lean"
        target.write_text(
            target.read_text(encoding="utf-8")
            + "\nnamespace UnificationFrontiers\ntheorem tamper_market_budget_check : True := trivial\nend UnificationFrontiers\n",
            encoding="utf-8",
        )
        res = cuf.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_market_words_rejected"] = (
            "passed" if _has_error(res, "forbidden market words") else f"failed: {res['errors']}"
        )

    # 8. Tamper G: inject absolute home-directory path leak.
    with tempfile.TemporaryDirectory(prefix="uf1_tamper_path_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        target = tdir / "UnificationFrontiers.lean"
        target.write_text(
            target.read_text(encoding="utf-8")
            + f"\n-- {cuf.PATH_LEAK}secret_leak\n",
            encoding="utf-8",
        )
        res = cuf.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_path_leak_rejected"] = (
            "passed" if _has_error(res, "path leak") else f"failed: {res['errors']}"
        )

    # 9. Tamper H: broken proof term in ScopeOrderFourWallFold.lean (must fail Lean compile).
    with tempfile.TemporaryDirectory(prefix="uf1_tamper_proof_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        target = tdir / "UnificationFrontiers" / "ScopeOrderFourWallFold.lean"
        target.write_text(
            target.read_text(encoding="utf-8")
            + "\nnamespace UnificationFrontiers.ScopeOrderFold\ntheorem tamper_broken_type : True := Nat.zero\nend UnificationFrontiers.ScopeOrderFold\n",
            encoding="utf-8",
        )
        res = cuf.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_broken_proof_rejected"] = (
            "passed" if _has_error(res, "Lean compile failed") else f"failed: {res['errors']}"
        )

    # 10. Tamper I: Gate 3c `firewall` substring in declaration name.
    with tempfile.TemporaryDirectory(prefix="uf1_tamper_firewall_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        target = tdir / "UnificationFrontiers.lean"
        target.write_text(
            target.read_text(encoding="utf-8")
            + "\nnamespace UnificationFrontiers\ntheorem tamper_dummy_firewall : True := trivial\nend UnificationFrontiers\n",
            encoding="utf-8",
        )
        res = cuf.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_firewall_name_rejected"] = (
            "passed" if _has_error(res, "Gate 3c") else f"failed: {res['errors']}"
        )

    # 11. Tamper J (UF2): custom axiom in DynamicCutCore.lean.
    with tempfile.TemporaryDirectory(prefix="uf2_tamper_core_axiom_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        target = tdir / "UnificationFrontiers" / "DynamicCutCore.lean"
        target.write_text(
            target.read_text(encoding="utf-8")
            + "\nnamespace UnificationFrontiers.DynamicCutCore\naxiom dc_tamper_ax : False\ntheorem dc_tamper_uses : False := dc_tamper_ax\nend UnificationFrontiers.DynamicCutCore\n",
            encoding="utf-8",
        )
        res = cuf.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_uf2_core_axiom_rejected"] = (
            "passed" if _has_error(res, "forbidden axiom") else f"failed: {res['errors']}"
        )

    # 12. Tamper K (UF2): `sorry` in CoupledCutReconfiguration.lean (Domain 1).
    with tempfile.TemporaryDirectory(prefix="uf2_tamper_d1_sorry_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        target = tdir / "UnificationFrontiers" / "CoupledCutReconfiguration.lean"
        target.write_text(
            target.read_text(encoding="utf-8")
            + "\nnamespace UnificationFrontiers.CoupledCutReconfiguration\ntheorem dc1_tamper_sorry : False := by sorry\nend UnificationFrontiers.CoupledCutReconfiguration\n",
            encoding="utf-8",
        )
        res = cuf.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_uf2_d1_sorry_rejected"] = (
            "passed" if _has_error(res, "sorry") else f"failed: {res['errors']}"
        )

    # 13. Tamper L (UF2): `private` declaration in MetabolicHistoricityAndRenewal.lean (Domain 2).
    with tempfile.TemporaryDirectory(prefix="uf2_tamper_d2_private_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        target = tdir / "UnificationFrontiers" / "MetabolicHistoricityAndRenewal.lean"
        target.write_text(
            target.read_text(encoding="utf-8")
            + "\nnamespace UnificationFrontiers.MetabolicHistoricityAndRenewal\nprivate theorem dc2_tamper_priv : True := trivial\nend UnificationFrontiers.MetabolicHistoricityAndRenewal\n",
            encoding="utf-8",
        )
        res = cuf.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_uf2_d2_private_rejected"] = (
            "passed" if _has_error(res, "forbidden private declaration") else f"failed: {res['errors']}"
        )

    # 14. Tamper M (UF2): broken proof term in SpatialDampingAndLocality.lean (Domain 3).
    with tempfile.TemporaryDirectory(prefix="uf2_tamper_d3_proof_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        target = tdir / "UnificationFrontiers" / "SpatialDampingAndLocality.lean"
        target.write_text(
            target.read_text(encoding="utf-8")
            + "\nnamespace UnificationFrontiers.SpatialDampingAndLocality\ntheorem dc3_tamper_broken : True := Nat.zero\nend UnificationFrontiers.SpatialDampingAndLocality\n",
            encoding="utf-8",
        )
        res = cuf.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_uf2_d3_broken_proof_rejected"] = (
            "passed" if _has_error(res, "Lean compile failed") else f"failed: {res['errors']}"
        )

    # 15. Tamper N (UF2): disallowed non-Init/Mathlib import in PowerAsymmetryAndTransitionBarriers.lean (Domain 4).
    with tempfile.TemporaryDirectory(prefix="uf2_tamper_d4_import_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        target = tdir / "UnificationFrontiers" / "PowerAsymmetryAndTransitionBarriers.lean"
        target.write_text(
            "import Mathlib.Data.Nat.Basic\n" + target.read_text(encoding="utf-8"),
            encoding="utf-8",
        )
        res = cuf.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_uf2_d4_disallowed_import_rejected"] = (
            "passed" if _has_error(res, "disallowed non-Init/Becoming import") else f"failed: {res['errors']}"
        )

    # 16. Tamper O (UF2): MARKET_WORDS in EmpiricalSeamDiscovery.lean (Domain 5).
    with tempfile.TemporaryDirectory(prefix="uf2_tamper_d5_market_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        target = tdir / "UnificationFrontiers" / "EmpiricalSeamDiscovery.lean"
        target.write_text(
            target.read_text(encoding="utf-8")
            + "\nnamespace UnificationFrontiers.EmpiricalSeamDiscovery\ntheorem dc5_tamper_budget_check : True := trivial\nend UnificationFrontiers.EmpiricalSeamDiscovery\n",
            encoding="utf-8",
        )
        res = cuf.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_uf2_d5_market_word_rejected"] = (
            "passed" if _has_error(res, "forbidden market words") else f"failed: {res['errors']}"
        )

    # 17. Tamper P (UF2): Gate 3b pure n>=4 tuple-conjunction theorem in UnificationFrontiers.lean.
    with tempfile.TemporaryDirectory(prefix="uf2_tamper_gate3b_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        target = tdir / "UnificationFrontiers.lean"
        target.write_text(
            target.read_text(encoding="utf-8")
            + "\nnamespace UnificationFrontiers\ntheorem uf2_tamper_pure_tuple : True ∧ True ∧ True ∧ True := ⟨trivial, trivial, trivial, trivial⟩\nend UnificationFrontiers\n",
            encoding="utf-8",
        )
        res = cuf.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_uf2_gate3b_tuple_rejected"] = (
            "passed" if _has_error(res, "Gate 3b") else f"failed: {res['errors']}"
        )

    return results


class UnificationFrontiersTamperTests(unittest.TestCase):
    def test_all_tamper_controls_pass(self) -> None:
        res = run_all_controls()
        for name, verdict in res.items():
            self.assertEqual(verdict, "passed", f"{name}: {verdict}")


if __name__ == "__main__":
    unittest.main()
