#!/usr/bin/env python3
"""Static and live Lean 4 (-j1) negative tamper controls for TransitionGluingSplit (strictly -O-safe)."""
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
import check_transition_gluing_split as ctgs  # noqa: E402


def _copy_pkg(dst: Path) -> None:
    (dst / "TransitionGluingSplit").mkdir(parents=True, exist_ok=True)
    for _, rel_from_lean_root in ctgs.MODULES:
        rel_in_pkg = rel_from_lean_root.split("/", 1)[1]
        shutil.copy2(HERE / rel_in_pkg, dst / rel_in_pkg)


def run_all_controls(
    pkg_dir: Path | None = None,
    lean_bin: str | None = None,
    becoming_oleans: Path | None = None,
) -> dict[str, str]:
    pkg_dir = pkg_dir or HERE
    lean_bin = lean_bin or ctgs.find_lean_binary()
    becoming_oleans = becoming_oleans or ctgs.find_becoming_olean_dir()
    results: dict[str, str] = {}

    # 1. Positive control: unmodified package passes cleanly with 0 axioms.
    pos = ctgs.compile_and_audit(pkg_dir, lean_bin, becoming_oleans)
    results["positive_control"] = "passed" if not pos["errors"] else f"failed: {pos['errors']}"

    # 2. Tamper A: inject `sorry` into GluingSplit.lean (must be rejected).
    with tempfile.TemporaryDirectory(prefix="tgs1_tamper_sorry_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        gs = tdir / "TransitionGluingSplit" / "GluingSplit.lean"
        gs.write_text(
            gs.read_text(encoding="utf-8")
            + "\nnamespace TransitionGluingSplit.GluingSplit\ntheorem tamper_sorry : False := by sorry\nend TransitionGluingSplit.GluingSplit\n",
            encoding="utf-8",
        )
        res = ctgs.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_sorry_rejected"] = "passed" if res["errors"] else "failed: sorry accepted"

    # 3. Tamper B: inject custom `axiom` into IrreversibleMonoid.lean (must be rejected).
    with tempfile.TemporaryDirectory(prefix="tgs1_tamper_axiom_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        im = tdir / "TransitionGluingSplit" / "IrreversibleMonoid.lean"
        im.write_text(
            im.read_text(encoding="utf-8")
            + "\nnamespace TransitionGluingSplit.IrreversibleMonoid\naxiom tamper_bad_ax : False\ntheorem tamper_uses_ax : False := tamper_bad_ax\nend TransitionGluingSplit.IrreversibleMonoid\n",
            encoding="utf-8",
        )
        res = ctgs.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_custom_axiom_rejected"] = "passed" if res["errors"] else "failed: custom axiom accepted"

    # 4. Tamper C: broken proof term in UnattainedOptimum.lean (must fail Lean compile).
    with tempfile.TemporaryDirectory(prefix="tgs1_tamper_proof_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        uo = tdir / "TransitionGluingSplit" / "UnattainedOptimum.lean"
        uo.write_text(
            uo.read_text(encoding="utf-8")
            + "\nnamespace TransitionGluingSplit.UnattainedOptimum\ntheorem tamper_broken_type : True := Nat.zero\nend TransitionGluingSplit.UnattainedOptimum\n",
            encoding="utf-8",
        )
        res = ctgs.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_broken_proof_rejected"] = "passed" if res["errors"] else "failed: type error accepted"

    # 5. Tamper D: absolute home-path leak check.
    with tempfile.TemporaryDirectory(prefix="tgs1_tamper_path_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        root_f = tdir / "TransitionGluingSplit.lean"
        root_f.write_text(
            root_f.read_text(encoding="utf-8")
            + f"\n-- {ctgs.PATH_LEAK}secret_leak\n",
            encoding="utf-8",
        )
        res = ctgs.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_path_leak_rejected"] = "passed" if res["errors"] else "failed: path leak accepted"

    # 6. Tamper E: inject `propext` usage into AntisymmetricProbe.lean (must be rejected by #print axioms).
    with tempfile.TemporaryDirectory(prefix="tgs1_tamper_propext_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        ap = tdir / "TransitionGluingSplit" / "AntisymmetricProbe.lean"
        ap.write_text(
            ap.read_text(encoding="utf-8")
            + "\nnamespace TransitionGluingSplit.AntisymmetricProbe\ntheorem tamper_propext_leak : (True ↔ True) → True = True := fun h => propext h\nend TransitionGluingSplit.AntisymmetricProbe\n",
            encoding="utf-8",
        )
        res = ctgs.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_propext_rejected"] = "passed" if res["errors"] else "failed: propext accepted"

    # 7. Tamper F: inject `Classical.choice` usage into GluingSplit.lean (must be rejected by #print axioms).
    with tempfile.TemporaryDirectory(prefix="tgs1_tamper_choice_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        gs = tdir / "TransitionGluingSplit" / "GluingSplit.lean"
        gs.write_text(
            gs.read_text(encoding="utf-8")
            + "\nnamespace TransitionGluingSplit.GluingSplit\ntheorem tamper_classical_choice_leak : Nonempty Nat := ⟨Classical.choice ⟨0⟩⟩\nend TransitionGluingSplit.GluingSplit\n",
            encoding="utf-8",
        )
        res = ctgs.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_classical_choice_rejected"] = "passed" if res["errors"] else "failed: Classical.choice accepted"

    # 8. Tamper G: inject `native_decide` into UnattainedOptimum.lean (must be rejected).
    with tempfile.TemporaryDirectory(prefix="tgs1_tamper_native_decide_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        uo = tdir / "TransitionGluingSplit" / "UnattainedOptimum.lean"
        uo.write_text(
            uo.read_text(encoding="utf-8")
            + "\nnamespace TransitionGluingSplit.UnattainedOptimum\ntheorem tamper_native_decide : True := by native_decide\nend TransitionGluingSplit.UnattainedOptimum\n",
            encoding="utf-8",
        )
        res = ctgs.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_native_decide_rejected"] = "passed" if res["errors"] else "failed: native_decide accepted"

    # 9. Tamper H: inject forbidden market word inside a comment in IrreversibleMonoid.lean (must be rejected).
    with tempfile.TemporaryDirectory(prefix="tgs1_tamper_market_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        im = tdir / "TransitionGluingSplit" / "IrreversibleMonoid.lean"
        im.write_text(
            im.read_text(encoding="utf-8")
            + "\n-- forbidden market word inside comment\n",
            encoding="utf-8",
        )
        res = ctgs.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_market_word_rejected"] = "passed" if res["errors"] else "failed: market word accepted"

    return results


class TransitionGluingSplitTamperTests(unittest.TestCase):
    def test_all_tamper_controls_pass(self) -> None:
        res = run_all_controls()
        for name, verdict in res.items():
            self.assertEqual(verdict, "passed", f"{name}: {verdict}")


if __name__ == "__main__":
    unittest.main()
