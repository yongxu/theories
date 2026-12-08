#!/usr/bin/env python3
"""Static and live Lean 4 (-j1) negative tamper controls for BipolarOpenTower (strictly -O-safe)."""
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
import check_bipolar_open_tower as cbot  # noqa: E402


def _copy_pkg(dst: Path) -> None:
    (dst / "BipolarOpenTower").mkdir(parents=True, exist_ok=True)
    for _, rel_from_lean_root in cbot.MODULES:
        rel_in_pkg = rel_from_lean_root.split("/", 1)[1]
        shutil.copy2(HERE / rel_in_pkg, dst / rel_in_pkg)


def run_all_controls(
    pkg_dir: Path | None = None,
    lean_bin: str | None = None,
    becoming_oleans: Path | None = None,
) -> dict[str, str]:
    pkg_dir = pkg_dir or HERE
    lean_bin = lean_bin or cbot.find_lean_binary()
    becoming_oleans = becoming_oleans or cbot.find_becoming_olean_dir()
    results: dict[str, str] = {}

    # 1. Positive control: unmodified package passes cleanly with 0 axioms.
    pos = cbot.compile_and_audit(pkg_dir, lean_bin, becoming_oleans)
    results["positive_control"] = "passed" if not pos["errors"] else f"failed: {pos['errors']}"

    # 2. Tamper A: inject `sorry` into Core.lean (must be rejected by static scan and Lean).
    with tempfile.TemporaryDirectory(prefix="bot1_tamper_sorry_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        core = tdir / "BipolarOpenTower" / "Core.lean"
        core.write_text(
            core.read_text(encoding="utf-8")
            + "\nnamespace BipolarOpenTower\ntheorem tamper_sorry : False := by sorry\nend BipolarOpenTower\n",
            encoding="utf-8",
        )
        res = cbot.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_sorry_rejected"] = "passed" if res["errors"] else "failed: sorry accepted"

    # 3. Tamper B: inject custom `axiom` into GroupSliceDegeneration.lean (must be rejected).
    with tempfile.TemporaryDirectory(prefix="bot1_tamper_axiom_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        gsd = tdir / "BipolarOpenTower" / "GroupSliceDegeneration.lean"
        gsd.write_text(
            gsd.read_text(encoding="utf-8")
            + "\nnamespace BipolarOpenTower.GroupSlice\naxiom tamper_bad_ax : False\ntheorem tamper_uses_ax : False := tamper_bad_ax\nend BipolarOpenTower.GroupSlice\n",
            encoding="utf-8",
        )
        res = cbot.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_custom_axiom_rejected"] = "passed" if res["errors"] else "failed: custom axiom accepted"

    # 4. Tamper C: broken proof term in FourWallUnifiedCone.lean (must fail Lean compile).
    with tempfile.TemporaryDirectory(prefix="bot1_tamper_proof_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        fwc = tdir / "BipolarOpenTower" / "FourWallUnifiedCone.lean"
        fwc.write_text(
            fwc.read_text(encoding="utf-8")
            + "\nnamespace BipolarOpenTower.FourWall\ntheorem tamper_broken_type : True := Nat.zero\nend BipolarOpenTower.FourWall\n",
            encoding="utf-8",
        )
        res = cbot.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_broken_proof_rejected"] = "passed" if res["errors"] else "failed: type error accepted"

    # 5. Tamper D: absolute home-path leak check.
    with tempfile.TemporaryDirectory(prefix="bot1_tamper_path_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        root_f = tdir / "BipolarOpenTower.lean"
        root_f.write_text(
            root_f.read_text(encoding="utf-8")
            + f"\n-- {cbot.PATH_LEAK}secret_leak\n",
            encoding="utf-8",
        )
        res = cbot.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_path_leak_rejected"] = "passed" if res["errors"] else "failed: path leak accepted"

    # 6. Tamper E: inject `propext` usage into ApproximateSeatInvariance.lean (must be rejected by #print axioms).
    with tempfile.TemporaryDirectory(prefix="bot1_tamper_propext_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        asi = tdir / "BipolarOpenTower" / "ApproximateSeatInvariance.lean"
        asi.write_text(
            asi.read_text(encoding="utf-8")
            + "\nnamespace BipolarOpenTower.ApproxSeat\ntheorem tamper_propext_leak : (True ↔ True) → True = True := fun h => propext h\nend BipolarOpenTower.ApproxSeat\n",
            encoding="utf-8",
        )
        res = cbot.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_propext_rejected"] = "passed" if res["errors"] else "failed: propext accepted"

    # 7. Tamper F: inject `sorry` into PluralHarmonicNexus.lean (must be rejected).
    with tempfile.TemporaryDirectory(prefix="bot1_tamper_plural_nexus_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        phn = tdir / "BipolarOpenTower" / "PluralHarmonicNexus.lean"
        phn.write_text(
            phn.read_text(encoding="utf-8")
            + "\nnamespace BipolarOpenTower.PluralNexus\ntheorem tamper_phn_sorry : False := by sorry\nend BipolarOpenTower.PluralNexus\n",
            encoding="utf-8",
        )
        res = cbot.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_plural_nexus_sorry_rejected"] = "passed" if res["errors"] else "failed: sorry accepted"

    # 8. Tamper G: inject forbidden market word inside a comment in PluralHarmonicNexus.lean (must be rejected).
    with tempfile.TemporaryDirectory(prefix="bot1_tamper_market_comment_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        phn = tdir / "BipolarOpenTower" / "PluralHarmonicNexus.lean"
        phn.write_text(
            phn.read_text(encoding="utf-8")
            + "\n-- forbidden market word inside comment\n",
            encoding="utf-8",
        )
        res = cbot.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_plural_nexus_market_word_rejected"] = "passed" if res["errors"] else "failed: market word comment accepted"

    # 9. Tamper H: inject `native_decide` into PluralFoundations.lean (must be rejected).
    with tempfile.TemporaryDirectory(prefix="bot1_tamper_plural_foundations_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        pf = tdir / "BipolarOpenTower" / "PluralFoundations.lean"
        pf.write_text(
            pf.read_text(encoding="utf-8")
            + "\nnamespace BipolarOpenTower.PluralFoundations\ntheorem phn2_tamper_native_decide : True := by native_decide\nend BipolarOpenTower.PluralFoundations\n",
            encoding="utf-8",
        )
        res = cbot.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_plural_foundations_native_decide_rejected"] = "passed" if res["errors"] else "failed: native_decide accepted"

    return results


class BipolarOpenTowerTamperTests(unittest.TestCase):
    def test_all_tamper_controls_pass(self) -> None:
        res = run_all_controls()
        for name, verdict in res.items():
            self.assertEqual(verdict, "passed", f"{name}: {verdict}")


if __name__ == "__main__":
    unittest.main()
