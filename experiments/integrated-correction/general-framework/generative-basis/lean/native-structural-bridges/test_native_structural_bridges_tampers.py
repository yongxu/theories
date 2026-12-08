#!/usr/bin/env python3
"""Static and live Lean 4 (-j1) negative tamper controls for NativeStructuralBridges."""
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
import check_native_structural_bridges as cnsb  # noqa: E402


def _copy_pkg(dst: Path) -> None:
    shutil.copytree(HERE / "NativeStructuralBridges", dst / "NativeStructuralBridges")
    shutil.copy2(HERE / "NativeStructuralBridges.lean", dst / "NativeStructuralBridges.lean")
    shutil.copy2(HERE / "Challenge.lean.template", dst / "Challenge.lean.template")


def run_all_controls(
    pkg_dir: Path | None = None,
    lean_bin: str | None = None,
    becoming_oleans: Path | None = None,
) -> dict[str, str]:
    pkg_dir = pkg_dir or HERE
    lean_bin = lean_bin or cnsb.find_lean_binary()
    becoming_oleans = becoming_oleans or cnsb.find_becoming_olean_dir()
    results: dict[str, str] = {}

    pos = cnsb.compile_and_audit(pkg_dir, lean_bin, becoming_oleans)
    results["positive_control"] = "passed" if not pos["errors"] else f"failed: {pos['errors']}"

    with tempfile.TemporaryDirectory(prefix="afp2_tamper_sorry_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        f = tdir / "NativeStructuralBridges.lean"
        f.write_text(f.read_text(encoding="utf-8") + "\ntheorem tamper_sorry : False := by sorry\n", encoding="utf-8")
        res = cnsb.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_sorry_rejected"] = "passed" if res["errors"] else "failed: sorry accepted"

    with tempfile.TemporaryDirectory(prefix="afp2_tamper_axiom_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        f = tdir / "NativeStructuralBridges.lean"
        f.write_text(
            f.read_text(encoding="utf-8") + "\naxiom tamper_ax : False\ntheorem tamper_use : False := tamper_ax\n",
            encoding="utf-8",
        )
        res = cnsb.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_custom_axiom_rejected"] = "passed" if res["errors"] else "failed: axiom accepted"

    with tempfile.TemporaryDirectory(prefix="afp2_tamper_propext_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        f = tdir / "NativeStructuralBridges.lean"
        f.write_text(
            f.read_text(encoding="utf-8")
            + "\ntheorem tamper_propext_leak : (True ↔ True) → True = True := fun h => propext h\n",
            encoding="utf-8",
        )
        res = cnsb.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_propext_rejected"] = "passed" if res["errors"] else "failed: propext accepted"

    with tempfile.TemporaryDirectory(prefix="afp2_tamper_sig_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        c = tdir / "Challenge.lean.template"
        c.write_text(
            c.read_text(encoding="utf-8").replace("nsb_vp_ne_vnp_not_entails_p_ne_np", "nsb_tampered_theorem_name")
            + "\ntheorem tamper_extra : True := by sorry\n",
            encoding="utf-8",
        )
        res = cnsb.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_signature_mismatch_rejected"] = "passed" if res["errors"] else "failed: mismatch accepted"

    with tempfile.TemporaryDirectory(prefix="afp2_tamper_market_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        f = tdir / "NativeStructuralBridges.lean"
        f.write_text(f.read_text(encoding="utf-8") + "\n-- forbidden market word\n", encoding="utf-8")
        res = cnsb.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_market_word_rejected"] = "passed" if res["errors"] else "failed: market word accepted"

    return results


class NativeStructuralBridgesTamperTest(unittest.TestCase):
    def test_all_tamper_controls(self) -> None:
        out = run_all_controls()
        for k, v in out.items():
            self.assertEqual(v, "passed", f"{k}: {v}")


if __name__ == "__main__":
    unittest.main()
