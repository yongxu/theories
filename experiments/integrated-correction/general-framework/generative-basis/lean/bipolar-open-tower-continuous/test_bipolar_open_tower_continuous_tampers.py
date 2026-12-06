#!/usr/bin/env python3
"""Static and live Lean 4 (-j1) negative tamper controls for BipolarOpenTowerContinuous (strictly -B -O safe)."""
from __future__ import annotations

import argparse
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
import check_bipolar_open_tower_continuous as checker  # noqa: E402


def _copy_pkg(dst: Path) -> None:
    (dst / "BipolarOpenTowerContinuous").mkdir(parents=True, exist_ok=True)
    for _, rel_from_lean_root in checker.MODULES:
        rel_in_pkg = rel_from_lean_root.split("/", 1)[1]
        shutil.copy2(HERE / rel_in_pkg, dst / rel_in_pkg)


def run_static_controls(pkg_dir: Path | None = None) -> dict[str, str]:
    """Run static tamper controls without invoking Lean (EXACT_LEAN=0 safe)."""
    pkg_dir = pkg_dir or HERE
    results: dict[str, str] = {}

    pos = checker.scan_package(pkg_dir, check_python_files=(pkg_dir == HERE))
    results["static_positive_control"] = "passed" if not pos["errors"] else f"failed: {pos['errors']}"

    with tempfile.TemporaryDirectory(prefix="bot2_static_sorry_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        f = tdir / "BipolarOpenTowerContinuous" / "OperationalSeatTube.lean"
        f.write_text(f.read_text(encoding="utf-8") + "\ntheorem tamper_sorry : False := by sorry\n", encoding="utf-8")
        res = checker.scan_package(tdir, check_python_files=False)
        results["static_tamper_sorry_rejected"] = "passed" if res["errors"] else "failed: sorry accepted"

    with tempfile.TemporaryDirectory(prefix="bot2_static_axiom_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        f = tdir / "BipolarOpenTowerContinuous" / "ContinuousFourWallCone.lean"
        f.write_text(
            f.read_text(encoding="utf-8")
            + "\nnamespace BipolarOpenTowerContinuous.FourWall\naxiom tamper_bad_ax : False\nend BipolarOpenTowerContinuous.FourWall\n",
            encoding="utf-8",
        )
        res = checker.scan_package(tdir, check_python_files=False)
        results["static_tamper_custom_axiom_rejected"] = "passed" if res["errors"] else "failed: axiom accepted"

    with tempfile.TemporaryDirectory(prefix="bot2_static_path_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        f = tdir / "BipolarOpenTowerContinuous.lean"
        f.write_text(f.read_text(encoding="utf-8") + f"\n-- {checker.PATH_LEAK}secret_leak\n", encoding="utf-8")
        res = checker.scan_package(tdir, check_python_files=False)
        results["static_tamper_path_leak_rejected"] = "passed" if res["errors"] else "failed: path leak accepted"

    return results


def run_all_controls(
    pkg_dir: Path | None = None,
    lean_bin: str | None = None,
    main_lean: Path | None = None,
) -> dict[str, str]:
    """Run all 5 live Lean + static negative tamper controls (after `[SLOT GRANTED]`)."""
    pkg_dir = pkg_dir or HERE
    lean_bin = lean_bin or checker.find_lean_binary()
    main_lean = main_lean or checker.resolve_main_lean_dir()
    results: dict[str, str] = {}

    # 1. Positive control: unmodified package compiles cleanly with Std 3 axioms only.
    pos = checker.compile_and_audit(pkg_dir, lean_bin=lean_bin, main_lean=main_lean)
    results["positive_control"] = "passed" if not pos["errors"] else f"failed: {pos['errors']}"

    # 2. Tamper A: inject `sorry` into OperationalSeatTube.lean.
    with tempfile.TemporaryDirectory(prefix="bot2_tamper_sorry_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        f = tdir / "BipolarOpenTowerContinuous" / "OperationalSeatTube.lean"
        f.write_text(
            f.read_text(encoding="utf-8")
            + "\nnamespace BipolarOpenTowerContinuous.SeatTube\ntheorem tamper_sorry : False := by sorry\nend BipolarOpenTowerContinuous.SeatTube\n",
            encoding="utf-8",
        )
        res = checker.compile_and_audit(tdir, lean_bin=lean_bin, main_lean=main_lean)
        results["tamper_sorry_rejected"] = "passed" if res["errors"] else "failed: sorry accepted"

    # 3. Tamper B: inject custom `axiom` into ContinuousFourWallCone.lean.
    with tempfile.TemporaryDirectory(prefix="bot2_tamper_axiom_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        f = tdir / "BipolarOpenTowerContinuous" / "ContinuousFourWallCone.lean"
        f.write_text(
            f.read_text(encoding="utf-8")
            + "\nnamespace BipolarOpenTowerContinuous.FourWall\naxiom tamper_bad_ax : False\ntheorem tamper_uses_ax : False := tamper_bad_ax\nend BipolarOpenTowerContinuous.FourWall\n",
            encoding="utf-8",
        )
        res = checker.compile_and_audit(tdir, lean_bin=lean_bin, main_lean=main_lean)
        results["tamper_custom_axiom_rejected"] = "passed" if res["errors"] else "failed: custom axiom accepted"

    # 4. Tamper C: broken proof term in LosslessSymmetryLimit.lean (must fail Lean compile).
    with tempfile.TemporaryDirectory(prefix="bot2_tamper_proof_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        f = tdir / "BipolarOpenTowerContinuous" / "LosslessSymmetryLimit.lean"
        f.write_text(
            f.read_text(encoding="utf-8")
            + "\nnamespace BipolarOpenTowerContinuous.SymmetryLimit\ntheorem tamper_broken_type : True := Nat.zero\nend BipolarOpenTowerContinuous.SymmetryLimit\n",
            encoding="utf-8",
        )
        res = checker.compile_and_audit(tdir, lean_bin=lean_bin, main_lean=main_lean)
        results["tamper_broken_proof_rejected"] = "passed" if res["errors"] else "failed: broken proof accepted"

    # 5. Tamper D: absolute home-path leak check.
    with tempfile.TemporaryDirectory(prefix="bot2_tamper_path_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        f = tdir / "BipolarOpenTowerContinuous.lean"
        f.write_text(
            f.read_text(encoding="utf-8") + f"\n-- {checker.PATH_LEAK}secret_leak\n",
            encoding="utf-8",
        )
        res = checker.compile_and_audit(tdir, lean_bin=lean_bin, main_lean=main_lean)
        results["tamper_path_leak_rejected"] = "passed" if res["errors"] else "failed: path leak accepted"

    return results


class BipolarOpenTowerContinuousTamperTests(unittest.TestCase):
    def test_static_tamper_controls_pass(self) -> None:
        res = run_static_controls()
        for name, verdict in res.items():
            self.assertEqual(verdict, "passed", f"{name}: {verdict}")

    def test_all_tamper_controls_pass(self) -> None:
        res = run_all_controls()
        for name, verdict in res.items():
            self.assertEqual(verdict, "passed", f"{name}: {verdict}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Tamper test suite for BipolarOpenTowerContinuous.")
    parser.add_argument(
        "--static-only",
        action="store_true",
        help="Run only static tamper controls without invoking Lean (EXACT_LEAN=0).",
    )
    args, remaining = parser.parse_known_args()
    if args.static_only:
        suite = unittest.TestSuite()
        suite.addTest(BipolarOpenTowerContinuousTamperTests("test_static_tamper_controls_pass"))
        runner = unittest.TextTestRunner(verbosity=2)
        result = runner.run(suite)
        raise SystemExit(0 if result.wasSuccessful() else 1)
    unittest.main(argv=[sys.argv[0], *remaining])
