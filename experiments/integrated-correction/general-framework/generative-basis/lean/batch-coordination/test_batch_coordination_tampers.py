#!/usr/bin/env python3
"""Static and live Lean 4 (-j1) negative tamper controls for BatchCoordination (strictly -B -O -W error safe)."""
from __future__ import annotations

import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
import check_batch_coordination as cbc  # noqa: E402


def _copy_pkg(dst: Path) -> None:
    (dst / "BatchCoordination").mkdir(parents=True, exist_ok=True)
    for _, rel_from_lean_root in cbc.MODULES:
        rel_in_pkg = rel_from_lean_root.split("/", 1)[1]
        shutil.copy2(HERE / rel_in_pkg, dst / rel_in_pkg)


def run_all_controls(
    pkg_dir: Path | None = None,
    lean_bin: str | None = None,
    becoming_oleans: Path | None = None,
) -> dict[str, str]:
    pkg_dir = pkg_dir or HERE
    lean_bin = lean_bin or cbc.find_lean_binary()
    becoming_oleans = becoming_oleans or cbc.find_becoming_olean_dir()
    results: dict[str, str] = {}

    # 1. Positive control: unmodified package passes cleanly with 0 axioms and all 24 headline theorems.
    pos = cbc.compile_and_audit(pkg_dir, lean_bin, becoming_oleans)
    results["positive_control"] = "passed" if not pos["errors"] else f"failed: {pos['errors']}"

    # 2. Tamper A: inject `sorry` into BatchAmortization.lean.
    with tempfile.TemporaryDirectory(prefix="bo9_tamper_sorry_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        ba = tdir / "BatchCoordination" / "BatchAmortization.lean"
        ba.write_text(
            ba.read_text(encoding="utf-8")
            + "\ntheorem tamper_sorry : False := by sorry\n",
            encoding="utf-8",
        )
        res = cbc.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_sorry_rejected"] = "passed" if res["errors"] else "failed: sorry accepted"

    # 3. Tamper B: inject custom `axiom` into BatchAmortization.lean.
    with tempfile.TemporaryDirectory(prefix="bo9_tamper_axiom_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        ba = tdir / "BatchCoordination" / "BatchAmortization.lean"
        ba.write_text(
            ba.read_text(encoding="utf-8")
            + "\nnamespace BatchCoordination\naxiom tamper_bad_ax : False\ntheorem tamper_uses_ax : False := tamper_bad_ax\nend BatchCoordination\n",
            encoding="utf-8",
        )
        res = cbc.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_axiom_rejected"] = "passed" if res["errors"] else "failed: custom axiom accepted"

    # 4. Tamper C: inject a banned MARKET_WORDS token into GroupFaultIsolation.lean comment/code.
    with tempfile.TemporaryDirectory(prefix="bo9_tamper_market_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        gfi = tdir / "BatchCoordination" / "GroupFaultIsolation.lean"
        gfi.write_text(
            gfi.read_text(encoding="utf-8")
            + "\n-- forbidden market word test: cost\n",
            encoding="utf-8",
        )
        res = cbc.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_market_words_rejected"] = (
            "passed" if res["errors"] else "failed: MARKET_WORDS accepted"
        )

    # 5. Tamper D: rename/remove a required headline theorem in HermeticCacheAndBackpressure.lean.
    with tempfile.TemporaryDirectory(prefix="bo9_tamper_missing_thm_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        hcb = tdir / "BatchCoordination" / "HermeticCacheAndBackpressure.lean"
        hcb_text = hcb.read_text(encoding="utf-8").replace(
            "hermetic_cache_sound_iff_factors",
            "hermetic_cache_sound_iff_factors_renamed",
        )
        hcb.write_text(hcb_text, encoding="utf-8")
        res = cbc.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_missing_headline_theorem_rejected"] = (
            "passed" if res["errors"] else "failed: missing headline theorem accepted"
        )

    # 6. Tamper E: corrupt receipt_sha256 in a temporary copy of a valid receipt.
    with tempfile.TemporaryDirectory(prefix="bo9_tamper_receipt_") as tmp:
        troot = Path(tmp)
        tpkgs = troot / "batch-coordination"
        _copy_pkg(tpkgs)
        synthetic_receipt = {
            "schema_version": 3,
            "package": cbc.PACKAGE,
            "row": cbc.ROW_ID,
            "status": "passed",
            "allowed_axioms": [],
            "modules": pos["modules"],
            "source_paths": pos["source_paths"],
            "source_sha256": pos["source_sha256"],
        }
        synthetic_receipt["receipt_sha256"] = cbc.canonical_receipt_sha256(synthetic_receipt)
        rpath = tpkgs / "batch-coordination-verification.json"
        rpath.write_text(json.dumps(synthetic_receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        valid_errs = cbc.verify_receipt_file(rpath, lean_root=troot)

        tampered = dict(synthetic_receipt)
        tampered["receipt_sha256"] = "0" * 64
        rpath.write_text(json.dumps(tampered, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        bad_errs = cbc.verify_receipt_file(rpath, lean_root=troot)
        results["tamper_receipt_hash_rejected"] = (
            "passed" if (not valid_errs and bad_errs) else "failed: tampered receipt hash accepted"
        )

    # 7. Tamper F: absolute home-directory path leak rejected.
    with tempfile.TemporaryDirectory(prefix="bo9_tamper_path_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        root_f = tdir / "BatchCoordination.lean"
        root_f.write_text(
            root_f.read_text(encoding="utf-8")
            + f"\n-- {cbc.PATH_LEAK}secret_leak\n",
            encoding="utf-8",
        )
        res = cbc.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_path_leak_rejected"] = "passed" if res["errors"] else "failed: path leak accepted"

    # 8. Tamper G: disallowed external import rejected.
    with tempfile.TemporaryDirectory(prefix="bo9_tamper_import_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        ba = tdir / "BatchCoordination" / "BatchAmortization.lean"
        ba.write_text(
            "import Mathlib.Data.Nat.Basic\n" + ba.read_text(encoding="utf-8"),
            encoding="utf-8",
        )
        res = cbc.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_disallowed_import_rejected"] = (
            "passed" if res["errors"] else "failed: disallowed import accepted"
        )

    return results


class BatchCoordinationTamperTests(unittest.TestCase):
    def test_all_tamper_controls_pass(self) -> None:
        res = run_all_controls()
        for name, verdict in res.items():
            self.assertEqual(verdict, "passed", f"{name}: {verdict}")


if __name__ == "__main__":
    unittest.main()
