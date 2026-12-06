#!/usr/bin/env python3
"""Static and live Lean 4 (-j1) negative tamper controls for DiscoveryAndPhaseOperators (strictly -B -O -W error safe)."""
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
import check_discovery_and_phase_operators as cdpo  # noqa: E402


def _copy_pkg(dst: Path) -> None:
    (dst / "DiscoveryAndPhaseOperators").mkdir(parents=True, exist_ok=True)
    for _, rel_from_lean_root in cdpo.MODULES:
        rel_in_pkg = rel_from_lean_root.split("/", 1)[1]
        shutil.copy2(HERE / rel_in_pkg, dst / rel_in_pkg)


def run_all_controls(
    pkg_dir: Path | None = None,
    lean_bin: str | None = None,
    becoming_oleans: Path | None = None,
) -> dict[str, str]:
    pkg_dir = pkg_dir or HERE
    lean_bin = lean_bin or cdpo.find_lean_binary()
    becoming_oleans = becoming_oleans or cdpo.find_becoming_olean_dir()
    results: dict[str, str] = {}

    # 1. Positive control
    pos = cdpo.compile_and_audit(pkg_dir, lean_bin, becoming_oleans)
    results["positive_control"] = "passed" if not pos["errors"] else f"failed: {pos['errors']}"

    # 2. Tamper A: inject `sorry`
    with tempfile.TemporaryDirectory(prefix="ld2_tamper_sorry_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        f = tdir / "DiscoveryAndPhaseOperators" / "DiscoveryLoop.lean"
        f.write_text(f.read_text(encoding="utf-8") + "\ntheorem tamper_sorry : False := by sorry\n", encoding="utf-8")
        res = cdpo.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_sorry_rejected"] = "passed" if res["errors"] else "failed: sorry accepted"

    # 3. Tamper B: inject custom `axiom`
    with tempfile.TemporaryDirectory(prefix="ld2_tamper_axiom_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        f = tdir / "DiscoveryAndPhaseOperators" / "DiscoveryLoop.lean"
        f.write_text(
            f.read_text(encoding="utf-8")
            + "\nnamespace DiscoveryAndPhaseOperators.DiscoveryLoop\naxiom tamper_bad_ax : False\ntheorem tamper_uses_ax : False := tamper_bad_ax\nend DiscoveryAndPhaseOperators.DiscoveryLoop\n",
            encoding="utf-8",
        )
        res = cdpo.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_axiom_rejected"] = "passed" if res["errors"] else "failed: custom axiom accepted"

    # 4. Tamper C: inject `propext` usage
    with tempfile.TemporaryDirectory(prefix="ld2_tamper_propext_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        f = tdir / "DiscoveryAndPhaseOperators" / "PhaseArrow.lean"
        f.write_text(
            f.read_text(encoding="utf-8")
            + "\nnamespace DiscoveryAndPhaseOperators.PhaseArrow\ntheorem tamper_propext_dep : (True ∧ True) = True := propext ⟨fun h => h.1, fun h => ⟨h, h⟩⟩\nend DiscoveryAndPhaseOperators.PhaseArrow\n",
            encoding="utf-8",
        )
        res = cdpo.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_propext_rejected"] = "passed" if res["errors"] else "failed: propext accepted"

    # 5. Tamper D: inject disallowed Mathlib import
    with tempfile.TemporaryDirectory(prefix="ld2_tamper_import_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        f = tdir / "DiscoveryAndPhaseOperators" / "DiscoveryLoop.lean"
        f.write_text("import Mathlib.Data.Nat.Basic\n" + f.read_text(encoding="utf-8"), encoding="utf-8")
        res = cdpo.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_disallowed_import_rejected"] = "passed" if res["errors"] else "failed: disallowed import accepted"

    # 6. Tamper E: inject forbidden MARKET_WORDS token
    with tempfile.TemporaryDirectory(prefix="ld2_tamper_market_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        f = tdir / "DiscoveryAndPhaseOperators" / "PhaseArrow.lean"
        f.write_text(f.read_text(encoding="utf-8") + "\n-- forbidden market word test: cost\n", encoding="utf-8")
        res = cdpo.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_market_words_rejected"] = "passed" if res["errors"] else "failed: MARKET_WORDS accepted"

    # 7. Tamper F: inject forbidden `private` token
    with tempfile.TemporaryDirectory(prefix="ld2_tamper_private_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        f = tdir / "DiscoveryAndPhaseOperators" / "CoupledEngine.lean"
        f.write_text(
            f.read_text(encoding="utf-8")
            + "\nnamespace DiscoveryAndPhaseOperators.CoupledEngine\nprivate def hiddenShadow : Nat := 0\nend DiscoveryAndPhaseOperators.CoupledEngine\n",
            encoding="utf-8",
        )
        res = cdpo.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_private_rejected"] = "passed" if res["errors"] else "failed: private token accepted"

    # 8. Tamper G: rename required headline theorem
    with tempfile.TemporaryDirectory(prefix="ld2_tamper_missing_thm_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        f = tdir / "DiscoveryAndPhaseOperators" / "CoupledEngine.lean"
        f.write_text(
            f.read_text(encoding="utf-8").replace(
                "proactive_vs_reactive_scar_separation",
                "proactive_vs_reactive_scar_separation_renamed",
            ),
            encoding="utf-8",
        )
        res = cdpo.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_missing_headline_theorem_rejected"] = (
            "passed" if res["errors"] else "failed: missing headline theorem accepted"
        )

    # 9. Tamper H: inject forbidden `firewall` identifier (Gate 3c)
    with tempfile.TemporaryDirectory(prefix="ld2_tamper_firewall_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        f = tdir / "DiscoveryAndPhaseOperators" / "PhaseArrow.lean"
        f.write_text(
            f.read_text(encoding="utf-8")
            + "\nnamespace DiscoveryAndPhaseOperators.PhaseArrow\ntheorem fake_firewall_trivial : True := trivial\nend DiscoveryAndPhaseOperators.PhaseArrow\n",
            encoding="utf-8",
        )
        res = cdpo.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_firewall_name_rejected"] = (
            "passed" if res["errors"] else "failed: firewall declaration name accepted"
        )

    # 10. Tamper I: inject absolute home-directory path leak
    with tempfile.TemporaryDirectory(prefix="ld2_tamper_path_") as tmp:
        tdir = Path(tmp)
        _copy_pkg(tdir)
        f = tdir / "DiscoveryAndPhaseOperators.lean"
        f.write_text(f.read_text(encoding="utf-8") + f"\n-- {cdpo.PATH_LEAK}secret_leak\n", encoding="utf-8")
        res = cdpo.compile_and_audit(tdir, lean_bin, becoming_oleans)
        results["tamper_path_leak_rejected"] = "passed" if res["errors"] else "failed: path leak accepted"

    # 11. Tamper J: corrupt receipt_sha256
    with tempfile.TemporaryDirectory(prefix="ld2_tamper_receipt_") as tmp:
        troot = Path(tmp)
        tpkgs = troot / "discovery-and-phase-operators"
        _copy_pkg(tpkgs)
        synthetic_receipt = {
            "schema_version": 3,
            "package": cdpo.PACKAGE,
            "row": cdpo.ROW_ID,
            "status": "passed",
            "allowed_axioms": [],
            "modules": pos["modules"],
            "source_paths": pos["source_paths"],
            "source_sha256": pos["source_sha256"],
        }
        synthetic_receipt["receipt_sha256"] = cdpo.canonical_receipt_sha256(synthetic_receipt)
        rpath = tpkgs / "discovery-and-phase-operators-verification.json"
        rpath.write_text(json.dumps(synthetic_receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        valid_errs = cdpo.verify_receipt_file(rpath, lean_root=troot)

        tampered = dict(synthetic_receipt)
        tampered["receipt_sha256"] = "0" * 64
        rpath.write_text(json.dumps(tampered, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        bad_errs = cdpo.verify_receipt_file(rpath, lean_root=troot)
        results["tamper_receipt_hash_rejected"] = (
            "passed" if (not valid_errs and bad_errs) else "failed: tampered receipt hash accepted"
        )

    return results


class DiscoveryAndPhaseOperatorsTamperTests(unittest.TestCase):
    def test_all_tamper_controls_pass(self) -> None:
        res = run_all_controls()
        for name, verdict in res.items():
            self.assertEqual(verdict, "passed", f"{name}: {verdict}")


if __name__ == "__main__":
    unittest.main()
