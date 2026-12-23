#!/usr/bin/env python3
"""Unit tests for N1-03 + T1-21 + N1-04 retrospective external analysis.

Safe under `python3 -B -O`: ZERO bare assert statements, ZERO floats.
"""

from __future__ import annotations

import ast
import hashlib
import json
from pathlib import Path
import sys
import unittest

EXP_DIR = Path(__file__).resolve().parent
REPO_ROOT = EXP_DIR.parents[2]
if str(EXP_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_DIR))

import run_analysis as ra  # noqa: E402


def _reject_float(raw: str) -> None:
    raise ValueError(f"float literal forbidden in JSON output: {raw!r}")


class TestN103DiversityPace(unittest.TestCase):
    def test_no_floats_or_bare_asserts_in_scripts(self) -> None:
        for fname in ("run_analysis.py", "test_analysis.py"):
            src = (EXP_DIR / fname).read_text(encoding="utf-8")
            tree = ast.parse(src, filename=fname)
            for node in ast.walk(tree):
                if isinstance(node, ast.Assert):
                    self.fail(f"bare assert found in {fname}:{node.lineno}")
                if isinstance(node, ast.Constant) and isinstance(node.value, float):
                    self.fail(f"float literal found in {fname}:{node.lineno}")
                if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
                    if node.func.id == "float":
                        self.fail(f"float() call found in {fname}:{node.lineno}")

    def test_freeze_spec_local_only_and_matches_disk(self) -> None:
        freeze = json.loads((EXP_DIR / "FREEZE-SPEC.json").read_text(encoding="utf-8"))
        locked = freeze["locked_sha256"]
        self.assertGreaterEqual(len(locked), 4)
        for rel, expected in locked.items():
            self.assertTrue(
                rel.startswith("empirical/external/n1-03-diversity-pace-v1/"),
                f"non-local path in locked_sha256: {rel}",
            )
            for forbidden in ("formal/", "mirror/", "wen/"):
                self.assertNotIn(forbidden, rel)
            actual = ra.sha256_file(REPO_ROOT / rel)
            self.assertEqual(actual, expected, f"hash mismatch for {rel}")

    def test_provenance_matches_readonly_snapshot(self) -> None:
        prov, snapshot = ra.load_verified_snapshot(REPO_ROOT)
        self.assertEqual(len(snapshot["sample"]), prov["collection_counts"]["n_roots"])
        self.assertEqual(len(snapshot["events"]), prov["collection_counts"]["n_exposure_events"])
        self.assertEqual(
            len(snapshot["advisory_groups"]),
            prov["collection_counts"]["n_advisory_groups_in_window"],
        )

    def test_results_json_zero_floats_and_reproducible(self) -> None:
        res_path = EXP_DIR / "results" / "n1_03_results.json"
        raw = res_path.read_text(encoding="utf-8")
        disk = json.loads(raw, parse_float=_reject_float, parse_constant=_reject_float)
        recomputed = ra.run_analysis(REPO_ROOT)
        self.assertEqual(disk, recomputed)
        self.assertEqual(disk["standing"], "external-world")
        self.assertEqual(disk["overall_verdict"], "DEFEATED")
        self.assertTrue(disk["pace_coupling_retracted"])
        self.assertEqual(disk["gates"]["G1_shared_dep_collapse_descriptive"], "DESCRIPTIVE_SUPPORT")
        self.assertEqual(disk["gates"]["G2_pace_coupling_verdict"], "RETRACTED")
        self.assertEqual(disk["gates"]["G3_n1_04_update_rate_separation"], "SUPPLY_LIMITED")

    def test_status_manifest_integrity_and_summary_sha256(self) -> None:
        status_path = EXP_DIR / "status.json"
        raw = status_path.read_text(encoding="utf-8")
        status = json.loads(raw, parse_float=_reject_float, parse_constant=_reject_float)
        self.assertEqual(status["schema"], "empirical-verdict-manifest/v1")
        self.assertEqual(status["standing"], "external-world")
        self.assertEqual(status["overall_verdict"], "DEFEATED")
        self.assertFalse(status["quarantined"])
        self.assertEqual(status["manifest_sha256"], ra.compute_manifest_sha256(status))

        results_json = EXP_DIR / "results" / "n1_03_results.json"
        results_md = EXP_DIR / "RESULTS.md"
        freeze_json = EXP_DIR / "FREEZE-SPEC.json"
        self.assertEqual(status["summary_sha256"], hashlib.sha256(results_json.read_bytes()).hexdigest())
        self.assertEqual(status["results_sha256"], hashlib.sha256(results_md.read_bytes()).hexdigest())
        self.assertEqual(status["freeze_spec_sha256"], hashlib.sha256(freeze_json.read_bytes()).hexdigest())

    def test_verify_with_mirror_empirical_status(self) -> None:
        if str(REPO_ROOT) not in sys.path:
            sys.path.insert(0, str(REPO_ROOT))
        from mirror.empirical_status import verify_status_manifest

        report = verify_status_manifest(EXP_DIR / "status.json", repo_root=REPO_ROOT)
        self.assertTrue(report.valid, f"empirical_status failed: {report.reason_code} {report.mismatches}")
        self.assertEqual(report.overall_verdict, "DEFEATED")
        self.assertEqual(report.standing, "external-world")

    def test_exact_spearman_sanity(self) -> None:
        from fractions import Fraction

        xs = [Fraction(1), Fraction(2), Fraction(3), Fraction(4)]
        ys = [Fraction(10), Fraction(20), Fraction(30), Fraction(40)]
        pos = ra.exact_spearman_signed_r2(xs, ys)
        neg = ra.exact_spearman_signed_r2(xs, list(reversed(ys)))
        self.assertEqual(pos["signed_rho_sq"], "1/1")
        self.assertEqual(neg["signed_rho_sq"], "-1/1")


if __name__ == "__main__":
    unittest.main()
