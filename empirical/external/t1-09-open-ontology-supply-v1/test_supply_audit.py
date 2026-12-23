"""Focused unit tests for T1-09 Open Ontology Gate-0 external supply audit.

Safe under `python3 -B -O`: ZERO bare assert statements, ZERO floats.
"""

from __future__ import annotations

import ast
import copy
import json
from pathlib import Path
import sys
import unittest

DIR = Path(__file__).resolve().parent
if str(DIR) not in sys.path:
    sys.path.insert(0, str(DIR))

import run_supply_audit as audit  # noqa: E402


class TestOpenOntologySupplyAudit(unittest.TestCase):
    def test_no_bare_asserts_or_float_calls_in_scripts(self) -> None:
        for script in (DIR / "run_supply_audit.py", DIR / "test_supply_audit.py"):
            tree = ast.parse(script.read_text(encoding="utf-8"), filename=str(script))
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, f"Bare assert found in {script.name}")
                if isinstance(node, ast.Constant):
                    self.assertNotIsInstance(node.value, float, f"Float literal found in {script.name}")
                if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
                    self.assertNotEqual(node.func.id, "float", f"float() call found in {script.name}")

    def test_json_artifacts_contain_no_floats(self) -> None:
        for path in (
            audit.MATRIX_PATH,
            audit.FREEZE_PATH,
            audit.SUMMARY_PATH,
            audit.STATUS_PATH,
        ):
            data = audit.load_json_no_floats(path)
            self.assertIsInstance(data, dict)

    def test_reject_float_json_negative_control(self) -> None:
        with self.assertRaises(ValueError):
            json.loads('{"x": 0.5}', parse_float=audit._reject_float)

    def test_freeze_spec_local_only_and_verified(self) -> None:
        freeze = audit.load_json_no_floats(audit.FREEZE_PATH)
        verified = audit.validate_freeze_spec(freeze, DIR)
        self.assertGreaterEqual(len(verified), 3)
        for rel in verified:
            self.assertTrue(rel.startswith(audit.EXPERIMENT_REL_PREFIX))
            self.assertFalse(rel.startswith("formal/"))
            self.assertFalse(rel.startswith("mirror/"))
            self.assertFalse(rel.startswith("wen/"))

    def test_freeze_spec_rejects_non_local_path(self) -> None:
        bad = {
            "locked_sha256": {
                "formal/Dao/Alignment/Theory/OpenOntologyBoundary.lean": "0" * 64
            }
        }
        with self.assertRaises(ValueError):
            audit.validate_freeze_spec(bad, DIR)

    def test_deterministic_supply_limited_verdict_and_summary_match(self) -> None:
        matrix = audit.load_json_no_floats(audit.MATRIX_PATH)
        recomputed = audit.evaluate_matrix(matrix)
        saved = audit.load_json_no_floats(audit.SUMMARY_PATH)
        self.assertEqual(recomputed, saved)
        self.assertEqual(saved["supply_verdict"], "SUPPLY_LIMITED")
        self.assertEqual(saved["standing"], "external-world")
        self.assertEqual(saved["passing_all_four_count"], 0)
        self.assertEqual(saved["passing_all_four_fraction"], "0/1")
        self.assertEqual(saved["total_candidates"], 10)
        self.assertTrue(saved["l11_stop_line_preserved"])
        self.assertFalse(saved["q14_positive_half_closed"])
        self.assertIn("CAND-01", saved["closest_candidate_ids"])
        self.assertEqual(saved["closest_pass_count"], 3)

    def test_status_manifest_matches_summary_sha256(self) -> None:
        status = audit.load_json_no_floats(audit.STATUS_PATH)
        expected_sha = audit.sha256_file(audit.SUMMARY_PATH)
        self.assertEqual(status["summary_sha256"], expected_sha)
        self.assertEqual(status["supply_verdict"], "SUPPLY_LIMITED")
        self.assertEqual(status["overall_verdict"], "SUPPLY_LIMITED")
        self.assertEqual(status["standing"], "external-world")
        self.assertFalse(status["quarantined"])
        self.assertTrue(status["l11_stop_line_preserved"])
        self.assertFalse(status["q14_positive_half_closed"])

    def test_all_four_pass_negative_control_flips_verdict_without_closing_q14(self) -> None:
        matrix = copy.deepcopy(audit.load_json_no_floats(audit.MATRIX_PATH))
        for g in audit.REQUIRED_GATES:
            matrix["candidates"][0]["gate_status"][g] = "PASS"
        out = audit.evaluate_matrix(matrix)
        self.assertEqual(out["supply_verdict"], "CANDIDATE_FOUND_GATE0_ONLY")
        self.assertEqual(out["passing_all_four_count"], 1)
        self.assertEqual(out["passing_all_four_ids"], ["CAND-01"])
        self.assertFalse(out["q14_positive_half_closed"])

    def test_invalid_gate_enum_rejected(self) -> None:
        matrix = copy.deepcopy(audit.load_json_no_floats(audit.MATRIX_PATH))
        matrix["candidates"][0]["gate_status"]["G1_no_pre_fed_menu"] = "MAYBE"
        with self.assertRaises(ValueError):
            audit.evaluate_matrix(matrix)

    def test_all_candidates_have_verified_https_references_and_four_gates(self) -> None:
        matrix = audit.load_json_no_floats(audit.MATRIX_PATH)
        self.assertEqual(len(matrix["candidates"]), 10)
        for cand in matrix["candidates"]:
            self.assertTrue(cand["references"])
            for url in cand["references"]:
                self.assertTrue(url.startswith("https://"))
            self.assertEqual(tuple(cand["gate_status"].keys()), audit.REQUIRED_GATES)
            self.assertTrue(cand["missing_observable"])


if __name__ == "__main__":
    unittest.main()
