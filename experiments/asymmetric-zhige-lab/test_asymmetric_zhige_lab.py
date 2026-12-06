"""Unit tests for EXP-2 (asymmetric-zhige-lab), strictly -B -O safe with zero bare asserts."""
from __future__ import annotations

import json
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from run_lab import DEV_SEEDS, audit_with_daoli, evaluate_criteria, run_suite, sha256_file  # noqa: E402


class TestAsymmetricZhigeLab(unittest.TestCase):
    def test_dev_mechanics_and_daoli_lock(self):
        runs = run_suite(DEV_SEEDS)
        audit = audit_with_daoli(runs)
        self.assertEqual(audit.get("overall_certification"), "NEVER_CERTIFIED_BY_FINITE_LOGS")
        criteria = evaluate_criteria(runs, audit)
        for c in criteria:
            self.assertEqual(c["status"], "SUPPORTED", c)

    def test_freeze_spec_hashes_match_on_disk(self):
        freeze_path = HERE / "FREEZE-SPEC.json"
        if not freeze_path.is_file():
            self.skipTest("FREEZE-SPEC.json not initialized yet")
        spec = json.loads(freeze_path.read_text(encoding="utf-8"))
        for rel, expected in spec["file_sha256"].items():
            self.assertEqual(sha256_file(REPO_ROOT / rel), expected, rel)
        if spec.get("heldout_scored"):
            audit_path = HERE / "daoli_audit.json"
            self.assertTrue(audit_path.is_file())
            audit = json.loads(audit_path.read_text(encoding="utf-8"))
            self.assertEqual(audit.get("overall_certification"), "NEVER_CERTIFIED_BY_FINITE_LOGS")


if __name__ == "__main__":
    unittest.main()
