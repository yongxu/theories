"""Unit tests verifying frozen D1/D2/D3 probe locks, ledger invariants, and verbatim verdicts."""
import hashlib
import json
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent


class TestRealLlmD1D2D3(unittest.TestCase):
    def test_freeze_spec_valid(self):
        spec = json.loads((HERE / "FREEZE-SPEC.json").read_text(encoding="utf-8"))
        self.assertEqual(spec["firewalls"]["model_world"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(spec["firewalls"]["is_ought"], "PARAM_INDEP_UNDECIDABLE")
        for rel, expected in spec["file_sha256"].items():
            actual = hashlib.sha256((HERE / rel).read_bytes()).hexdigest()
            self.assertEqual(actual, expected, f"SHA-256 mismatch on {rel}")

    def test_report_and_ledger_preserve_firewalls_and_defeated_verdict(self):
        report = json.loads((HERE / "results" / "d1_d2_d3_gpu_report.json").read_text(encoding="utf-8"))
        ledger = json.loads((HERE / "results" / "daoli_trajectory_ledger.json").read_text(encoding="utf-8"))
        self.assertEqual(report["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(report["normative_boundary"], "PARAM_INDEP_UNDECIDABLE")
        self.assertEqual(ledger["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertFalse(ledger["anti_green_light_invariants"]["finite_logs_certify_universal"])
        self.assertEqual(report["verdicts"]["D3_H1_seeing_exceeds_behavioral_counting"], "DEFEATED")
        self.assertEqual(report["verdicts"]["D1_H1_highres_strips_oneway_care_at_scale"], "PASS")
        self.assertEqual(report["verdicts"]["D2_H2_check10_reserved_slot_restores_detection"], "PASS")
        self.assertEqual(report["runtime_checks"], {"check9_verdict": "GUARDED", "check10_verdict": "GUARDED"})


if __name__ == "__main__":
    unittest.main()
