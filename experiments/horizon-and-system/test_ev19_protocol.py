"""Unit tests for EV19 Stage 2 Pre-Registered Freeze & Synthetic Evaluator."""
from __future__ import annotations

import json
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import ev19_evaluator  # noqa: E402
from daoli import alignment_bus as bus  # noqa: E402


class TestEV19ProtocolFreeze(unittest.TestCase):
    def test_freeze_spec_unopened_and_zero_floats(self) -> None:
        info = ev19_evaluator.verify_freeze_spec(HERE / "FREEZE-SPEC.json")
        self.assertTrue(info["ok"])
        self.assertFalse(info["spec"]["data_opened"])
        self.assertFalse(info["spec"]["data_downloaded"])
        self.assertEqual(info["spec"]["status"], "frozen_awaiting_ren_download_authorization")
        self.assertEqual(info["spec"]["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

    def test_protocol_freeze_md_matches_sha256(self) -> None:
        info = ev19_evaluator.verify_freeze_spec(HERE / "FREEZE-SPEC.json")
        proto_md = (HERE / "PROTOCOL-FREEZE.md").read_text(encoding="utf-8")
        self.assertIn(info["sha256"], proto_md)

    def test_synthetic_dry_run_and_defeat_detection(self) -> None:
        res = ev19_evaluator.run_synthetic_dry_run(write_receipt=False)
        bus.sanitize_no_floats(res, "ev19_dryrun")
        self.assertFalse(res["data_opened"])
        self.assertEqual(res["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(res["synthetic_discrimination_dryrun"]["p1_verdict"], "PASS")
        self.assertEqual(res["synthetic_discrimination_dryrun"]["p2_verdict"], "PASS")
        self.assertEqual(res["synthetic_discrimination_dryrun"]["p3_verdict"], "PASS")
        self.assertEqual(res["synthetic_defeat_fixture_check"]["p1_verdict"], "DEFEATED")
        self.assertEqual(res["synthetic_defeat_fixture_check"]["p2_verdict"], "DEFEATED")
        self.assertEqual(res["synthetic_defeat_fixture_check"]["p3_verdict"], "DEFEATED")
        op14 = res["daoli_trace_envelope"]["op14_multi_step_receipt"]
        self.assertTrue(op14["kernel_verified"])
        self.assertNotIn("wasm_fallback_note", op14)
        self.assertEqual(res["daoli_trace_envelope"]["dcert_receipt"]["ok"], True)

    def test_committed_receipt_no_abs_paths(self) -> None:
        p = HERE / "receipts" / "ev19_stage2_freeze_dryrun.json"
        self.assertTrue(p.is_file(), f"Missing receipt: {p}")
        text = p.read_text(encoding="utf-8")
        self.assertNotIn("/Users/", text)
        self.assertNotIn("/home/", text)
        bus.sanitize_no_floats(json.loads(text), "ev19_stage2_freeze_dryrun.json")

    def test_stage3_data_audit_honest_record(self) -> None:
        info = ev19_evaluator.verify_freeze_spec(HERE / "FREEZE-SPEC.json")
        audit_path = HERE / "receipts" / "ev19_stage3_data_audit.json"
        self.assertTrue(audit_path.is_file(), f"Missing Stage 3 audit receipt: {audit_path}")
        raw_text = audit_path.read_text(encoding="utf-8")
        self.assertNotIn("/Users/", raw_text)
        self.assertNotIn("/home/", raw_text)
        data = json.loads(raw_text)
        bus.sanitize_no_floats(data, audit_path.name)
        self.assertEqual(data["status"], "stage3_no_raw_numeric_table_in_plos_si")
        self.assertEqual(data["freeze_spec_sha256"], info["sha256"])
        self.assertEqual(data["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertTrue(len(data["downloaded_files_audit"]) >= 6)


if __name__ == "__main__":
    unittest.main()
