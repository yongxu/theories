"""Unit tests for EV19-v2 Pre-Registered Freeze, Dry-Run, Op 14 WASM, and Stage 3 Receipt."""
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

import ev19_v2_evaluator  # noqa: E402
from daoli import alignment_bus as bus  # noqa: E402


class TestEV19V2Protocol(unittest.TestCase):
    def test_freeze_spec_v2_unopened_and_zero_floats(self) -> None:
        info = ev19_v2_evaluator.verify_freeze_spec_v2(HERE / "FREEZE-SPEC-v2.json")
        self.assertTrue(info["ok"])
        self.assertFalse(info["spec"]["data_opened"])
        self.assertEqual(info["spec"]["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(info["spec"]["normative_boundary"], "PARAM_INDEP_UNDECIDABLE")
        self.assertEqual(info["spec"]["split_and_statistics"]["calibration_treatments"], [1, 2, 5, 6, 9])
        self.assertEqual(info["spec"]["split_and_statistics"]["heldout_treatments"], [3, 4, 7, 8])

    def test_protocol_freeze_v2_md_matches_sha256(self) -> None:
        info = ev19_v2_evaluator.verify_freeze_spec_v2(HERE / "FREEZE-SPEC-v2.json")
        proto_md = (HERE / "PROTOCOL-FREEZE-v2.md").read_text(encoding="utf-8")
        self.assertIn(info["sha256"], proto_md)

    def test_synthetic_dry_run_pass_and_defeat_and_op14(self) -> None:
        res = ev19_v2_evaluator.run_synthetic_dry_run(write_receipt=False)
        bus.sanitize_no_floats(res, "ev19_v2_dryrun")
        self.assertFalse(res["data_opened"])
        self.assertEqual(res["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(res["normative_boundary"], "PARAM_INDEP_UNDECIDABLE")
        for key, val in res["synthetic_pass_verdicts"].items():
            self.assertEqual(val, "PASS", f"Expected PASS for {key}")
        for key, val in res["synthetic_defeat_verdicts"].items():
            self.assertEqual(val, "DEFEATED", f"Expected DEFEATED for {key}")
        op14 = res["daoli_trace_envelope"]["op14_multi_step_receipt"]
        self.assertTrue(op14["kernel_verified"])
        self.assertNotIn("wasm_fallback_note", op14)
        self.assertEqual(res["daoli_trace_envelope"]["dcert_receipt"]["ok"], True)

    def test_committed_dryrun_receipt_no_abs_paths_or_floats(self) -> None:
        p = HERE / "receipts" / "ev19_v2_stage2_freeze_dryrun.json"
        self.assertTrue(p.is_file(), f"Missing dry-run receipt: {p}")
        text = p.read_text(encoding="utf-8")
        self.assertNotIn("/Users/", text)
        self.assertNotIn("/home/", text)
        self.assertNotIn("/tmp/", text)
        data = json.loads(text)
        bus.sanitize_no_floats(data, p.name)
        info = ev19_v2_evaluator.verify_freeze_spec_v2(HERE / "FREEZE-SPEC-v2.json")
        self.assertEqual(data["freeze_spec_sha256"], info["sha256"])

    def test_stage3_receipt_if_present_is_clean_and_bound(self) -> None:
        p = HERE / "receipts" / "ev19_v2_stage3_blind_results.json"
        if not p.is_file():
            return
        text = p.read_text(encoding="utf-8")
        self.assertNotIn("/Users/", text)
        self.assertNotIn("/home/", text)
        self.assertNotIn("/tmp/", text)
        data = json.loads(text)
        bus.sanitize_no_floats(data, p.name)
        info = ev19_v2_evaluator.verify_freeze_spec_v2(HERE / "FREEZE-SPEC-v2.json")
        self.assertEqual(data["freeze_spec_sha256"], info["sha256"])
        self.assertEqual(data["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(data["normative_boundary"], "PARAM_INDEP_UNDECIDABLE")
        self.assertFalse(data["ev18_plural_loop_tested"])
        self.assertTrue(data["daoli_trace_envelope"]["op14_multi_step_receipt"]["kernel_verified"])


if __name__ == "__main__":
    unittest.main()
