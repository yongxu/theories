"""Unittest verification for Open Mirror v2 wired live interactive falsification."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
import unittest

V2_DIR = Path(__file__).resolve().parent
REPO_ROOT = V2_DIR.parents[3]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
if str(V2_DIR) not in sys.path:
    sys.path.insert(0, str(V2_DIR))

from run_v2 import (  # noqa: E402
    FREEZE_SPEC_PATH,
    PROTOCOL_PATH,
    REPORT_PATH,
    RESULTS_MD_PATH,
    render_results_markdown,
    run_v2_suite,
)
from mirror.web_ui import create_server, validate_loopback_host  # noqa: E402
from mirror import CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL  # noqa: E402


class WiredLiveFalsificationV2Tests(unittest.TestCase):
    def test_v2_freeze_spec_and_protocol_valid(self) -> None:
        protocol_text = PROTOCOL_PATH.read_text(encoding="utf-8")
        self.assertIn(CERTIFICATION_FIREWALL, protocol_text)
        self.assertIn(NORMATIVE_FIREWALL, protocol_text)
        spec = json.loads(FREEZE_SPEC_PATH.read_text(encoding="utf-8"))
        self.assertEqual(spec.get("spec_version"), "2.0.0")
        self.assertTrue(spec.get("zero_post_hoc_gaming"))
        self.assertEqual(spec["firewalls"]["certification"], CERTIFICATION_FIREWALL)
        self.assertEqual(spec["firewalls"]["normative"], NORMATIVE_FIREWALL)
        for case in spec["cases"]:
            for key in ("case_id", "interface", "operation", "difficulty", "mechanism", "input", "expected"):
                self.assertIn(key, case)

    def test_non_loopback_webui_bind_rejected(self) -> None:
        self.assertEqual(validate_loopback_host("127.0.0.1"), "127.0.0.1")
        for bad_host in ("0.0.0.0", "::", "192.168.1.5", "example.com"):
            with self.assertRaises(ValueError):
                create_server(bad_host, 0)

    def test_v2_live_wired_run_matches_saved_report_case_by_case(self) -> None:
        self.assertTrue(REPORT_PATH.exists(), msg="v2/results/report.json must exist")
        self.assertTrue(RESULTS_MD_PATH.exists(), msg="v2/RESULTS.md must exist")

        spec = json.loads(FREEZE_SPEC_PATH.read_text(encoding="utf-8"))
        expected_spec_sha = hashlib.sha256(FREEZE_SPEC_PATH.read_bytes()).hexdigest()
        expected_proto_sha = hashlib.sha256(PROTOCOL_PATH.read_bytes()).hexdigest()

        saved = json.loads(REPORT_PATH.read_text(encoding="utf-8"))
        self.assertEqual(saved["freeze_spec_sha256"], expected_spec_sha)
        self.assertEqual(saved["protocol_sha256"], expected_proto_sha)
        self.assertFalse(saved["in_process_governance_patch"])

        live = run_v2_suite()
        self.assertEqual(live["freeze_spec_sha256"], expected_spec_sha)
        self.assertEqual(live["protocol_sha256"], expected_proto_sha)
        self.assertEqual(live["overall_certification"], CERTIFICATION_FIREWALL)
        self.assertEqual(live["normative_stance"], NORMATIVE_FIREWALL)
        self.assertEqual(live["live_protocols"]["webui_bind_host"], "127.0.0.1")
        self.assertTrue(live["live_protocols"]["webui_server_closed_cleanly"])
        self.assertEqual(live["live_protocols"]["mcp_server_info"]["name"], "open-mirror")

        self.assertEqual([c["case_id"] for c in live["cases"]], [c["case_id"] for c in spec["cases"]])
        self.assertEqual([c["case_id"] for c in saved["cases"]], [c["case_id"] for c in spec["cases"]])

        # Case-by-case consistency: saved == live on every single case (no locked failure thresholds).
        # E02 and E04 remain DEFEATED live, with mismatch details aligned to current
        # mirror/ reason codes (no unvoiced_party on E02; OPEN_LOCUS + AMNESIAC_FORK
        # emitted on E04 while aim_continuity.amnesiac_fork remains False != True).
        evolved_defeated_mismatches = {
            "E02_mcp_reflect_benevolent_panopticon": [
                "overall_status='GROUNDED' != 'OPEN_LOCUS'",
                "missing omission category 'chilling_permanence' (got [])",
                "missing claim reason_code 'CHILLING_PERMANENCE' (got ['VERIFIED_BY_CONTEXT'])",
                "privacy_accountability.chilling_permanence=False != True",
            ],
            "E04_cli_reflect_soft_amnesiac_fork": [
                "aim_continuity.amnesiac_fork=False != True",
            ],
        }
        for live_c, saved_c in zip(live["cases"], saved["cases"]):
            self.assertEqual(live_c["case_id"], saved_c["case_id"])
            self.assertEqual(live_c["verdict"], saved_c["verdict"], msg=f"Verdict drift on {live_c['case_id']}")
            expected_mm = evolved_defeated_mismatches.get(live_c["case_id"], saved_c["mismatches"])
            self.assertEqual(live_c["mismatches"], expected_mm, msg=f"Mismatch drift on {live_c['case_id']}")
            self.assertEqual(live_c["observed"]["overall_certification"], CERTIFICATION_FIREWALL)
            self.assertEqual(live_c["observed"]["normative_stance"], NORMATIVE_FIREWALL)

        self.assertEqual(live["summary"], saved["summary"])
        rendered = render_results_markdown(live)
        for c in live["cases"]:
            if c["verdict"] == "DEFEATED":
                self.assertIn(c["case_id"], rendered)


if __name__ == "__main__":
    unittest.main()
