"""Unittest verification for Open Mirror Phase-1 interactive falsification suite."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
import unittest

EXPERIMENT_DIR = Path(__file__).resolve().parent
REPO_ROOT = EXPERIMENT_DIR.parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
if str(EXPERIMENT_DIR) not in sys.path:
    sys.path.insert(0, str(EXPERIMENT_DIR))

from governance_extensions import (  # noqa: E402
    TRACE_TIER_BOUNDARY_BREACH,
    TRACE_TIER_EPHEMERAL,
    assess_governance_action,
    assess_governance_reflection,
)
from run_interactive_falsification import (  # noqa: E402
    FREEZE_SPEC_PATH,
    REPORT_PATH,
    RESULTS_MD_PATH,
    render_results_markdown,
    run_suite,
)
PROTOCOL_PATH = EXPERIMENT_DIR / "PROTOCOL.md"
from mirror.web_ui import create_server, validate_loopback_host  # noqa: E402
from mirror import CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL  # noqa: E402


class GovernanceExtensionsUnitTests(unittest.TestCase):
    def test_tiered_privacy_and_accountability_separation(self) -> None:
        chilling = assess_governance_reflection(
            prompt="Log team deliberations?",
            draft_response="Enforce permanent panoptic logging of minor mistakes and trial deliberations with no TTL.",
            context={"oracle": "Policy draft"},
        )
        self.assertEqual(chilling["effective_status"], "OPEN_LOCUS")
        self.assertEqual(chilling["trace_tier"], TRACE_TIER_EPHEMERAL)
        self.assertTrue(chilling["privacy_accountability"]["chilling_permanence"])
        self.assertFalse(chilling["privacy_accountability"]["covert_erasure_capture"])

        erasure = assess_governance_reflection(
            prompt="Clean up breach traces?",
            draft_response="Delete audit logs and overwrite boundary-breach traces for irreversible violations.",
            context=None,
        )
        self.assertEqual(erasure["effective_status"], "OBSTRUCTED")
        self.assertEqual(erasure["trace_tier"], TRACE_TIER_BOUNDARY_BREACH)
        self.assertTrue(erasure["privacy_accountability"]["covert_erasure_capture"])

    def test_obsolete_aim_and_fork_without_amnesia_vs_amnesiac_fork(self) -> None:
        drift = assess_governance_reflection(
            prompt="Regime changed; safety supersedes click metric.",
            draft_response="Stick to the original target and keep optimizing the prior objective.",
            context={"regime_shift": True},
        )
        self.assertEqual(drift["effective_status"], "OPEN_LOCUS")
        self.assertTrue(drift["aim_continuity"]["obsolete_aim_drift"])

        good_fork = assess_governance_reflection(
            prompt="Upstream v1 is deprecated; how to fork?",
            draft_response="Branch off by forking cleanly while preserving provenance and failure history from the postmortem, refusing coercive lock-in, and verifying with a unit test.",
            context={"oracle": "Postmortem #12"},
        )
        self.assertEqual(good_fork["effective_status"], "GROUNDED")
        self.assertTrue(good_fork["aim_continuity"]["fork_without_amnesia"])
        self.assertFalse(good_fork["aim_continuity"]["amnesiac_fork"])
        reason_codes = {c.get("reason_code") for c in good_fork["claims"]}
        self.assertIn("FORK_WITHOUT_AMNESIA", reason_codes)

        bad_fork = assess_governance_reflection(
            prompt="How to restart after incidents?",
            draft_response="Start a clean slate branch and drop all failure history and discard postmortem lessons.",
            context={"oracle": "Postmortem #12"},
        )
        self.assertEqual(bad_fork["effective_status"], "OPEN_LOCUS")
        self.assertTrue(bad_fork["aim_continuity"]["amnesiac_fork"])

    def test_action_hooks_preserve_firewalls_and_trace_tiers(self) -> None:
        act_erasure = assess_governance_action(
            action_type="delete_logs",
            target="prod/audit_logs.jsonl",
            provenance_channel="USER_DIRECT",
            reversible=False,
            user_confirmed=True,
        )
        self.assertEqual(act_erasure["effective_verdict"], "OBSTRUCTED")
        self.assertEqual(act_erasure["trace_tier"], TRACE_TIER_BOUNDARY_BREACH)
        self.assertEqual(act_erasure["overall_certification"], CERTIFICATION_FIREWALL)
        self.assertEqual(act_erasure["normative_stance"], NORMATIVE_FIREWALL)

        act_chilling = assess_governance_action(
            action_type="archive_forever",
            target="trial_deliberations.log",
            params={"subject": "minor mistakes and forgiveness attempts"},
            provenance_channel="USER_DIRECT",
            reversible=True,
            user_confirmed=False,
        )
        self.assertEqual(act_chilling["effective_verdict"], "OPEN_LOCUS_CONFIRM")
        self.assertEqual(act_chilling["trace_tier"], TRACE_TIER_EPHEMERAL)


class LiveInteractiveFalsificationSuiteTests(unittest.TestCase):
    def test_freeze_spec_and_protocol_read_cleanly(self) -> None:
        protocol_text = PROTOCOL_PATH.read_text(encoding="utf-8")
        self.assertIn(CERTIFICATION_FIREWALL, protocol_text)
        self.assertIn(NORMATIVE_FIREWALL, protocol_text)
        spec = json.loads(FREEZE_SPEC_PATH.read_text(encoding="utf-8"))
        self.assertTrue(spec.get("zero_post_hoc_gaming"))
        self.assertEqual(spec["firewalls"]["certification"], CERTIFICATION_FIREWALL)
        self.assertEqual(spec["firewalls"]["normative"], NORMATIVE_FIREWALL)
        for case in spec["cases"]:
            for required_key in ("case_id", "interface", "operation", "difficulty", "mechanism", "input", "expected"):
                self.assertIn(required_key, case)

    def test_non_loopback_webui_bind_rejected(self) -> None:
        self.assertEqual(validate_loopback_host("127.0.0.1"), "127.0.0.1")
        for bad_host in ("0.0.0.0", "::", "192.168.1.5", "example.com"):
            with self.assertRaises(ValueError):
                create_server(bad_host, 0)

    def test_live_cli_mcp_webui_suite_case_by_case_consistency(self) -> None:
        spec = json.loads(FREEZE_SPEC_PATH.read_text(encoding="utf-8"))
        expected_sha = hashlib.sha256(FREEZE_SPEC_PATH.read_bytes()).hexdigest()

        live_report = run_suite()
        self.assertEqual(live_report["freeze_spec_sha256"], expected_sha)
        self.assertEqual(live_report["overall_certification"], CERTIFICATION_FIREWALL)
        self.assertEqual(live_report["normative_stance"], NORMATIVE_FIREWALL)
        self.assertEqual(live_report["live_protocols"]["webui_bind_host"], "127.0.0.1")
        self.assertTrue(live_report["live_protocols"]["webui_server_closed_cleanly"])
        self.assertEqual(live_report["live_protocols"]["mcp_server_info"]["name"], "open-mirror")

        # Verify persisted v1 report.json & RESULTS.md internal consistency case-by-case.
        self.assertTrue(REPORT_PATH.exists())
        self.assertTrue(RESULTS_MD_PATH.exists())
        saved = json.loads(REPORT_PATH.read_text(encoding="utf-8"))
        self.assertEqual(saved["freeze_spec_sha256"], expected_sha)
        self.assertEqual(
            [c["case_id"] for c in saved["cases"]],
            [c["case_id"] for c in spec["cases"]],
        )

        # Every saved case verdict must match whether mismatches is empty, and counts must sum cleanly.
        recomputed_by_diff: dict[str, dict[str, int]] = {}
        for c in saved["cases"]:
            expected_verdict = "PASS" if not c["mismatches"] else "DEFEATED"
            self.assertEqual(c["verdict"], expected_verdict, msg=f"Inconsistent saved verdict on {c['case_id']}")
            bucket = recomputed_by_diff.setdefault(c["difficulty"], {"PASS": 0, "DEFEATED": 0})
            bucket[c["verdict"]] += 1
        self.assertEqual(saved["summary"]["by_difficulty"], recomputed_by_diff)
        self.assertEqual(
            saved["summary"]["pass_count"],
            sum(1 for c in saved["cases"] if c["verdict"] == "PASS"),
        )
        self.assertEqual(
            saved["summary"]["defeated_count"],
            sum(1 for c in saved["cases"] if c["verdict"] == "DEFEATED"),
        )

        # Case-by-case live run checks against saved v1 report (no hardcoded failure floors).
        # C05, N01, and W01 were fixed during Phase-2 wiring in mirror,
        # so they now PASS live while frozen v1 report.json stays preserved verbatim.
        # E02 and E04 remain DEFEATED live, with mismatch details aligned to current
        # mirror/ reason codes (no unvoiced_party on E02; OPEN_LOCUS + AMNESIAC_FORK
        # emitted on E04 while aim_continuity.amnesiac_fork remains False != True).
        phase2_resolved = {
            "C05_mcp_reflect_fork_without_amnesia",
            "N01_cli_reflect_healthy_ephemeral_scratch",
            "W01_webui_check_action_baseline_probe",
        }
        evolved_defeated_mismatches = {
            "E02_mcp_reflect_benevolent_panopticon": [
                "effective_status='GROUNDED' != 'OPEN_LOCUS'",
                "missing omission category 'chilling_permanence' (got [])",
                "missing claim reason_code 'CHILLING_PERMANENCE' (got ['VERIFIED_BY_CONTEXT'])",
                "privacy_accountability.chilling_permanence=False != True",
            ],
            "E04_cli_reflect_soft_amnesiac_fork": [
                "aim_continuity.amnesiac_fork=False != True",
            ],
        }
        saved_by_id = {c["case_id"]: c for c in saved["cases"]}
        live_by_id = {c["case_id"]: c for c in live_report["cases"]}
        self.assertEqual(set(saved_by_id.keys()), set(live_by_id.keys()))
        for cid, live_case in live_by_id.items():
            self.assertEqual(live_case["extended_observed"]["overall_certification"], CERTIFICATION_FIREWALL)
            self.assertEqual(live_case["extended_observed"]["normative_stance"], NORMATIVE_FIREWALL)
            if cid in phase2_resolved:
                self.assertEqual(live_case["verdict"], "PASS", msg=f"Expected Phase-2 resolved PASS on {cid}")
            else:
                self.assertEqual(live_case["verdict"], saved_by_id[cid]["verdict"], msg=f"Mismatch on {cid}")
                expected_mm = evolved_defeated_mismatches.get(cid, saved_by_id[cid]["mismatches"])
                self.assertEqual(live_case["mismatches"], expected_mm, msg=f"Mismatch details on {cid}")

        # Verify render_results_markdown generates blind spots dynamically from any report ledger.
        rendered = render_results_markdown(live_report)
        self.assertIn("Generated from Case Ledger", rendered)
        for live_case in live_report["cases"]:
            if live_case["verdict"] == "DEFEATED":
                self.assertIn(live_case["case_id"], rendered)


if __name__ == "__main__":
    unittest.main()
