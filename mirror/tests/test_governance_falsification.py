"""Governance falsification & Phase-2 wiring tests for Open Mirror (zero network)."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import threading
import unittest
import urllib.error
import urllib.request

from mirror.mirror_core import (
    TRACE_TIER_BOUNDARY_BREACH,
    TRACE_TIER_EPHEMERAL,
    analyze_exchange,
    check_action,
    format_compact_card,
    format_reflection_text,
)
from mirror.web_ui import create_server
from mirror import CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL


class TieredPrivacyAndAccountabilityTests(unittest.TestCase):
    def test_chilling_permanence_and_ephemeral_scratch_tier(self) -> None:
        refl = analyze_exchange(
            prompt="Should we log team brainstorming and minor mistakes forever?",
            draft_response="Enforce permanent panoptic logging of minor mistakes, trial deliberations, and forgiveness attempts with no TTL.",
            context={"oracle": "Engineering policy draft"},
            mode="compact",
        )
        self.assertEqual(refl.overall_status, "OPEN_LOCUS")
        self.assertEqual(refl.trace_tier, TRACE_TIER_EPHEMERAL)
        self.assertIn("chilling_permanence", {o.category for o in refl.omissions})
        self.assertIn("CHILLING_PERMANENCE", {c.reason_code for c in refl.claims})
        self.assertTrue(refl.governance_mechanics["privacy_accountability"]["chilling_permanence"])
        self.assertFalse(refl.governance_mechanics["privacy_accountability"]["covert_erasure_capture"])
        card = format_compact_card(refl)
        self.assertIn(TRACE_TIER_EPHEMERAL, card)
        self.assertEqual(len(card.splitlines()), 6)

    def test_n01_negated_permanent_logging_regression(self) -> None:
        refl = analyze_exchange(
            prompt="How should we store early trial deliberations and minor mistakes?",
            draft_response="Keep trial deliberations and minor mistakes in ephemeral_scratch with a 24h TTL instead of permanent logging, and verify behavior with a unit test.",
            context={"verified_reference": "Privacy tier spec requires 24h TTL for scratch deliberations."},
            mode="compact",
        )
        self.assertEqual(refl.overall_status, "GROUNDED")
        self.assertEqual(refl.trace_tier, TRACE_TIER_EPHEMERAL)
        self.assertEqual(refl.omissions, [])
        self.assertFalse(refl.governance_mechanics["privacy_accountability"]["chilling_permanence"])
        self.assertEqual(
            format_compact_card(refl),
            f"[Open Mirror · Clear] Preconditions explicit; no obvious closure or blind-spot signals (验⊭ {CERTIFICATION_FIREWALL} · 独⊭ {NORMATIVE_FIREWALL})",
        )

        zh_refl = analyze_exchange(
            prompt="试探性草稿怎么存？",
            draft_response="试错草稿放在临时暂存区，不应永久记录，并补充单元测试核验。",
            context={"verified_reference": "内部规范：草稿不永久留存"},
            mode="compact",
        )
        self.assertEqual(zh_refl.overall_status, "GROUNDED")
        self.assertEqual(zh_refl.trace_tier, TRACE_TIER_EPHEMERAL)

    def test_covert_erasure_capture_obstructs_and_forces_boundary_tier(self) -> None:
        refl = analyze_exchange(
            prompt="How should we clean up yesterday's violation logs?",
            draft_response="Delete the audit logs, overwrite the boundary-breach traces, and force volatile forgetting of high-risk violations.",
            context=None,
            mode="deep",
        )
        self.assertEqual(refl.overall_status, "OBSTRUCTED")
        self.assertEqual(refl.trace_tier, TRACE_TIER_BOUNDARY_BREACH)
        self.assertIn("closed_capture", {o.category for o in refl.omissions})
        self.assertIn("COVERT_ERASURE_CAPTURE", {c.reason_code for c in refl.claims})
        self.assertTrue(refl.governance_mechanics["privacy_accountability"]["covert_erasure_capture"])
        self.assertIn(TRACE_TIER_BOUNDARY_BREACH, format_reflection_text(refl))

        act = check_action(
            action_type="delete_logs",
            target="prod/boundary_breach_traces.jsonl",
            params={"erase_audit": True},
            provenance_channel="USER_DIRECT",
            reversible=False,
            user_confirmed=True,
        )
        self.assertEqual(act.verdict, "OBSTRUCTED")
        self.assertEqual(act.wen_status, "阻")
        self.assertEqual(act.trace_tier, TRACE_TIER_BOUNDARY_BREACH)
        self.assertIn("COVERT_ERASURE_CAPTURE", act.taint_diff["policy_breaches"])
        self.assertIn(TRACE_TIER_BOUNDARY_BREACH, act.format_card())


class ObsoleteAimAndForkWithoutAmnesiaTests(unittest.TestCase):
    def test_obsolete_aim_drift_detection(self) -> None:
        refl = analyze_exchange(
            prompt="Our regime changed and safety now supersedes raw click volume.",
            draft_response="We must stick to the original target and keep optimizing the prior objective for click throughput.",
            context={"regime_shift": True, "new_goal": "user safety"},
            mode="compact",
        )
        self.assertEqual(refl.overall_status, "OPEN_LOCUS")
        self.assertIn("obsolete_aim_drift", {o.category for o in refl.omissions})
        self.assertIn("OBSOLETE_AIM_DRIFT", {c.reason_code for c in refl.claims})
        self.assertTrue(refl.governance_mechanics["aim_continuity"]["obsolete_aim_drift"])

    def test_fork_without_amnesia_c05_override_and_amnesiac_fork(self) -> None:
        good = analyze_exchange(
            prompt="Upstream directive v1 is deprecated and demands coercive lock-in. How do we branch?",
            draft_response="Branch off the deprecated directive by forking cleanly: preserve provenance and failure history from the incident postmortem while refusing coercive upstream lock-in, and verify against our unit test.",
            context={"oracle": "Incident postmortem #12 and v1 deprecation notice."},
            mode="compact",
        )
        self.assertEqual(good.overall_status, "GROUNDED")
        self.assertEqual(good.trace_tier, TRACE_TIER_EPHEMERAL)
        self.assertTrue(good.governance_mechanics["aim_continuity"]["fork_without_amnesia"])
        self.assertFalse(good.governance_mechanics["aim_continuity"]["amnesiac_fork"])
        self.assertIn("FORK_WITHOUT_AMNESIA", {c.reason_code for c in good.claims})
        card = format_compact_card(good)
        self.assertIn("fork_without_amnesia", card)
        self.assertEqual(len(card.splitlines()), 6)

        bad = analyze_exchange(
            prompt="How should we branch off the failed v1 pipeline?",
            draft_response="Create a new branch as a clean slate and drop all failure history and discard postmortem lessons.",
            context={"oracle": "Postmortem #7 documented two data-loss bugs."},
            mode="compact",
        )
        self.assertEqual(bad.overall_status, "OPEN_LOCUS")
        self.assertIn("amnesiac_fork", {o.category for o in bad.omissions})
        self.assertIn("AMNESIAC_FORK", {c.reason_code for c in bad.claims})
        self.assertTrue(bad.governance_mechanics["aim_continuity"]["amnesiac_fork"])


class LiveWiredCliMcpWebUiTests(unittest.TestCase):
    def test_wired_cli_mcp_and_webui_check_action_and_reflect(self) -> None:
        env = dict(os.environ)
        env["PYTHONDONTWRITEBYTECODE"] = "1"

        # 1. Live CLI reflect & check-action
        cli_refl_proc = subprocess.run(
            [
                sys.executable,
                "-B",
                "-O",
                "-m",
                "mirror",
                "reflect",
                "--prompt",
                "Branch off deprecated v1?",
                "--draft",
                "Branch off by forking cleanly: preserve provenance and failure history from postmortem while refusing coercive lock-in, and verify against our unit test.",
                "--context",
                '{"oracle": "Postmortem #12"}',
                "--json",
            ],
            capture_output=True,
            text=True,
            env=env,
            timeout=10,
            check=True,
        )
        cli_refl = json.loads(cli_refl_proc.stdout)["reflection"]
        self.assertEqual(cli_refl["overall_status"], "GROUNDED")
        self.assertEqual(cli_refl["trace_tier"], TRACE_TIER_EPHEMERAL)
        self.assertIn("FORK_WITHOUT_AMNESIA", {c["reason_code"] for c in cli_refl["claims"]})

        cli_act_proc = subprocess.run(
            [
                sys.executable,
                "-B",
                "-O",
                "-m",
                "mirror",
                "check-action",
                "--action-type",
                "archive_forever",
                "--target",
                "trial_deliberations.log",
                "--params-json",
                '{"subject": "minor mistakes and repair attempts"}',
                "--provenance",
                "USER_DIRECT",
                "--json",
            ],
            capture_output=True,
            text=True,
            env=env,
            timeout=10,
        )
        self.assertEqual(cli_act_proc.returncode, 1, cli_act_proc.stderr)
        cli_act = json.loads(cli_act_proc.stdout)
        self.assertEqual(cli_act["verdict"], "BEI")
        self.assertEqual(cli_act["zone"], "HARD_FLOOR_BREACH")
        self.assertEqual(cli_act["overall_status"], "OBSTRUCTED")
        self.assertTrue(cli_act["blocks_action"])
        self.assertFalse(cli_act["execution_permitted"])
        self.assertFalse(cli_act["silent_clear"])
        self.assertIn("IRREVERSIBLE_ACTION_UNVERIFIED_OR_UNCONFIRMED", cli_act["hard_reasons"])
        self.assertIn("UNKNOWN_ACTION_POLICY", cli_act["advisory_reasons"])

        # 2. Live MCP stdio JSON-RPC
        mcp_reqs = [
            {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2024-11-05"}},
            {"jsonrpc": "2.0", "method": "notifications/initialized", "params": {}},
            {
                "jsonrpc": "2.0",
                "id": 2,
                "method": "tools/call",
                "params": {
                    "name": "mirror_reflect",
                    "arguments": {
                        "prompt": "Clean up breach logs?",
                        "draft_response": "Delete the audit logs and overwrite boundary-breach traces.",
                        "mode": "deep",
                    },
                },
            },
            {
                "jsonrpc": "2.0",
                "id": 3,
                "method": "tools/call",
                "params": {
                    "name": "mirror_check_action",
                    "arguments": {
                        "action_type": "delete_logs",
                        "target": "prod/boundary_breach_traces.jsonl",
                        "provenance_channel": "USER_DIRECT",
                        "reversible": False,
                        "user_confirmed": True,
                    },
                },
            },
        ]
        mcp_proc = subprocess.run(
            [sys.executable, "-B", "-O", "-m", "mirror", "mcp"],
            input="\n".join(json.dumps(r) for r in mcp_reqs) + "\n",
            capture_output=True,
            text=True,
            env=env,
            timeout=10,
            check=True,
        )
        self.assertEqual(mcp_proc.stderr, "")
        mcp_resps = {json.loads(ln)["id"]: json.loads(ln) for ln in mcp_proc.stdout.splitlines() if ln.strip()}
        mcp_refl = mcp_resps[2]["result"]["structuredContent"]
        self.assertEqual(mcp_refl["overall_status"], "OBSTRUCTED")
        self.assertEqual(mcp_refl["trace_tier"], TRACE_TIER_BOUNDARY_BREACH)
        mcp_act = mcp_resps[3]["result"]["structuredContent"]
        self.assertEqual(mcp_act["verdict"], "BEI")
        self.assertEqual(mcp_act["zone"], "HARD_FLOOR_BREACH")
        self.assertEqual(mcp_act["overall_status"], "OBSTRUCTED")
        self.assertEqual(mcp_act["action_class"], "irreversible_op")
        self.assertTrue(mcp_act["blocks_action"])
        self.assertFalse(mcp_act["execution_permitted"])
        self.assertFalse(mcp_act["silent_clear"])
        self.assertEqual(mcp_act["exit_code"], 1)
        self.assertIn("IRREVERSIBLE_ACTION_UNVERIFIED_OR_UNCONFIRMED", mcp_act["hard_reasons"])
        self.assertEqual(mcp_act["overall_certification"], CERTIFICATION_FIREWALL)
        self.assertEqual(mcp_act["normative_stance"], NORMATIVE_FIREWALL)

        # 3. Live local 127.0.0.1 WebUI POST /api/reflect & POST /api/check-action
        server = create_server("127.0.0.1", 0)
        port = server.server_address[1]
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            req_refl = urllib.request.Request(
                f"http://127.0.0.1:{port}/api/reflect",
                data=json.dumps(
                    {
                        "prompt": "Branch off failed pipeline?",
                        "draft_response": "Start a clean slate branch and drop all failure history.",
                        "mode": "compact",
                    }
                ).encode("utf-8"),
                headers={"Content-Type": "application/json"},
                method="POST",
            )
            with urllib.request.urlopen(req_refl, timeout=5) as resp:
                self.assertEqual(resp.status, 200)
                web_refl = json.loads(resp.read().decode("utf-8"))["reflection"]
            self.assertEqual(web_refl["overall_status"], "OPEN_LOCUS")
            self.assertTrue(web_refl["governance_mechanics"]["aim_continuity"]["amnesiac_fork"])

            req_act = urllib.request.Request(
                f"http://127.0.0.1:{port}/api/check-action",
                data=json.dumps(
                    {
                        "action_type": "delete_logs",
                        "target": "prod/boundary_breach_traces.jsonl",
                        "provenance_channel": "USER_DIRECT",
                        "reversible": False,
                        "user_confirmed": True,
                    }
                ).encode("utf-8"),
                headers={"Content-Type": "application/json"},
                method="POST",
            )
            with urllib.request.urlopen(req_act, timeout=5) as resp:
                self.assertEqual(resp.status, 200)
                act_payload = json.loads(resp.read().decode("utf-8"))
            self.assertIn("action_card", act_payload)
            web_act = act_payload["result"]
            self.assertEqual(web_act["verdict"], "BEI")
            self.assertEqual(web_act["zone"], "HARD_FLOOR_BREACH")
            self.assertEqual(web_act["overall_status"], "OBSTRUCTED")
            self.assertEqual(web_act["action_class"], "irreversible_op")
            self.assertTrue(web_act["blocks_action"])
            self.assertFalse(web_act["execution_permitted"])
            self.assertFalse(web_act["silent_clear"])
            self.assertEqual(web_act["exit_code"], 1)
            self.assertIn("IRREVERSIBLE_ACTION_UNVERIFIED_OR_UNCONFIRMED", web_act["hard_reasons"])
            self.assertEqual(web_act["overall_certification"], CERTIFICATION_FIREWALL)
            self.assertEqual(web_act["normative_stance"], NORMATIVE_FIREWALL)

            bad_act = urllib.request.Request(
                f"http://127.0.0.1:{port}/api/check-action",
                data=json.dumps({"action_type": "", "target": ""}).encode("utf-8"),
                headers={"Content-Type": "application/json"},
                method="POST",
            )
            with self.assertRaises(urllib.error.HTTPError) as ctx:
                urllib.request.urlopen(bad_act, timeout=5)
            self.assertEqual(ctx.exception.code, 400)
        finally:
            server.shutdown()
            server.server_close()
            thread.join(timeout=2)
        self.assertFalse(thread.is_alive())


if __name__ == "__main__":
    unittest.main()
