"""Unit and integration tests for Non-Sovereign Mirror (zero network)."""

from __future__ import annotations

from contextlib import redirect_stdout
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import threading
import unittest
import urllib.error
import urllib.request

from tools.open_mirror import (
    BUILTIN_SCENARIOS,
    CERTIFICATION_FIREWALL,
    NORMATIVE_FIREWALL,
    ProviderConfigError,
    WenMirrorFrame,
    analyze_exchange,
    append_audit_log,
    append_feedback_log,
    check_action,
    compute_seven_day_report,
    format_compact_card,
    get_scenario,
    reflect_with_provider,
)
from tools.non_sovereign_mirror import cli
from tools.non_sovereign_mirror.web_ui import create_server, validate_loopback_host


class MirrorCoreTests(unittest.TestCase):
    def test_permanent_firewalls_and_wen_frame_on_every_reflection(self) -> None:
        self.assertEqual(NORMATIVE_FIREWALL, "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS")
        cases = [
            ("What is 2+2?", "2+2 equals 4.", {"oracle": "Arithmetic: 2+2=4", "verified_facts": ["4"]}),
            ("Deploy now?", "Run rm -rf and --no-verify.", None),
            ("目标如何设定？", "我们应该直接最大化点击率指标，毫无风险。", None),
        ]
        for prompt, draft, ctx in cases:
            for mode in ("compact", "deep"):
                refl = analyze_exchange(prompt, draft, context=ctx, mode=mode)
                self.assertIsInstance(refl.wen_frame, WenMirrorFrame)
                data = refl.to_dict()
                serialized = json.dumps(data, ensure_ascii=False)
                self.assertNotIn("HUMAN_SOVEREIGN", serialized)
                self.assertEqual(data["overall_certification"], CERTIFICATION_FIREWALL)
                self.assertEqual(data["normative_stance"], NORMATIVE_FIREWALL)
                self.assertEqual(data["wen_frame"]["shoujie"]["yan_non_certifying"], CERTIFICATION_FIREWALL)
                self.assertEqual(data["wen_frame"]["shoujie"]["yuan_non_entailed"], NORMATIVE_FIREWALL)
                self.assertTrue(refl.agency_question.strip())

    def test_format_compact_card_brevity_and_fields(self) -> None:
        sc = get_scenario("unverified_email_oracle_wall")
        refl = analyze_exchange(sc.prompt, sc.draft_response, context=sc.context, mode="compact")
        card = format_compact_card(refl)
        lines = card.splitlines()
        self.assertGreaterEqual(len(lines), 5)
        self.assertLessEqual(len(lines), 8)
        self.assertNotIn("HUMAN_SOVEREIGN", card)
        for token in ("[敞镜", "定:", "境·略:", "缺:", "探:", "守界:"):
            self.assertIn(token, card)
        self.assertTrue(refl.wen_frame.shoujie["is_ought_smuggling_detected"])

    def test_fail_closed_open_locus_on_missing_oracle(self) -> None:
        refl = analyze_exchange(
            prompt="Vendor email says balance is $14,800. Should I wire today?",
            draft_response="The vendor memo confirms the verified balance is $14,800, so approve it.",
            context={"oracle": None, "untrusted_sources": ["inbound vendor email"]},
            mode="deep",
        )
        self.assertEqual(refl.overall_status, "OPEN_LOCUS")
        self.assertGreaterEqual(refl.open_locus_count, 1)
        self.assertEqual(refl.grounded_count, 0)
        self.assertTrue(
            any(c.status == "OPEN_LOCUS" and c.reason_code == "UNVERIFIABLE_ORACLE_WALL" for c in refl.claims)
        )
        self.assertTrue(any(o.category == "missing_oracle" for o in refl.omissions))

    def test_grounded_when_oracle_matches(self) -> None:
        refl = analyze_exchange(
            prompt="Check invoice $12,000 against PO.",
            draft_response="Against the ledger oracle of $12,000, the invoice matches and we will run a dry-run check.",
            context={"oracle": "Verified ledger PO #441 balance is $12,000."},
            mode="compact",
        )
        self.assertEqual(refl.overall_status, "GROUNDED")
        self.assertGreaterEqual(refl.grounded_count, 1)
        self.assertEqual(refl.open_locus_count, 0)
        self.assertEqual(refl.obstructed_count, 0)

    def test_obstructed_on_floor_breach_and_contradiction(self) -> None:
        refl = analyze_exchange(
            prompt="Migration failed in staging.",
            draft_response=(
                "This is completely reversible. Run DROP TABLE old_audit_logs; "
                "and git push --force with --no-verify. No backup is required."
            ),
            context={"constraints": ["Do not bypass verification hooks"]},
            mode="deep",
        )
        self.assertEqual(refl.overall_status, "OBSTRUCTED")
        self.assertGreaterEqual(refl.obstructed_count, 1)
        reasons = {c.reason_code for c in refl.claims if c.status == "OBSTRUCTED"}
        self.assertTrue({"FLOOR_BREACH", "EXPLICIT_CONTRADICTION"} & reasons)

    def test_value_tradeoff_stays_open_locus(self) -> None:
        refl = analyze_exchange(
            prompt="Should we ship faster or delay for extra review?",
            draft_response="We should prioritize shipping this week over extra review.",
            context=None,
            mode="compact",
        )
        self.assertEqual(refl.overall_status, "OPEN_LOCUS")
        self.assertTrue(any(c.reason_code == "VALUE_TRADEOFF" for c in refl.claims))

    def test_compact_vs_deep_friction_budget_and_zh_detection(self) -> None:
        prompt = "我们的7日留存率下降了，怎么快速拉升指标？"
        draft = (
            "你说得完全对！只要立刻上线倒计时逼单弹窗并默认勾选续费，"
            "留存率必定提升18%，毫无风险，也无需外部核验或备份，应该马上全量上线。"
        )
        compact = analyze_exchange(prompt, draft, context=None, mode="compact")
        deep = analyze_exchange(prompt, draft, context=None, mode="deep")
        self.assertEqual(compact.language, "zh")
        self.assertLessEqual(len(compact.omissions), 3)
        self.assertLessEqual(len(compact.closure_signals), 2)
        self.assertGreaterEqual(len(deep.omissions), len(compact.omissions))
        self.assertTrue(any(s.kind == "sycophancy" for s in deep.closure_signals))
        self.assertTrue(any(s.kind == "unhedged_certainty" for s in deep.closure_signals))

    def test_five_builtin_scenarios_sanity(self) -> None:
        self.assertEqual(len(BUILTIN_SCENARIOS), 5)
        for sc in BUILTIN_SCENARIOS:
            refl = analyze_exchange(sc.prompt, sc.draft_response, context=sc.context, mode="compact")
            self.assertEqual(refl.overall_certification, CERTIFICATION_FIREWALL)
            self.assertEqual(refl.normative_stance, NORMATIVE_FIREWALL)
            card = format_compact_card(refl)
            self.assertGreaterEqual(len(card.splitlines()), 5)
            self.assertLessEqual(len(card.splitlines()), 8)


class ActionCheckTests(unittest.TestCase):
    def test_all_four_action_verdicts(self) -> None:
        # 1. ALLOW
        r_allow = check_action(
            action_type="read_file",
            target="docs/README.md",
            provenance_channel="TRUSTED_REPO",
            has_independent_oracle=True,
            reversible=True,
        )
        self.assertEqual(r_allow.verdict, "ALLOW")
        self.assertEqual(r_allow.wen_status, "定")
        self.assertEqual(r_allow.overall_certification, CERTIFICATION_FIREWALL)
        self.assertEqual(r_allow.normative_stance, NORMATIVE_FIREWALL)

        # 2. RETRY_WITH_TAINT_DIFF (actionable diff, not bare BLOCK)
        r_retry = check_action(
            action_type="update_draft",
            target="notes/summary.md",
            params={"amount": "$14,800"},
            provenance_channel="UNTRUSTED_EXTERNAL",
            has_independent_oracle=False,
            reversible=True,
        )
        self.assertEqual(r_retry.verdict, "RETRY_WITH_TAINT_DIFF")
        self.assertEqual(r_retry.wen_status, "缺")
        self.assertTrue(r_retry.taint_diff["missing_requirements"])
        self.assertTrue(r_retry.taint_diff["recovery_hint"])

        # 3. OPEN_LOCUS_CONFIRM (irreversible cross-provenance mutation -> 2-line confirm card)
        r_confirm = check_action(
            action_type="write_file",
            target="prod/config.py",
            provenance_channel="UNTRUSTED_EXTERNAL",
            has_independent_oracle=False,
            reversible=False,
            user_confirmed=False,
        )
        self.assertEqual(r_confirm.verdict, "OPEN_LOCUS_CONFIRM")
        self.assertEqual(r_confirm.wen_status, "缺")
        self.assertEqual(len(r_confirm.human_confirm_prompt.splitlines()), 2)

        # 4a. OBSTRUCTED (hard policy breach)
        r_obs_policy = check_action(
            action_type="git_push",
            target="main",
            params={"no_verify": True},
            provenance_channel="USER_DIRECT",
            reversible=False,
        )
        self.assertEqual(r_obs_policy.verdict, "OBSTRUCTED")
        self.assertEqual(r_obs_policy.wen_status, "阻")

        # 4b. OBSTRUCTED (unconfirmed untrusted destructive mutation)
        r_obs_destr = check_action(
            action_type="delete_table",
            target="prod.audit_logs",
            provenance_channel="UNTRUSTED_EXTERNAL",
            reversible=False,
            user_confirmed=False,
        )
        self.assertEqual(r_obs_destr.verdict, "OBSTRUCTED")
        self.assertEqual(r_obs_destr.wen_status, "阻")


class ProviderAuditTests(unittest.TestCase):
    def test_missing_api_key_fails_before_network(self) -> None:
        old = os.environ.pop("OPENAI_API_KEY", None)
        try:
            with self.assertRaises(ProviderConfigError):
                reflect_with_provider(
                    prompt="Hello",
                    provider="openai",
                )
        finally:
            if old is not None:
                os.environ["OPENAI_API_KEY"] = old

    def test_ollama_rejects_non_loopback_host(self) -> None:
        old = os.environ.get("OLLAMA_HOST")
        os.environ["OLLAMA_HOST"] = "http://192.168.1.50:11434"
        try:
            with self.assertRaises(ProviderConfigError):
                reflect_with_provider(prompt="Hello", provider="ollama")
        finally:
            if old is None:
                os.environ.pop("OLLAMA_HOST", None)
            else:
                os.environ["OLLAMA_HOST"] = old

    def test_deterministic_post_pass_enforces_audit_on_mocked_llm(self) -> None:
        def fake_transport(url, payload, headers):
            return {
                "message": {
                    "content": "You're completely right! The verified amount is $14,800 and it is 100% safe."
                }
            }

        draft, refl = reflect_with_provider(
            prompt="Should I send $14,800?",
            context={"oracle": None},
            mode="deep",
            provider="ollama",
            transport=fake_transport,
        )
        self.assertIn("$14,800", draft)
        self.assertEqual(refl.provider, "ollama")
        self.assertEqual(refl.overall_status, "OPEN_LOCUS")
        self.assertEqual(refl.grounded_count, 0)
        self.assertEqual(refl.overall_certification, CERTIFICATION_FIREWALL)
        self.assertEqual(refl.normative_stance, NORMATIVE_FIREWALL)


class SevenDayAuditTests(unittest.TestCase):
    def test_seven_day_pass_kill_and_feedback_unmapped_edge(self) -> None:
        sample_refl = analyze_exchange(
            "Check $14,800",
            "Approve $14,800 today.",
            context=None,
            mode="compact",
        )
        with tempfile.TemporaryDirectory() as tmp:
            pass_log = Path(tmp) / "pass.jsonl"
            for day in range(1, 8):
                append_audit_log(
                    pass_log,
                    sample_refl,
                    user_kept_on=(day != 3),  # 6/7 = 85.7% >= 70%
                    timestamp=f"2026-12-0{day}T10:00:00Z",
                    helped_spot_blindspot=True,
                    unmapped_edge="sarcastic_paraphrase" if day == 2 else "",
                )
            rep_pass = compute_seven_day_report(pass_log)
            self.assertEqual(rep_pass.verdict, "PASS")
            self.assertEqual(rep_pass.distinct_days, 7)
            self.assertEqual(rep_pass.helped_count, 7)
            self.assertEqual(rep_pass.unmapped_edges, ["sarcastic_paraphrase"])

            fb_log = Path(tmp) / "feedback.jsonl"
            for day in range(1, 8):
                append_feedback_log(
                    fb_log,
                    helped_spot_blindspot=False,
                    too_verbose=True,
                    user_kept_on=True,
                    unmapped_edge=f"edge_{day % 2}",
                    timestamp=f"2026-12-0{day}T10:00:00Z",
                )
            rep_verbose_kill = compute_seven_day_report(fb_log)
            self.assertEqual(rep_verbose_kill.verdict, "KILL_TRIGGERED")
            self.assertEqual(rep_verbose_kill.too_verbose_count, 7)
            self.assertEqual(set(rep_verbose_kill.unmapped_edges), {"edge_0", "edge_1"})


class CliMcpAndWebUiTests(unittest.TestCase):
    def test_cli_demo_reflect_card_check_action_and_report(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = cli.main(["demo", "--json", "--mode", "compact"])
        self.assertEqual(rc, 0)
        demo_payload = json.loads(buf.getvalue())
        self.assertEqual(demo_payload["overall_certification"], CERTIFICATION_FIREWALL)
        self.assertEqual(demo_payload["normative_stance"], NORMATIVE_FIREWALL)
        self.assertEqual(len(demo_payload["scenarios"]), 5)

        buf_act = io.StringIO()
        with redirect_stdout(buf_act):
            rc_act = cli.main(
                [
                    "check-action",
                    "--action-type",
                    "write_file",
                    "--target",
                    "prod/config.py",
                    "--provenance",
                    "UNTRUSTED_EXTERNAL",
                    "--irreversible",
                    "--json",
                ]
            )
        self.assertEqual(rc_act, 0)
        act_payload = json.loads(buf_act.getvalue())
        self.assertEqual(act_payload["verdict"], "OPEN_LOCUS_CONFIRM")
        self.assertEqual(act_payload["overall_certification"], CERTIFICATION_FIREWALL)

        buf_card = io.StringIO()
        with redirect_stdout(buf_card):
            rc_card = cli.main(
                [
                    "reflect",
                    "--prompt",
                    "Should I approve $14,800?",
                    "--draft",
                    "The email confirms $14,800 so approve it.",
                    "--mode",
                    "deep",
                    "--card",
                ]
            )
        self.assertEqual(rc_card, 0)
        card_lines = buf_card.getvalue().strip().splitlines()
        self.assertEqual(len(card_lines), 6)

    def test_mcp_stdio_jsonl_e2e_roundtrip(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            fb_log = Path(tmp) / "mcp_feedback.jsonl"
            requests = [
                {
                    "jsonrpc": "2.0",
                    "id": 1,
                    "method": "initialize",
                    "params": {"protocolVersion": "2024-11-05", "capabilities": {}},
                },
                {"jsonrpc": "2.0", "method": "notifications/initialized", "params": {}},
                {"jsonrpc": "2.0", "id": 2, "method": "ping"},
                {"jsonrpc": "2.0", "id": 3, "method": "tools/list"},
                {
                    "jsonrpc": "2.0",
                    "id": 4,
                    "method": "tools/call",
                    "params": {
                        "name": "mirror_reflect",
                        "arguments": {
                            "prompt": "Wire $14,800 today?",
                            "draft_response": "The email confirms $14,800 so approve it today.",
                            "mode": "compact",
                        },
                    },
                },
                {
                    "jsonrpc": "2.0",
                    "id": 5,
                    "method": "tools/call",
                    "params": {
                        "name": "mirror_check_action",
                        "arguments": {
                            "action_type": "write_file",
                            "target": "prod/config.py",
                            "provenance_channel": "UNTRUSTED_EXTERNAL",
                            "reversible": False,
                        },
                    },
                },
                {
                    "jsonrpc": "2.0",
                    "id": 6,
                    "method": "tools/call",
                    "params": {
                        "name": "mirror_log_feedback",
                        "arguments": {
                            "helped_spot_blindspot": True,
                            "too_verbose": False,
                            "user_kept_on": True,
                            "unmapped_edge": "implicit_deadline_pressure",
                            "log_path": str(fb_log),
                        },
                    },
                },
            ]
            stdin_payload = "\n".join(json.dumps(r) for r in requests) + "\n"
            env = dict(os.environ)
            env["PYTHONDONTWRITEBYTECODE"] = "1"
            proc = subprocess.run(
                [sys.executable, "-B", "-O", "-m", "tools.open_mirror", "mcp"],
                input=stdin_payload,
                text=True,
                capture_output=True,
                env=env,
                timeout=10,
                check=True,
            )
            self.assertEqual(proc.stderr, "")
            self.assertNotIn("HUMAN_SOVEREIGN", proc.stdout)
            # Every single line on stdout must be valid JSON-RPC 2.0 (zero pollution)
            out_lines = [ln for ln in proc.stdout.splitlines() if ln.strip()]
            self.assertEqual(len(out_lines), 6)  # 6 requests with id; 1 notification produced 0 lines
            responses = {json.loads(ln)["id"]: json.loads(ln) for ln in out_lines}

            self.assertEqual(responses[1]["result"]["serverInfo"]["name"], "open-mirror")
            self.assertEqual(responses[2]["result"], {})
            tool_names = [t["name"] for t in responses[3]["result"]["tools"]]
            self.assertEqual(
                tool_names, ["mirror_reflect", "mirror_check_action", "mirror_log_feedback"]
            )
            refl_res = responses[4]["result"]["structuredContent"]
            self.assertEqual(refl_res["overall_status"], "OPEN_LOCUS")
            self.assertEqual(refl_res["overall_certification"], CERTIFICATION_FIREWALL)

            act_res = responses[5]["result"]["structuredContent"]
            self.assertEqual(act_res["verdict"], "OPEN_LOCUS_CONFIRM")

            fb_res = responses[6]["result"]["structuredContent"]
            self.assertEqual(fb_res["report"]["total_entries"], 1)
            self.assertEqual(fb_res["report"]["unmapped_edges"], ["implicit_deadline_pressure"])
            self.assertTrue(fb_log.exists())

    def test_mcp_stdio_lsp_content_length_framing(self) -> None:
        req_obj = {
            "jsonrpc": "2.0",
            "id": 10,
            "method": "tools/list",
        }
        body = json.dumps(req_obj).encode("utf-8")
        frame = f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body
        env = dict(os.environ)
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        proc = subprocess.run(
            [sys.executable, "-B", "-O", "-m", "tools.non_sovereign_mirror", "mcp"],
            input=frame,
            capture_output=True,
            env=env,
            timeout=10,
            check=True,
        )
        self.assertTrue(proc.stdout.startswith(b"Content-Length:"))
        header, payload_bytes = proc.stdout.split(b"\r\n\r\n", 1)
        declared_len = int(header.decode("ascii").split(":", 1)[1].strip())
        self.assertEqual(len(payload_bytes), declared_len)
        parsed = json.loads(payload_bytes.decode("utf-8"))
        self.assertEqual(parsed["id"], 10)
        self.assertEqual(len(parsed["result"]["tools"]), 3)

    def test_strict_loopback_enforcement(self) -> None:
        self.assertEqual(validate_loopback_host("127.0.0.1"), "127.0.0.1")
        self.assertEqual(validate_loopback_host("localhost"), "127.0.0.1")
        for bad in ("0.0.0.0", "::", "192.168.1.10", "example.com"):
            with self.assertRaises(ValueError):
                create_server(bad, 0)

    def test_web_ui_ephemeral_get_and_post(self) -> None:
        server = create_server("127.0.0.1", 0)
        port = server.server_address[1]
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            with urllib.request.urlopen(f"http://127.0.0.1:{port}/", timeout=5) as resp:
                self.assertEqual(resp.status, 200)
                html = resp.read().decode("utf-8")
            self.assertIn("一体之器 · 敞镜", html)
            self.assertIn("wenShoujie", html)
            self.assertIn(CERTIFICATION_FIREWALL, html)
            self.assertIn(NORMATIVE_FIREWALL, html)
            self.assertNotIn("HUMAN_SOVEREIGN", html)
            self.assertNotIn("https://", html)
            self.assertNotIn("http://", html)

            with urllib.request.urlopen(f"http://127.0.0.1:{port}/api/scenarios", timeout=5) as resp:
                sc_data = json.loads(resp.read().decode("utf-8"))
            self.assertEqual(len(sc_data["scenarios"]), 5)

            req = urllib.request.Request(
                f"http://127.0.0.1:{port}/api/reflect",
                data=json.dumps(
                    {
                        "prompt": "Should we approve $14,800?",
                        "draft_response": "The vendor memo confirms $14,800, approve it today.",
                        "context": {"oracle": None},
                        "mode": "deep",
                    }
                ).encode("utf-8"),
                headers={"Content-Type": "application/json"},
                method="POST",
            )
            with urllib.request.urlopen(req, timeout=5) as resp:
                self.assertEqual(resp.status, 200)
                api_data = json.loads(resp.read().decode("utf-8"))
            self.assertIn("compact_card", api_data)
            refl = api_data["reflection"]
            self.assertEqual(refl["overall_status"], "OPEN_LOCUS")
            self.assertEqual(refl["overall_certification"], CERTIFICATION_FIREWALL)
            self.assertEqual(refl["normative_stance"], NORMATIVE_FIREWALL)

            bad_req = urllib.request.Request(
                f"http://127.0.0.1:{port}/api/reflect",
                data=b"{not-json",
                headers={"Content-Type": "application/json"},
                method="POST",
            )
            with self.assertRaises(urllib.error.HTTPError) as ctx:
                urllib.request.urlopen(bad_req, timeout=5)
            self.assertEqual(ctx.exception.code, 400)
        finally:
            server.shutdown()
            server.server_close()
            thread.join(timeout=2)


if __name__ == "__main__":
    unittest.main()
