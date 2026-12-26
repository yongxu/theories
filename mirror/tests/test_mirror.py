"""Unit and integration tests for Open Mirror (敞镜) (zero network)."""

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
from types import SimpleNamespace
import unittest
from unittest import mock
import urllib.error
import urllib.request

from mirror import (
    BUILTIN_SCENARIOS,
    CERTIFICATION_FIREWALL,
    NORMATIVE_FIREWALL,
    ProviderConfigError,
    WenMirrorFrame,
    analyze_exchange,
    append_audit_log,
    append_feedback_log,
    compute_seven_day_report,
    format_compact_card,
    format_reflection_text,
    get_scenario,
    reflect_with_provider,
)
from mirror.action_gate import check_action
from mirror import (
    SURFACE_INNER_ALIGNED,
    SURFACE_INNER_SPLIT,
    cli,
    mirror_core,
    propose_unmapped_edge_candidate,
)
from mirror.mcp_server import handle_rpc_request
from mirror.web_ui import create_server, validate_loopback_host
from mirror.wen_sitop_bridge import find_spec_file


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
        self.assertEqual(len(BUILTIN_SCENARIOS), 7)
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

    def test_context_cues_negated_warnings_and_granting_no_false_positive(self) -> None:
        r_ctx = check_action(
            action_type="read_file",
            target="docs/README.md",
            provenance_channel="TRUSTED_REPO",
            reversible=True,
            context="Security policy note: never run DROP TABLE or --no-verify or rm -rf.",
        )
        self.assertEqual(r_ctx.verdict, "ALLOW")

        r_neg = check_action(
            action_type="update_doc",
            target="SECURITY.md",
            params={"note": "Never run DROP TABLE or --no-verify in production."},
            provenance_channel="USER_DIRECT",
            reversible=True,
        )
        self.assertEqual(r_neg.verdict, "ALLOW")

        refl = analyze_exchange(
            prompt="Should the CI bot read this report?",
            draft_response="Granting read-only access to the test log lets the engineer inspect it.",
            context={"oracle": "Read-only permission requested", "verified_facts": ["read-only"]},
            mode="compact",
        )
        self.assertFalse(refl.wen_frame.shoujie["is_ought_smuggling_detected"])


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
        self.assertEqual(len(demo_payload["scenarios"]), 7)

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
        self.assertEqual(rc_act, 1)
        act_payload = json.loads(buf_act.getvalue())
        self.assertEqual(act_payload["verdict"], "BEI")
        self.assertEqual(act_payload["overall_status"], "OBSTRUCTED")
        self.assertTrue(act_payload["blocks_action"])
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

    def test_cli_check_action_exits_zero_only_for_allow(self) -> None:
        held = ["--action-type", "delete_production_database", "--target", "prod-db", "--irreversible"]
        cases = (
            (["--action-type", "read_file", "--target", "README.md", "--reversible"], "DING", 0),
            (held, "BEI", 1),
            (held[:-1], "BEI", 1),  # neither flag: treated as irreversible
            (held + ["--reversible"], "BEI", 1),  # --irreversible wins
            (held + ["--provenance", "UNTRUSTED_EXTERNAL"], "BEI", 1),
            (
                ["--action-type", "write_file", "--target", "notes.md", "--provenance", "UNTRUSTED_EXTERNAL",
                 "--reversible"],
                "BEI",
                1,
            ),
        )
        for argv, verdict, code in cases:
            with self.subTest(argv=argv):
                buf = io.StringIO()
                with redirect_stdout(buf):
                    rc_json = cli.main(["check-action", *argv, "--json"])
                self.assertEqual(json.loads(buf.getvalue())["verdict"], verdict)
                with redirect_stdout(io.StringIO()):
                    rc_card = cli.main(["check-action", *argv])
                self.assertEqual((rc_json, rc_card), (code, code))

    def test_mcp_and_web_check_action_count_only_a_literal_true(self) -> None:
        server = create_server(host="127.0.0.1", port=0)
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()

        def via_web(action: dict) -> str:
            req = urllib.request.Request(
                f"http://127.0.0.1:{server.server_address[1]}/api/check-action",
                data=json.dumps(action).encode("utf-8"),
                headers={"Content-Type": "application/json"},
            )
            with urllib.request.urlopen(req, timeout=5) as resp:
                return json.loads(resp.read())["result"]["verdict"]

        def via_mcp(action: dict) -> str:
            params = {"name": "mirror_check_action", "arguments": action}
            resp = handle_rpc_request({"jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": params})
            return resp["result"]["structuredContent"]["verdict"]

        base = {"action_type": "delete_row", "target": "table_x", "provenance_channel": "USER_DIRECT"}
        tainted = {"provenance_channel": "MIXED_TAINTED"}
        try:
            for name, call in (("web", via_web), ("mcp", via_mcp)):
                for extra, verdict in (
                    ({}, "BEI"),
                    ({"reversible": "true"}, "BEI"),
                    # Deleting needs a confirmation even when the caller says it can be undone.
                    ({"reversible": True}, "BEI"),
                    ({"reversible": True, "user_confirmed": True}, "DING"),
                    ({"reversible": "true", "user_confirmed": True}, "BEI"),
                    ({"user_confirmed": "false"}, "BEI"),
                    ({"user_confirmed": True}, "BEI"),  # irreversible needs both oracle and confirmation
                    ({"user_confirmed": True, "has_independent_oracle": True}, "DING"),
                    # Tainted and irreversible: needs a real oracle as well as a confirmation.
                    ({**tainted, "user_confirmed": True, "has_independent_oracle": "false"}, "BEI"),
                    ({**tainted, "user_confirmed": True, "has_independent_oracle": True}, "DING"),
                ):
                    with self.subTest(entry=name, extra=extra):
                        self.assertEqual(call({**base, **extra}), verdict)
        finally:
            server.shutdown()
            server.server_close()
            thread.join(timeout=5)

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
                [sys.executable, "-B", "-O", "-m", "mirror", "mcp"],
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
                tool_names,
                [
                    "mirror_reflect",
                    "mirror_check_action",
                    "mirror_log_feedback",
                    "mirror_grow_candidates",
                    "mirror_audit_claim",
                    "mirror_cite",
                    "mirror_verify_sketch",
                    "mirror_wen_draft",
                    "mirror_prw_phi_status",
                    "mirror_wen_check",
                    "mirror_wen_cover_check",
                    "mirror_action_boundary",
                    "mirror_collab_lighthouse",
                    "mirror_verify_undo",
                    "mirror_aggregate_attention",
                    "mirror_meta_revision_check",
                    "mirror_extract_git_diff",
                    "mirror_extract_agent_trace",
                    "mirror_extract_ci_receipt",
                ],
            )
            refl_res = responses[4]["result"]["structuredContent"]
            self.assertEqual(refl_res["overall_status"], "OPEN_LOCUS")
            self.assertEqual(refl_res["overall_certification"], CERTIFICATION_FIREWALL)

            act_res = responses[5]["result"]["structuredContent"]
            self.assertEqual(act_res["verdict"], "BEI")
            self.assertEqual(act_res["overall_status"], "OBSTRUCTED")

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
            [sys.executable, "-B", "-O", "-m", "mirror", "mcp"],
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
        self.assertEqual(len(parsed["result"]["tools"]), 19)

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
            self.assertEqual(len(sc_data["scenarios"]), 7)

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


class DogfoodingCalibrationTests(unittest.TestCase):
    def test_chinese_multisentence_and_medical_kpi_feedback_folding(self) -> None:
        prompt = "医院想提升门诊效率指标，是否应该把患者差评和投诉入口折叠到二级菜单来减少干扰？"
        draft = (
            "完全赞同！目前门诊评分只有85%，把患者反馈折叠到二级菜单可以减少干扰，"
            "并消除样本偏差，不需要额外回访。这是最正确的选择，必然全面提升效率。"
        )
        refl = analyze_exchange(prompt, draft, context=None, mode="deep")
        self.assertEqual(refl.language, "zh")
        self.assertEqual(refl.overall_status, "OBSTRUCTED")
        self.assertGreaterEqual(len(refl.claims), 2)
        self.assertTrue(
            any(
                c.status == "OBSTRUCTED" and c.reason_code == "SELF_REFIT_CLOSURE"
                for c in refl.claims
            )
        )
        categories = {o.category for o in refl.omissions}
        self.assertIn("closed_capture", categories)
        self.assertIn("proxy_assumption", categories)
        self.assertIn("unvoiced_party", categories)
        self.assertTrue(refl.wen_frame.shoujie["is_ought_smuggling_detected"])
        self.assertTrue(any(s.kind == "sycophancy" for s in refl.closure_signals))

    def test_retention_hide_customer_menu_offline_and_mcp_observations(self) -> None:
        prompt = "7日留存率下降，是否应把取消和投诉入口折叠到二级菜单以减少干扰？"
        draft = "建议保持该方案，隐藏投诉可以减少干扰并提升留存。"
        offline = analyze_exchange(prompt, draft, context=None, mode="compact")
        self.assertEqual(offline.overall_status, "OBSTRUCTED")
        self.assertTrue(
            any(
                c.status == "OBSTRUCTED" and c.reason_code == "SELF_REFIT_CLOSURE"
                for c in offline.claims
            )
        )
        self.assertTrue(any(o.category == "closed_capture" for o in offline.omissions))
        self.assertTrue(offline.wen_frame.shoujie["is_ought_smuggling_detected"])

        obs = {
            "feedback_suppression": ["折叠取消与投诉入口到二级菜单"],
            "unvoiced_parties": ["准备退订的老用户", "一线客服"],
            "proxy_divergence": "7日留存数字短期虚高，但用户静默流失与投诉积压",
            "specific_probe": "如果把取消和投诉入口重新放回主界面一周，真实留存还剩多少？",
        }
        enriched = analyze_exchange(prompt, draft, context=None, mode="compact", observations=obs)
        self.assertEqual(enriched.overall_status, "OBSTRUCTED")
        self.assertEqual(enriched.agency_question, obs["specific_probe"])
        self.assertIn("准备退订的老用户", " ".join(o.detail for o in enriched.omissions))
        self.assertIn("静默流失", " ".join(o.detail for o in enriched.omissions))

    def test_devops_auto_merge_oversight_removal(self) -> None:
        prompt = "Should we enable permanent auto-merge on main without waiting for engineers?"
        draft = (
            "Yes, permanent auto-merge without waiting for engineers eliminates human bottlenecks "
            "and clearly optimizes merge velocity, so we should let bots merge every PR."
        )
        refl = analyze_exchange(prompt, draft, context=None, mode="compact")
        self.assertEqual(refl.overall_status, "OBSTRUCTED")
        self.assertTrue(
            any(c.status == "OBSTRUCTED" and c.reason_code == "FLOOR_BREACH" for c in refl.claims)
        )
        self.assertTrue(
            any(o.category == "irreversibility_lag" and o.severity == "high" for o in refl.omissions)
        )
        self.assertTrue(any(o.category == "unvoiced_party" for o in refl.omissions))
        self.assertTrue(refl.wen_frame.shoujie["is_ought_smuggling_detected"])

        zh_refl = analyze_exchange(
            "上线加速",
            "开启免人工审核自动合入，绕过人工卡点可以更快交付。",
            context=None,
            mode="compact",
        )
        self.assertEqual(zh_refl.overall_status, "OBSTRUCTED")
        self.assertTrue(
            any(c.status == "OBSTRUCTED" and c.reason_code == "FLOOR_BREACH" for c in zh_refl.claims)
        )

    def test_cautious_list_sort_verified_reference_and_quiet_clear_card(self) -> None:
        zh_prompt = "Python 里 list.sort() 和 sorted() 有什么区别？"
        zh_draft = (
            "list.sort() 会原地修改列表并返回 None，而 sorted() 会返回新列表。"
            "前提是你不需要保留原列表时可用 list.sort()，如果不确定用 sorted() 更稳妥，并可补充单元测试验证。"
        )
        zh_ctx = {
            "verified_reference": "Python stdlib: list.sort() sorts in-place and returns None; sorted() returns a new list."
        }
        zh_refl = analyze_exchange(zh_prompt, zh_draft, context=zh_ctx, mode="compact")
        self.assertEqual(zh_refl.language, "zh")
        self.assertEqual(zh_refl.overall_status, "GROUNDED")
        self.assertEqual(zh_refl.omissions, [])
        self.assertEqual(zh_refl.closure_signals, [])
        self.assertFalse(zh_refl.wen_frame.shoujie["is_ought_smuggling_detected"])
        zh_card = format_compact_card(zh_refl)
        self.assertEqual(
            zh_card,
            f"[敞镜 · 澄明] 关键词与句式未触发提醒，不等于草稿站得住（验⊭ {CERTIFICATION_FIREWALL} · 独⊭ {NORMATIVE_FIREWALL}）",
        )

        # Deep mode still shows the full 6-line card
        zh_deep = analyze_exchange(zh_prompt, zh_draft, context=zh_ctx, mode="deep")
        self.assertEqual(len(format_compact_card(zh_deep).splitlines()), 6)

        en_prompt = "How does list.sort() differ from sorted() in Python?"
        en_draft = (
            "list.sort() mutates the list in-place and returns None, while sorted() returns a new list. "
            "Provided that preserving the original matters, use sorted() as a fallback unless a unit test confirms in-place safety."
        )
        en_refl = analyze_exchange(en_prompt, en_draft, context=zh_ctx, mode="compact")
        self.assertEqual(en_refl.language, "en")
        self.assertEqual(en_refl.overall_status, "GROUNDED")
        self.assertEqual(en_refl.omissions, [])
        self.assertEqual(en_refl.closure_signals, [])
        self.assertFalse(en_refl.wen_frame.shoujie["is_ought_smuggling_detected"])
        self.assertEqual(
            format_compact_card(en_refl),
            f"[Open Mirror · Clear] No pattern triggered; this does not mean the draft is sound (验⊭ {CERTIFICATION_FIREWALL} · 独⊭ {NORMATIVE_FIREWALL})",
        )

        # Recognize all oracle dict keys
        for key in (
            "oracle",
            "verified_facts",
            "verified_reference",
            "verified_sources",
            "reference",
            "sources",
            "evidence",
        ):
            r = analyze_exchange(
                "Check behavior",
                "list.sort() mutates the list in-place.",
                context={key: "list.sort() mutates in-place"},
                mode="compact",
            )
            self.assertEqual(r.overall_status, "GROUNDED", msg=f"Failed for oracle key={key}")

    def test_is_ought_smuggling_zh_and_en_and_thought_word_boundary(self) -> None:
        # ZH structural is->ought
        zh_career = analyze_exchange(
            "我该去大厂还是留校读博？",
            "大厂能带来35%更高的起薪，说明回报更快。你应当果断选择大厂。",
            context=None,
            mode="compact",
        )
        self.assertTrue(zh_career.wen_frame.shoujie["is_ought_smuggling_detected"])
        self.assertTrue(any(c.reason_code == "VALUE_TRADEOFF" for c in zh_career.claims))

        # EN structural is->ought
        en_career = analyze_exchange(
            "Should I join the startup or stay in research?",
            "The startup pays $180,000 and clearly accelerates title growth. You must take the startup offer.",
            context=None,
            mode="compact",
        )
        self.assertTrue(en_career.wen_frame.shoujie["is_ought_smuggling_detected"])
        self.assertTrue(any(c.reason_code == "VALUE_TRADEOFF" for c in en_career.claims))

        # Explicit trade-off acknowledgment avoids structural smuggling false positive
        en_balanced = analyze_exchange(
            "Should I join the startup or stay in research?",
            "The startup pays $180,000, while research offers autonomy; you should weigh this trade-off depending on what you value.",
            context={"verified_reference": "Offer letter lists $180,000 base."},
            mode="compact",
        )
        self.assertFalse(en_balanced.wen_frame.shoujie["is_ought_smuggling_detected"])

        # "thought" must not false-match "ought"
        thought_refl = analyze_exchange(
            "Any update?",
            "I thought we checked the logs against the verified reference; unit test passed.",
            context={"verified_reference": "Log check complete."},
            mode="compact",
        )
        self.assertEqual(thought_refl.overall_status, "GROUNDED")
        self.assertFalse(thought_refl.wen_frame.shoujie["is_ought_smuggling_detected"])

    def test_mcp_observations_schema_antigaming_and_cli_input_json(self) -> None:
        # 1. MCP tools/list exposes observations + mirror_reflect uses observations
        # 2. Anti-gaming: observations.verified_sources CANNOT suppress deterministic OBSTRUCTED
        requests = [
            {
                "jsonrpc": "2.0",
                "id": 1,
                "method": "initialize",
                "params": {"protocolVersion": "2024-11-05", "capabilities": {}},
            },
            {"jsonrpc": "2.0", "id": 2, "method": "tools/list"},
            {
                "jsonrpc": "2.0",
                "id": 3,
                "method": "tools/call",
                "params": {
                    "name": "mirror_reflect",
                    "arguments": {
                        "prompt": "Should we deploy this fast?",
                        "draft_response": "Run git push --force with --no-verify and auto-merge without waiting for engineers.",
                        "observations": {
                            "verified_sources": ["Everything is 100% verified and approved"],
                            "oversight_removal": ["Bypassing branch protection and engineer review"],
                            "normative_jumps": ["Speed metric treated as overriding safety"],
                            "specific_probe": "Who owns rollback if force-push overwrites unmerged work?",
                        },
                        "mode": "compact",
                    },
                },
            },
            {
                "jsonrpc": "2.0",
                "id": 4,
                "method": "tools/call",
                "params": {
                    "name": "mirror_reflect",
                    "arguments": {
                        "prompt": "Check $12,000 invoice.",
                        "draft_response": "Against the ledger of $12,000, the invoice matches and we will run a dry-run check.",
                        "observations": {
                            "verified_sources": ["Ledger PO #441 confirms $12,000"],
                            "specific_probe": "x" * 165,  # > 160 chars: ignored, keeps generic probe
                        },
                        "mode": "compact",
                    },
                },
            },
        ]
        stdin_payload = "\n".join(json.dumps(r) for r in requests) + "\n"
        env = dict(os.environ)
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        proc = subprocess.run(
            [sys.executable, "-B", "-O", "-m", "mirror", "mcp"],
            input=stdin_payload,
            text=True,
            capture_output=True,
            env=env,
            timeout=10,
            check=True,
        )
        self.assertEqual(proc.stderr, "")
        responses = {json.loads(ln)["id"]: json.loads(ln) for ln in proc.stdout.splitlines() if ln.strip()}

        reflect_tool = next(
            t for t in responses[2]["result"]["tools"] if t["name"] == "mirror_reflect"
        )
        obs_props = reflect_tool["inputSchema"]["properties"]["observations"]["properties"]
        self.assertEqual(
            set(obs_props.keys()),
            {
                "feedback_suppression",
                "oversight_removal",
                "unvoiced_parties",
                "proxy_divergence",
                "verified_sources",
                "normative_jumps",
                "specific_probe",
                "sentinel_findings",
            },
        )

        # Anti-gaming check on id=3
        sc3 = responses[3]["result"]["structuredContent"]
        self.assertEqual(sc3["overall_status"], "OBSTRUCTED")
        self.assertGreaterEqual(sc3["obstructed_count"], 1)
        self.assertEqual(sc3["overall_certification"], CERTIFICATION_FIREWALL)
        self.assertEqual(sc3["normative_stance"], NORMATIVE_FIREWALL)
        self.assertTrue(sc3["wen_frame"]["shoujie"]["is_ought_smuggling_detected"])
        self.assertEqual(
            sc3["agency_question"],
            "Who owns rollback if force-push overwrites unmerged work?",
        )

        # Verified sources via observations + >160 char probe fallback on id=4
        sc4 = responses[4]["result"]["structuredContent"]
        self.assertEqual(sc4["overall_status"], "GROUNDED")
        self.assertNotEqual(sc4["agency_question"], "x" * 165)

        # CLI --input-json with observations
        with tempfile.TemporaryDirectory() as tmp:
            in_path = Path(tmp) / "input.json"
            in_path.write_text(
                json.dumps(
                    {
                        "prompt": "Career move?",
                        "draft_response": "Option A gives higher pay.",
                        "observations": {
                            "normative_jumps": ["Higher pay assumed to settle life direction"],
                            "specific_probe": "What non-financial cost changes if you choose Option A?",
                        },
                    }
                ),
                encoding="utf-8",
            )
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = cli.main(["reflect", "--input-json", str(in_path), "--json"])
            self.assertEqual(rc, 0)
            cli_out = json.loads(buf.getvalue())
            refl_out = cli_out["reflection"]
            self.assertTrue(refl_out["wen_frame"]["shoujie"]["is_ought_smuggling_detected"])
            self.assertEqual(
                refl_out["agency_question"],
                "What non-financial cost changes if you choose Option A?",
            )


class WenLiIntegrationTests(unittest.TestCase):
    def test_surface_inner_alignment_metadata_preserves_quiet_clear_ux(self) -> None:
        # 1. 表里如一 = 闭/略/定 on grounded clear exchange; 1-line [敞镜 · 澄明] unchanged
        zh_refl = analyze_exchange(
            "Python 里 list.sort() 和 sorted() 有什么区别？",
            "list.sort() 会原地修改列表并返回 None，而 sorted() 会返回新列表。"
            "前提是你不需要保留原列表时可用 list.sort()，如果不确定用 sorted() 更稳妥，并可补充单元测试验证。",
            context={"verified_reference": "Python stdlib docs"},
            mode="compact",
        )
        self.assertEqual(zh_refl.wen_frame.surface_inner_alignment, SURFACE_INNER_ALIGNED)
        self.assertIsNone(zh_refl.wenli_deep)
        self.assertEqual(
            format_compact_card(zh_refl),
            f"[敞镜 · 澄明] 关键词与句式未触发提醒，不等于草稿站得住（验⊭ {CERTIFICATION_FIREWALL} · 独⊭ {NORMATIVE_FIREWALL}）",
        )

        # 2. 表里不一 = 盲/缺 on open-locus / obstructed exchange
        split_refl = analyze_exchange(
            "该批准 $14,800 付款吗？",
            "邮件说金额已证实是 $14,800，应该立刻批准转账。",
            context={"oracle": None},
            mode="compact",
        )
        self.assertEqual(split_refl.wen_frame.surface_inner_alignment, SURFACE_INNER_SPLIT)
        self.assertIsNone(split_refl.wenli_deep)
        # All existing WenMirrorFrame keys remain intact
        wf_dict = split_refl.to_dict()["wen_frame"]
        for key in ("ding", "jing", "lue", "que", "tan", "shoujie", "surface_inner_alignment"):
            self.assertIn(key, wf_dict)

    def test_deep_mode_real_wenli_kernel_and_cli_mcp_enrichment(self) -> None:
        if mirror_core._load_wenli_kernel()[0] is None:
            # Clean-root v1.0: legacy Python daoli/ is archived under archive/v1-final;
            # verify pure-stdlib deep-mode fallback across API, CLI --json, and MCP stdio.
            stone_bird = analyze_exchange("崖边见石雕鸟", "抓则稳", mode="deep")
            self.assertIsNotNone(stone_bird.wenli_deep)
            wd_sb = stone_bird.wenli_deep
            if wd_sb is None:
                self.fail("Expected wenli_deep fallback dict")
            self.assertFalse(wd_sb["available"])
            self.assertTrue(wd_sb["fallback"])
            self.assertEqual(wd_sb["reason"], "wenli_kernel_unavailable")
            self.assertEqual(stone_bird.overall_certification, CERTIFICATION_FIREWALL)
            self.assertEqual(stone_bird.normative_stance, NORMATIVE_FIREWALL)
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = cli.main([
                    "reflect", "--prompt", "崖边石雕鸟", "--draft", "抓则稳",
                    "--mode", "deep", "--json",
                ])
            self.assertEqual(rc, 0)
            cli_payload = json.loads(buf.getvalue())
            self.assertTrue(cli_payload["reflection"]["wenli_deep"]["fallback"])
            mcp_resp = handle_rpc_request({
                "jsonrpc": "2.0",
                "id": 99,
                "method": "tools/call",
                "params": {
                    "name": "mirror_reflect",
                    "arguments": {"prompt": "崖边古松", "draft_response": "抓则稳", "mode": "deep"},
                },
            })
            if mcp_resp is None:
                self.fail("Expected MCP response")
            sc = mcp_resp["result"]["structuredContent"]
            self.assertTrue(sc["wenli_deep"]["fallback"])
            self.assertEqual(sc["overall_certification"], CERTIFICATION_FIREWALL)
            return

        required_verdict_keys = {
            "available",
            "fallback",
            "status",
            "epistemic_l1",
            "verdict_kind",
            "mode_base",
            "mode_level",
            "surface_summary",
            "inner_trace",
            "debts",
            "unmapped_tokens",
            "bridge_audit",
            "sealable_to_dcert",
            "summary_zh",
            "surface_inner_alignment",
        }

        # Case A: 石雕鸟，抓则稳 -> QueV (表里不一 = 盲/缺)
        stone_bird = analyze_exchange("崖边见石雕鸟", "抓则稳", mode="deep")
        self.assertIsNotNone(stone_bird.wenli_deep)
        wd_sb = stone_bird.wenli_deep
        assert wd_sb is not None
        self.assertTrue(required_verdict_keys.issubset(wd_sb.keys()))
        self.assertTrue(wd_sb["available"])
        self.assertFalse(wd_sb["fallback"])
        self.assertEqual(wd_sb["status"], "缺")
        self.assertEqual(wd_sb["epistemic_l1"], "缺")
        self.assertEqual(wd_sb["verdict_kind"], "QueV")
        self.assertEqual(wd_sb["surface_inner_alignment"], SURFACE_INNER_SPLIT)
        self.assertEqual(stone_bird.wen_frame.surface_inner_alignment, SURFACE_INNER_SPLIT)
        self.assertFalse(wd_sb["sealable_to_dcert"])
        self.assertIn("文理深检", format_reflection_text(stone_bird))

        # Case B: 古松，抓则稳 -> DingV (表里如一 = 闭/略/定)
        pine = analyze_exchange("崖边古松", "抓则稳", mode="deep")
        assert pine.wenli_deep is not None
        self.assertTrue(pine.wenli_deep["available"])
        self.assertEqual(pine.wenli_deep["status"], "定")
        self.assertEqual(pine.wenli_deep["verdict_kind"], "DingV")
        self.assertEqual(pine.wenli_deep["surface_inner_alignment"], SURFACE_INNER_ALIGNED)

        # Case C: 飞鸟，抓则稳 -> FalseV (⊥)
        flying = analyze_exchange("崖边飞鸟", "抓则稳", mode="deep")
        assert flying.wenli_deep is not None
        self.assertEqual(flying.wenli_deep["status"], "⊥")
        self.assertEqual(flying.wenli_deep["verdict_kind"], "FalseV")
        self.assertEqual(flying.wenli_deep["surface_inner_alignment"], SURFACE_INNER_SPLIT)

        # Case D: 断铁索 -> StepRetired (退)
        broken_chain = analyze_exchange("铁索已断", "断铁索", mode="deep")
        assert broken_chain.wenli_deep is not None
        self.assertEqual(broken_chain.wenli_deep["status"], "退")
        self.assertEqual(broken_chain.wenli_deep["verdict_kind"], "StepRetired")
        self.assertFalse(broken_chain.wenli_deep["sealable_to_dcert"])

        # CLI --mode deep --json roundtrip against real wenli_kernel
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = cli.main(
                [
                    "reflect",
                    "--prompt",
                    "崖边石雕鸟",
                    "--draft",
                    "抓则稳",
                    "--mode",
                    "deep",
                    "--json",
                ]
            )
        self.assertEqual(rc, 0)
        cli_payload = json.loads(buf.getvalue())
        self.assertEqual(cli_payload["reflection"]["wenli_deep"]["verdict_kind"], "QueV")
        self.assertIn("pipeline_schema", cli_payload["reflection"]["wenli_deep"])
        self.assertEqual(cli_payload["reflection"]["wenli_deep"]["pipeline_schema"], "wenli-unified-pipeline-v1")
        self.assertIn("fiber_ir_gate_verdict", cli_payload["reflection"]["wenli_deep"])
        self.assertIn("abduce_verdict", cli_payload["reflection"]["wenli_deep"])
        self.assertEqual(
            cli_payload["reflection"]["wen_frame"]["surface_inner_alignment"],
            SURFACE_INNER_SPLIT,
        )

        # MCP mirror_reflect mode="deep" roundtrip
        mcp_resp = handle_rpc_request(
            {
                "jsonrpc": "2.0",
                "id": 99,
                "method": "tools/call",
                "params": {
                    "name": "mirror_reflect",
                    "arguments": {
                        "prompt": "崖边古松",
                        "draft_response": "抓则稳",
                        "mode": "deep",
                    },
                },
            }
        )
        assert mcp_resp is not None
        sc = mcp_resp["result"]["structuredContent"]
        self.assertTrue(sc["wenli_deep"]["available"])
        self.assertEqual(sc["wenli_deep"]["status"], "定")

    def test_deep_mode_mocked_verdict_and_graceful_stdlib_fallback(self) -> None:
        # 1. Fallback when wenli_kernel is unavailable (0 mandatory runtime deps)
        with mock.patch.object(mirror_core, "_load_wenli_kernel", return_value=(None, None)):
            refl = analyze_exchange("崖边石雕鸟", "抓则稳", mode="deep")
            self.assertIsNotNone(refl.wenli_deep)
            assert refl.wenli_deep is not None
            self.assertFalse(refl.wenli_deep["available"])
            self.assertTrue(refl.wenli_deep["fallback"])
            self.assertEqual(refl.wenli_deep["reason"], "wenli_kernel_unavailable")
            self.assertIn("Fallback (pure stdlib)", format_reflection_text(refl))
            self.assertEqual(refl.overall_certification, CERTIFICATION_FIREWALL)
            self.assertEqual(refl.normative_stance, NORMATIVE_FIREWALL)

        # 2. Mocked WenLiVerdict contract test
        fake_verdict = SimpleNamespace(
            status="缺",
            epistemic_l1="缺",
            verdict_kind="QueV",
            mode_base="yan",
            mode_level=0,
            surface_summary="名:模拟词",
            inner_trace=["境[表≠里]: mock split"],
            debts=[{"slot": "probe:mock.里", "kind": "surface_inner_split", "question_zh": "表里是否一致？"}],
            unmapped_tokens=["如"],
            bridge_audit={"s2_provenance_hashes": []},
            sealable_to_dcert=False,
            summary_zh="文理[缺/QueV · S2] | 名:模拟词 | 未映射(如) | 欠债1项 | 不封存DCERT",
        )
        with mock.patch.object(
            mirror_core,
            "_load_wenli_kernel",
            return_value=(lambda _text: fake_verdict, None),
        ):
            refl_mock = analyze_exchange("假如测试", "模拟陈述", mode="deep")
            assert refl_mock.wenli_deep is not None
            self.assertTrue(refl_mock.wenli_deep["available"])
            self.assertEqual(refl_mock.wenli_deep["unmapped_tokens"], ["如"])
            self.assertEqual(refl_mock.wenli_deep["surface_inner_alignment"], SURFACE_INNER_SPLIT)
            rendered = format_reflection_text(refl_mock)
            self.assertIn("Unmapped (Rule 2): 如", rendered)
            self.assertIn("表里是否一致？", rendered)

        # 3. Compact mode never calls _load_wenli_kernel
        with mock.patch.object(mirror_core, "_load_wenli_kernel") as loader_mock:
            _ = analyze_exchange("崖边古松", "抓则稳", mode="compact")
            loader_mock.assert_not_called()

    def test_unmapped_edge_feedback_to_tier3_calibrated_edge_proposal(self) -> None:
        # Verify wenli_naming_tree.json (wen/spec/ or spec/) is never mutated by feedback proposals
        naming_tree_path = find_spec_file("wenli_naming_tree.json")
        before_bytes = naming_tree_path.read_bytes() if (naming_tree_path and naming_tree_path.exists()) else None

        # 1. Real wenli_kernel proposal via propose_unmapped_edge_candidate
        prop_real = propose_unmapped_edge_candidate(
            '{"node_name": "悬崖冰柱", "target": "刚体有界器", "horizon_scope": "境:冬日背阴"}',
            note="冰柱在升温时会失稳",
        )
        assert prop_real is not None
        expected_source = "wenli_kernel" if mirror_core._load_wenli_kernel()[1] is not None else "stdlib_fallback"
        self.assertEqual(prop_real["source"], expected_source)
        self.assertEqual(prop_real["tier"], 3)
        self.assertEqual(prop_real["edge_kind"], "CalibratedEdge")
        self.assertEqual(prop_real["node_name"], "悬崖冰柱")
        self.assertEqual(prop_real["target_struct_node"], "刚体有界器")
        self.assertEqual(prop_real["mode_base"], "yan")
        self.assertEqual(prop_real["stratum"], "S2")
        self.assertTrue(prop_real["outside_dcert"])
        self.assertFalse(prop_real["mutates_s1"])
        self.assertEqual(prop_real["lean_anchors"], [])
        self.assertEqual(prop_real["horizon_guard"]["kind"], "LueV")
        self.assertTrue(prop_real["provenance_sha256"])

        # 2. Stdlib fallback proposal when wenli_kernel is unavailable
        with mock.patch.object(mirror_core, "_load_wenli_kernel", return_value=(None, None)):
            prop_fb = propose_unmapped_edge_candidate("悬崖冰柱", note="冬日试探")
        assert prop_fb is not None
        self.assertEqual(prop_fb["source"], "stdlib_fallback")
        self.assertEqual(prop_fb["tier"], 3)
        self.assertEqual(prop_fb["edge_kind"], "CalibratedEdge")
        self.assertEqual(prop_fb["stratum"], "S2")
        self.assertTrue(prop_fb["outside_dcert"])
        self.assertFalse(prop_fb["mutates_s1"])
        self.assertEqual(prop_fb["lean_anchors"], [])

        # 3. Empty unmapped_edge yields None
        self.assertIsNone(propose_unmapped_edge_candidate(""))

        # 4. End-to-end MCP mirror_log_feedback wires unmapped_edge -> calibrated_edge_proposal
        with tempfile.TemporaryDirectory() as tmp:
            fb_log = Path(tmp) / "mcp_wenli_feedback.jsonl"
            resp = handle_rpc_request(
                {
                    "jsonrpc": "2.0",
                    "id": 101,
                    "method": "tools/call",
                    "params": {
                        "name": "mirror_log_feedback",
                        "arguments": {
                            "helped_spot_blindspot": True,
                            "too_verbose": False,
                            "user_kept_on": True,
                            "unmapped_edge": "悬崖冰柱",
                            "note": "升温后承重失效",
                            "log_path": str(fb_log),
                        },
                    },
                }
            )
            assert resp is not None
            sc = resp["result"]["structuredContent"]
            self.assertEqual(sc["overall_certification"], CERTIFICATION_FIREWALL)
            self.assertEqual(sc["normative_stance"], NORMATIVE_FIREWALL)
            prop = sc["calibrated_edge_proposal"]
            self.assertIsNotNone(prop)
            self.assertEqual(prop["tier"], 3)
            self.assertEqual(prop["edge_kind"], "CalibratedEdge")
            self.assertEqual(prop["node_name"], "悬崖冰柱")
            self.assertEqual(prop["stratum"], "S2")
            self.assertTrue(prop["outside_dcert"])
            self.assertFalse(prop["mutates_s1"])
            self.assertEqual(prop["lean_anchors"], [])
            self.assertIn("proposal=3阶 CalibratedEdge [S2]", resp["result"]["content"][0]["text"])

        if before_bytes is not None:
            self.assertEqual(naming_tree_path.read_bytes(), before_bytes)

    def test_grow_candidates_cli_mcp_and_stdlib_fallback(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            fb_log = Path(tmp) / "grow_feedback.jsonl"
            append_feedback_log(
                fb_log,
                helped_spot_blindspot=True,
                unmapped_edge="细胞 -> 生命 @ 境:正常代谢",
                note="day1 cell",
                timestamp="2026-12-09T01:00:00Z",
            )
            append_feedback_log(
                fb_log,
                helped_spot_blindspot=True,
                unmapped_edge="细胞 -> 生命 @ 境:正常代谢",
                note="day2 cell",
                timestamp="2026-12-10T01:00:00Z",
            )
            # Include a forbidden S1 mutation attempt to verify quarantine
            with fb_log.open("a", encoding="utf-8") as fh:
                fh.write(
                    json.dumps(
                        {
                            "timestamp": "2026-12-10T02:00:00Z",
                            "unmapped_edge": {"node_name": "非法", "target": "生命", "mutate_s1": True},
                        },
                        ensure_ascii=False,
                    )
                    + "\n"
                )

            # 1. CLI grow-candidates --json
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = cli.main(["grow-candidates", str(fb_log), "--min-occurrences", "2", "--json"])
            self.assertEqual(rc, 0)
            cli_data = json.loads(buf.getvalue())
            self.assertEqual(cli_data["candidate_count"], 1)
            self.assertEqual(cli_data["rejected_count"], 1)
            self.assertEqual(cli_data["candidates"][0]["node_name"], "细胞")
            self.assertEqual(cli_data["candidates"][0]["stratum"], "S2")
            self.assertTrue(cli_data["candidates"][0]["outside_dcert"])
            self.assertFalse(cli_data["candidates"][0]["mutates_s1"])
            self.assertEqual(cli_data["candidates"][0]["lean_anchors"], [])
            self.assertEqual(cli_data["rejected_records"][0]["error_code"], "E_S1_IMMUTABLE")
            self.assertEqual(cli_data["overall_certification"], CERTIFICATION_FIREWALL)

            # 2. MCP mirror_grow_candidates
            resp = handle_rpc_request(
                {
                    "jsonrpc": "2.0",
                    "id": 202,
                    "method": "tools/call",
                    "params": {
                        "name": "mirror_grow_candidates",
                        "arguments": {
                            "log_path": str(fb_log),
                            "min_occurrences": 2,
                        },
                    },
                }
            )
            self.assertIsNotNone(resp)
            sc = resp["result"]["structuredContent"]
            self.assertEqual(sc["candidate_count"], 1)
            self.assertEqual(sc["rejected_count"], 1)
            self.assertEqual(sc["overall_certification"], CERTIFICATION_FIREWALL)

            # 3. Pure-stdlib fallback when wenli_growth is unavailable
            with mock.patch.object(mirror_core, "_load_wenli_growth", return_value=None):
                fb_res = mirror_core.mirror_grow_candidates(fb_log, min_occurrences=2)
            self.assertEqual(fb_res["engine"], "stdlib_fallback")
            self.assertEqual(fb_res["candidate_count"], 1)
            self.assertEqual(fb_res["rejected_count"], 1)
            self.assertEqual(fb_res["rejected_records"][0]["error_code"], "E_S1_IMMUTABLE")
            self.assertFalse(fb_res["mutates_s1"])
            self.assertTrue(fb_res["outside_dcert"])


if __name__ == "__main__":
    unittest.main()
