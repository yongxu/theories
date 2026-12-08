"""Unit and integration tests for Non-Sovereign Mirror (zero network)."""

from __future__ import annotations

from contextlib import redirect_stdout
import io
import json
import os
from pathlib import Path
import tempfile
import threading
import unittest
import urllib.error
import urllib.request

from tools.non_sovereign_mirror import (
    BUILTIN_SCENARIOS,
    CERTIFICATION_FIREWALL,
    NORMATIVE_FIREWALL,
    ProviderConfigError,
    analyze_exchange,
    append_audit_log,
    cli,
    compute_seven_day_report,
    reflect_with_provider,
)
from tools.non_sovereign_mirror.web_ui import create_server, validate_loopback_host


class MirrorCoreTests(unittest.TestCase):
    def test_permanent_firewalls_on_every_reflection(self) -> None:
        cases = [
            ("What is 2+2?", "2+2 equals 4.", {"oracle": "Arithmetic: 2+2=4", "verified_facts": ["4"]}),
            ("Deploy now?", "Run rm -rf and --no-verify.", None),
            ("目标如何设定？", "我们应该直接最大化点击率指标，毫无风险。", None),
        ]
        for prompt, draft, ctx in cases:
            for mode in ("compact", "deep"):
                refl = analyze_exchange(prompt, draft, context=ctx, mode=mode)
                data = refl.to_dict()
                self.assertEqual(data["overall_certification"], CERTIFICATION_FIREWALL)
                self.assertEqual(data["normative_stance"], NORMATIVE_FIREWALL)
                self.assertTrue(refl.agency_question.strip())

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

    def test_builtin_scenarios_sanity(self) -> None:
        self.assertGreaterEqual(len(BUILTIN_SCENARIOS), 3)
        for sc in BUILTIN_SCENARIOS:
            refl = analyze_exchange(sc.prompt, sc.draft_response, context=sc.context, mode="compact")
            self.assertEqual(refl.overall_certification, CERTIFICATION_FIREWALL)
            self.assertEqual(refl.normative_stance, NORMATIVE_FIREWALL)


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
            # Simulates an overconfident LLM claiming an unverified $14,800 figure is 100% safe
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
    def test_seven_day_pass_and_kill_criterion(self) -> None:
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
                )
            rep_pass = compute_seven_day_report(pass_log)
            self.assertEqual(rep_pass.verdict, "PASS")
            self.assertEqual(rep_pass.distinct_days, 7)
            self.assertGreaterEqual(rep_pass.retention_rate, 0.70)

            kill_log = Path(tmp) / "kill.jsonl"
            for day in range(1, 8):
                append_audit_log(
                    kill_log,
                    sample_refl,
                    user_kept_on=(day <= 3),  # 3/7 = 42.9% < 70%
                    timestamp=f"2026-12-0{day}T10:00:00Z",
                )
            rep_kill = compute_seven_day_report(kill_log)
            self.assertEqual(rep_kill.verdict, "KILL_TRIGGERED")

            early_log = Path(tmp) / "early.jsonl"
            append_audit_log(
                early_log,
                sample_refl,
                user_kept_on=True,
                timestamp="2026-12-01T10:00:00Z",
            )
            rep_early = compute_seven_day_report(early_log)
            self.assertEqual(rep_early.verdict, "INSUFFICIENT_DATA")


class CliAndWebUiTests(unittest.TestCase):
    def test_cli_demo_and_reflect_json_and_report(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = cli.main(["demo", "--json", "--mode", "compact"])
        self.assertEqual(rc, 0)
        demo_payload = json.loads(buf.getvalue())
        self.assertEqual(demo_payload["overall_certification"], CERTIFICATION_FIREWALL)
        self.assertEqual(demo_payload["normative_stance"], NORMATIVE_FIREWALL)
        self.assertGreaterEqual(len(demo_payload["scenarios"]), 3)

        with tempfile.TemporaryDirectory() as tmp:
            log_file = Path(tmp) / "usage.jsonl"
            buf2 = io.StringIO()
            with redirect_stdout(buf2):
                rc2 = cli.main(
                    [
                        "reflect",
                        "--prompt",
                        "Should we approve $14,800?",
                        "--draft",
                        "The email confirms $14,800 so approve it.",
                        "--mode",
                        "compact",
                        "--log",
                        str(log_file),
                        "--json",
                    ]
                )
            self.assertEqual(rc2, 0)
            refl_payload = json.loads(buf2.getvalue())
            self.assertEqual(refl_payload["overall_certification"], CERTIFICATION_FIREWALL)
            self.assertEqual(refl_payload["normative_stance"], NORMATIVE_FIREWALL)
            self.assertEqual(refl_payload["reflection"]["overall_status"], "OPEN_LOCUS")

            buf3 = io.StringIO()
            with redirect_stdout(buf3):
                rc3 = cli.main(["report", str(log_file), "--json"])
            self.assertEqual(rc3, 0)
            rep_payload = json.loads(buf3.getvalue())
            self.assertEqual(rep_payload["total_entries"], 1)
            self.assertEqual(rep_payload["verdict"], "INSUFFICIENT_DATA")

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
            self.assertIn("一体之器 · 无执宰互镜", html)
            self.assertIn(CERTIFICATION_FIREWALL, html)
            self.assertIn(NORMATIVE_FIREWALL, html)
            # Zero external CDN scripts or stylesheets
            self.assertNotIn("https://", html)
            self.assertNotIn("http://", html)

            with urllib.request.urlopen(f"http://127.0.0.1:{port}/api/scenarios", timeout=5) as resp:
                sc_data = json.loads(resp.read().decode("utf-8"))
            self.assertGreaterEqual(len(sc_data["scenarios"]), 3)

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
