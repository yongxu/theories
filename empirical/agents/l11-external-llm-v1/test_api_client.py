#!/usr/bin/env python3
"""Offline unit tests for api_client.py (ZERO network calls)."""

from __future__ import annotations

from decimal import Decimal
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import api_client as ac


class TestAPIClientOffline(unittest.TestCase):
    def test_redaction_never_leaks_secret(self) -> None:
        with mock.patch.dict(os.environ, {"OPENAI_API_KEY": "sk-SUPER-SECRET-999"}, clear=False):
            spec = ac.build_request_spec(
                provider="openai",
                model="gpt-4o-mini",
                prompt_text="hello",
                redact=True,
            )
            self.assertNotIn("sk-SUPER-SECRET-999", json.dumps(spec))
            self.assertIn("REDACTED", spec["headers"]["Authorization"])

    def test_decimal_cost_math_and_openrouter_max(self) -> None:
        # 1000 input @ $0.35/1M + 500 output @ $1.00/1M = $0.00085000
        c1 = ac.compute_cost_usd("openrouter", "deepseek/deepseek-chat-v3-0324", 1000, 500)
        self.assertEqual(c1, Decimal("0.00085000"))
        # If OpenRouter reports a HIGHER cost, take the higher cost.
        c2 = ac.compute_cost_usd(
            "openrouter",
            "deepseek/deepseek-chat-v3-0324",
            1000,
            500,
            reported_cost_usd=Decimal("0.00200000"),
        )
        self.assertEqual(c2, Decimal("0.00200000"))
        # If OpenRouter reports a LOWER cost, stay conservative at table cost.
        c3 = ac.compute_cost_usd(
            "openrouter",
            "deepseek/deepseek-chat-v3-0324",
            1000,
            500,
            reported_cost_usd=Decimal("0.00010000"),
        )
        self.assertEqual(c3, Decimal("0.00085000"))

    def test_gemini_bills_thoughts_separately(self) -> None:
        payload = {
            "candidates": [{"content": {"parts": [{"text": "{\"ok\":true}"}]}}],
            "usageMetadata": {
                "promptTokenCount": 100,
                "candidatesTokenCount": 20,
                "thoughtsTokenCount": 300,
            },
        }
        info = ac.extract_response_and_usage("gemini", payload, "hi")
        self.assertEqual(info["text"], '{"ok":true}')
        self.assertEqual(info["billed_extra_reasoning"], 300)
        cost = ac.compute_cost_usd(
            "gemini",
            "gemini-2.5-flash",
            info["prompt_tokens"],
            info["completion_tokens"],
            info["billed_extra_reasoning"],
        )
        # (100 * 0.30 + 320 * 2.50) / 1e6 = 830 / 1e6 = 0.00083000
        self.assertEqual(cost, Decimal("0.00083000"))

    def test_global_hard_stop_triggers_at_18_usd(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            ledger = Path(td) / "cost_ledger.jsonl"
            # Pre-seed ledger with $18.00 spend
            ac.append_jsonl_row(ledger, {
                "pack": "pack_a",
                "run_id": "pre_1",
                "provider": "openai",
                "model": "gpt-4o-mini",
                "cost_usd_exact": "18.00000000",
            })
            called = {"count": 0}

            def fake_transport(spec: dict, timeout_s: int) -> tuple[int, str, dict[str, str]]:
                called["count"] += 1
                return 200, json.dumps({
                    "choices": [{"message": {"content": "{}"}}],
                    "usage": {"prompt_tokens": 10, "completion_tokens": 10},
                }), {}

            client = ac.BudgetedAPIClient(
                cost_ledger_path=ledger,
                hard_stop_usd=Decimal("18.00"),
                transport=fake_transport,
            )
            with mock.patch.dict(os.environ, {"OPENAI_API_KEY": "sk-test"}, clear=False):
                with self.assertRaises(ac.BudgetCapReached):
                    client.call(
                        pack="pack_b",
                        run_id="r1",
                        provider="openai",
                        model="gpt-4o-mini",
                        prompt_text="hi",
                    )
            self.assertEqual(called["count"], 0)

    def test_pack_cap_and_retry_and_checkpoint_load(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            ledger = Path(td) / "cost_ledger.jsonl"
            ckpt = Path(td) / "ckpt.jsonl"
            attempts = {"n": 0}

            def flaky_transport(spec: dict, timeout_s: int) -> tuple[int, str, dict[str, str]]:
                attempts["n"] += 1
                if attempts["n"] == 1:
                    return 429, "rate limited", {"retry-after": "1"}
                return 200, json.dumps({
                    "choices": [{"message": {"content": "{\"ok\":1}"}}],
                    "usage": {"prompt_tokens": 1000, "completion_tokens": 1000, "cost": 0.01},
                }), {}

            client = ac.BudgetedAPIClient(
                cost_ledger_path=ledger,
                hard_stop_usd=Decimal("18.00"),
                pack_caps_usd={"pack_a": Decimal("0.005")},
                transport=flaky_transport,
                sleep_fn=lambda _: None,
            )
            with mock.patch.dict(os.environ, {"OPENROUTER_API_KEY": "or-test"}, clear=False):
                res = client.call(
                    pack="pack_a",
                    run_id="r1",
                    provider="openrouter",
                    model="deepseek/deepseek-chat-v3-0324",
                    prompt_text="hi",
                )
                self.assertEqual(res["text"], '{"ok":1}')
                self.assertEqual(res["cost_usd_exact"], "0.01000000")
                ac.append_jsonl_row(ckpt, {"run_id": "r1", "text": res["text"]})
                # Second call must be blocked by pack_a cap ($0.01 >= $0.005)
                with self.assertRaises(ac.BudgetCapReached):
                    client.call(
                        pack="pack_a",
                        run_id="r2",
                        provider="openrouter",
                        model="deepseek/deepseek-chat-v3-0324",
                        prompt_text="hi",
                    )
            loaded = ac.load_jsonl_by_key(ckpt, "run_id")
            self.assertIn("r1", loaded)
            self.assertEqual(attempts["n"], 2)


if __name__ == "__main__":
    unittest.main()
