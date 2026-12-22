#!/usr/bin/env python3
"""Tiny live smoke test across all 3 external providers (< $0.01 total)."""

from __future__ import annotations

from decimal import Decimal
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import api_client as ac

CANDIDATES: list[tuple[str, str, bool]] = [
    ("openai", "gpt-4o-mini", True),
    ("gemini", "gemini-2.5-flash", True),
    ("openrouter", "deepseek/deepseek-chat-v3-0324", True),
]

FALLBACKS: dict[str, list[tuple[str, bool]]] = {
    "gemini": [
        ("gemini-2.5-flash-lite", True),
        ("gemini-2.0-flash", False),
    ],
    "openrouter": [
        ("deepseek/deepseek-chat", True),
        ("qwen/qwen-2.5-72b-instruct", True),
        ("anthropic/claude-3.5-haiku", True),
    ],
}


def try_provider(
    client: ac.BudgetedAPIClient,
    provider: str,
    model: str,
    gemini_disable_thinking: bool,
) -> dict:
    prompt = (
        'Reply with ONLY a single JSON object (no markdown fences, no extra prose): '
        '{"status": "ok", "sum": 5}'
    )
    try:
        res = client.call(
            pack="smoke",
            run_id=f"smoke_{provider}_{model}",
            provider=provider,
            model=model,
            prompt_text=prompt,
            max_tokens=64,
            temperature=0,
            gemini_disable_thinking=gemini_disable_thinking,
        )
        raw = res["text"].strip()
        parsed_ok = False
        try:
            obj = json.loads(raw)
            parsed_ok = isinstance(obj, dict) and obj.get("status") == "ok" and obj.get("sum") == 5
        except json.JSONDecodeError:
            parsed_ok = False
        return {
            "provider": provider,
            "model": model,
            "gemini_disable_thinking": gemini_disable_thinking,
            "ok": True,
            "json_clean": parsed_ok,
            "reply_preview": raw[:120],
            "prompt_tokens": res["prompt_tokens"],
            "completion_tokens": res["completion_tokens"],
            "reasoning_tokens": res["reasoning_tokens"],
            "cost_usd_exact": res["cost_usd_exact"],
            "latency_ms": res["latency_ms"],
        }
    except ac.APICallError as exc:
        return {
            "provider": provider,
            "model": model,
            "gemini_disable_thinking": gemini_disable_thinking,
            "ok": False,
            "error": str(exc)[:300],
        }


def main() -> int:
    client = ac.BudgetedAPIClient(
        cost_ledger_path=HERE / "cost_ledger.jsonl",
        hard_stop_usd=Decimal("18.00"),
        pack_caps_usd={"smoke": Decimal("0.25")},
    )
    results = []
    for provider, model, gdt in CANDIDATES:
        r = try_provider(client, provider, model, gdt)
        if (not r["ok"]) or (provider == "gemini" and r.get("reasoning_tokens", 0) > 0):
            for fb_model, fb_gdt in FALLBACKS.get(provider, []):
                results.append(r)
                r = try_provider(client, provider, fb_model, fb_gdt)
                if r["ok"] and not (provider == "gemini" and r.get("reasoning_tokens", 0) > 0):
                    break
        results.append(r)

    summary = client.summarize_costs()
    print(json.dumps({"results": results, "cost_summary": summary}, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
