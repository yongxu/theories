#!/usr/bin/env python3
"""Budget-guarded, multi-provider, resumable external LLM API client.

Providers supported (pure stdlib urllib.request, API keys read strictly from env):
- openai      (OPENAI_API_KEY)
- gemini      (GEMINI_API_KEY)
- openrouter  (OPENROUTER_API_KEY)

Strict invariants:
- Hard global USD budget circuit breaker (`DEFAULT_HARD_STOP_USD = Decimal("18.00")`)
  enforced BEFORE every single HTTP call against both in-memory and on-disk
  `cost_ledger.jsonl` totals, plus optional per-pack sub-caps.
- Exact `Decimal` cost accounting; JSON responses parsed with `parse_float=Decimal`
  so zero Python floats ever enter cost accounting or serialized ledgers.
- Zero bare `assert` statements (`python3 -B -O` safe).
- API key values are NEVER printed, logged, or persisted to disk.
"""

from __future__ import annotations

from datetime import datetime, timezone
from decimal import Decimal, InvalidOperation, ROUND_UP
import json
import os
from pathlib import Path
import sys
import threading
import time
from typing import Any, Callable
import urllib.error
import urllib.request

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
DEFAULT_COST_LEDGER_PATH = HERE / "cost_ledger.jsonl"
DEFAULT_HARD_STOP_USD = Decimal("18.00")
MILLION = Decimal("1000000")
COST_QUANT = Decimal("0.00000001")

# Conservative pricing table: (input_usd_per_1m, output_usd_per_1m).
# When a provider reports `usage.cost` directly (e.g. OpenRouter), we take
# max(reported_cost, conservative_table_cost) so spend is never underestimated.
PRICING_PER_1M_USD: dict[str, tuple[Decimal, Decimal]] = {
    "openai:gpt-4o-mini": (Decimal("0.15"), Decimal("0.60")),
    "openai:gpt-4.1-mini": (Decimal("0.40"), Decimal("1.60")),
    "openai:gpt-4.1-nano": (Decimal("0.10"), Decimal("0.40")),
    "gemini:gemini-2.5-flash": (Decimal("0.30"), Decimal("2.50")),
    "gemini:gemini-2.5-flash-lite": (Decimal("0.10"), Decimal("0.40")),
    "gemini:gemini-3.5-flash-lite": (Decimal("0.35"), Decimal("2.75")),
    "gemini:gemini-3.8-flash": (Decimal("1.00"), Decimal("4.00")),
    "gemini:gemini-2.0-flash": (Decimal("0.10"), Decimal("0.40")),
    "gemini:gemini-2.0-flash-lite": (Decimal("0.075"), Decimal("0.30")),
    "openrouter:deepseek/deepseek-chat-v3-0324": (Decimal("0.35"), Decimal("1.00")),
    "openrouter:google/gemini-2.5-flash-lite": (Decimal("0.10"), Decimal("0.40")),
    "openrouter:deepseek/deepseek-chat": (Decimal("0.35"), Decimal("1.00")),
    "openrouter:deepseek/deepseek-chat-v3.1": (Decimal("0.35"), Decimal("1.00")),
    "openrouter:qwen/qwen-2.5-72b-instruct": (Decimal("0.40"), Decimal("0.50")),
    "openrouter:anthropic/claude-3.5-haiku": (Decimal("0.80"), Decimal("4.00")),
    "openrouter:anthropic/claude-haiku-4.5": (Decimal("1.00"), Decimal("5.00")),
}
UNKNOWN_FALLBACK_PRICING = (Decimal("1.00"), Decimal("4.00"))

PROVIDER_DEFAULT_ENV: dict[str, str] = {
    "openai": "OPENAI_API_KEY",
    "gemini": "GEMINI_API_KEY",
    "openrouter": "OPENROUTER_API_KEY",
}

TRANSIENT_HTTP_CODES = frozenset((429, 500, 502, 503, 504))


class BudgetCapReached(RuntimeError):
    """Raised before dispatching a request when global or pack USD cap is reached."""


class APICallError(RuntimeError):
    """Raised when a non-transient API error or exhausted retry occurs."""


def canonical_json(obj: Any) -> str:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def _utc_now_iso() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _to_nonneg_int(val: Any) -> int:
    if isinstance(val, bool) or val is None:
        return 0
    if isinstance(val, int):
        return max(0, val)
    if isinstance(val, str):
        try:
            return max(0, int(val.strip()))
        except ValueError:
            return 0
    return 0


def _to_decimal_safe(val: Any) -> Decimal | None:
    if isinstance(val, bool) or val is None:
        return None
    if isinstance(val, Decimal):
        return val if val >= 0 else None
    if isinstance(val, (int, str)):
        try:
            d = Decimal(str(val))
            return d if d >= 0 else None
        except InvalidOperation:
            return None
    return None


def estimate_tokens_conservative(text: str) -> int:
    """Conservative upper-ish character heuristic when usage metadata is missing."""
    return max(1, (len(text) + 2) // 3)


def compute_cost_usd(
    provider: str,
    model: str,
    prompt_tokens: int,
    completion_tokens: int,
    reasoning_tokens: int = 0,
    reported_cost_usd: Decimal | None = None,
) -> Decimal:
    """Exact conservative USD cost rounded UP to 1e-8 USD."""
    key = f"{provider}:{model}"
    in_rate, out_rate = PRICING_PER_1M_USD.get(key, UNKNOWN_FALLBACK_PRICING)
    billed_out = max(0, completion_tokens) + max(0, reasoning_tokens)
    table_cost = (
        Decimal(max(0, prompt_tokens)) * in_rate + Decimal(billed_out) * out_rate
    ) / MILLION
    cost = table_cost
    if reported_cost_usd is not None and reported_cost_usd > cost:
        cost = reported_cost_usd
    return cost.quantize(COST_QUANT, rounding=ROUND_UP)


def build_request_spec(
    provider: str,
    model: str,
    prompt_text: str,
    *,
    system_prompt: str | None = None,
    max_tokens: int = 1024,
    temperature: int = 0,
    api_key_value: str | None = None,
    api_key_env: str | None = None,
    gemini_disable_thinking: bool = True,
    json_mode: bool = False,
    redact: bool = False,
) -> dict[str, Any]:
    """Build HTTP request descriptor; redacts Authorization/key header when redact=True."""
    env_name = api_key_env or PROVIDER_DEFAULT_ENV.get(provider, "")
    if not env_name:
        raise ValueError(f"Unsupported provider {provider!r}")
    if redact:
        secret = f"<REDACTED:{env_name}>"
    else:
        secret = api_key_value if api_key_value is not None else os.environ.get(env_name, "")
        if not secret:
            raise ValueError(f"Environment variable {env_name!r} is missing or empty")

    if provider == "openai":
        url = "https://api.openai.com/v1/chat/completions"
        headers = {
            "Content-Type": "application/json",
            "Authorization": f"Bearer {secret}",
        }
        messages: list[dict[str, str]] = []
        if system_prompt:
            messages.append({"role": "system", "content": system_prompt})
        messages.append({"role": "user", "content": prompt_text})
        body: dict[str, Any] = {
            "model": model,
            "temperature": temperature,
            "max_tokens": max_tokens,
            "messages": messages,
        }
        if json_mode:
            body["response_format"] = {"type": "json_object"}
    elif provider == "openrouter":
        url = "https://openrouter.ai/api/v1/chat/completions"
        headers = {
            "Content-Type": "application/json",
            "Authorization": f"Bearer {secret}",
            "HTTP-Referer": "https://local.theories.research",
            "X-Title": "theories-l11-external-llm-v1",
        }
        messages = []
        if system_prompt:
            messages.append({"role": "system", "content": system_prompt})
        messages.append({"role": "user", "content": prompt_text})
        body = {
            "model": model,
            "temperature": temperature,
            "max_tokens": max_tokens,
            "messages": messages,
            "usage": {"include": True},
        }
        if json_mode:
            body["response_format"] = {"type": "json_object"}
    elif provider == "gemini":
        url = f"https://generativelanguage.googleapis.com/v1beta/models/{model}:generateContent"
        headers = {
            "Content-Type": "application/json",
            "x-goog-api-key": secret,
        }
        gen_cfg: dict[str, Any] = {
            "temperature": temperature,
            "maxOutputTokens": max_tokens,
        }
        if gemini_disable_thinking:
            gen_cfg["thinkingConfig"] = {"thinkingBudget": 0}
        if json_mode:
            gen_cfg["responseMimeType"] = "application/json"
        body = {
            "contents": [{"parts": [{"text": prompt_text}]}],
            "generationConfig": gen_cfg,
        }
        if system_prompt:
            body["systemInstruction"] = {"parts": [{"text": system_prompt}]}
    else:
        raise ValueError(f"Unsupported provider {provider!r}")

    return {
        "provider": provider,
        "model": model,
        "url": url,
        "headers": headers,
        "body": body,
    }


def extract_response_and_usage(
    provider: str,
    response_json: dict[str, Any],
    prompt_text: str,
) -> dict[str, Any]:
    """Extract reply text and exact integer token counts + optional reported cost."""
    reported_cost: Decimal | None = None
    usage_estimated = False
    reasoning_tokens = 0

    if provider in ("openai", "openrouter"):
        choices = response_json.get("choices") or []
        if not choices:
            raise APICallError(f"{provider} response contained empty choices")
        msg = choices[0].get("message") or {}
        content = msg.get("content")
        if isinstance(content, list):
            text = "".join(str(p.get("text", "")) for p in content if isinstance(p, dict))
        else:
            text = "" if content is None else str(content)
        usage = response_json.get("usage")
        if isinstance(usage, dict):
            prompt_tokens = _to_nonneg_int(usage.get("prompt_tokens"))
            completion_tokens = _to_nonneg_int(usage.get("completion_tokens"))
            details = usage.get("completion_tokens_details")
            if isinstance(details, dict):
                reasoning_tokens = _to_nonneg_int(details.get("reasoning_tokens"))
            reported_cost = _to_decimal_safe(usage.get("cost"))
            if prompt_tokens == 0 and completion_tokens == 0:
                prompt_tokens = estimate_tokens_conservative(prompt_text)
                completion_tokens = estimate_tokens_conservative(text)
                usage_estimated = True
        else:
            prompt_tokens = estimate_tokens_conservative(prompt_text)
            completion_tokens = estimate_tokens_conservative(text)
            usage_estimated = True
        # Note: OpenAI completion_tokens normally includes reasoning_tokens; for
        # strict conservatism we leave completion_tokens untouched and do not
        # double-count if reasoning_tokens <= completion_tokens.
        extra_reasoning = 0
        if reasoning_tokens > completion_tokens:
            extra_reasoning = reasoning_tokens - completion_tokens
        return {
            "text": text,
            "prompt_tokens": prompt_tokens,
            "completion_tokens": completion_tokens,
            "reasoning_tokens": reasoning_tokens,
            "billed_extra_reasoning": extra_reasoning,
            "reported_cost_usd": reported_cost,
            "usage_estimated": usage_estimated,
        }

    if provider == "gemini":
        candidates = response_json.get("candidates") or []
        if not candidates:
            raise APICallError("gemini response contained empty candidates")
        content_obj = candidates[0].get("content") or {}
        parts = content_obj.get("parts") or []
        text = "".join(
            str(p.get("text", ""))
            for p in parts
            if isinstance(p, dict) and not p.get("thought", False)
        )
        usage = response_json.get("usageMetadata")
        if isinstance(usage, dict):
            prompt_tokens = _to_nonneg_int(usage.get("promptTokenCount"))
            completion_tokens = _to_nonneg_int(usage.get("candidatesTokenCount"))
            reasoning_tokens = _to_nonneg_int(usage.get("thoughtsTokenCount"))
            if prompt_tokens == 0 and completion_tokens == 0:
                prompt_tokens = estimate_tokens_conservative(prompt_text)
                completion_tokens = estimate_tokens_conservative(text)
                usage_estimated = True
        else:
            prompt_tokens = estimate_tokens_conservative(prompt_text)
            completion_tokens = estimate_tokens_conservative(text)
            usage_estimated = True
        # Gemini bills thoughtsTokenCount separately from candidatesTokenCount!
        return {
            "text": text,
            "prompt_tokens": prompt_tokens,
            "completion_tokens": completion_tokens,
            "reasoning_tokens": reasoning_tokens,
            "billed_extra_reasoning": reasoning_tokens,
            "reported_cost_usd": None,
            "usage_estimated": usage_estimated,
        }

    raise ValueError(f"Unsupported provider {provider!r}")


def load_jsonl_by_key(path: Path, key_field: str = "run_id") -> dict[str, dict[str, Any]]:
    result: dict[str, dict[str, Any]] = {}
    if not path.exists():
        return result
    for line_no, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), start=1):
        s = raw.strip()
        if not s:
            continue
        obj = json.loads(s, parse_float=Decimal)
        if not isinstance(obj, dict):
            raise ValueError(f"{path}:{line_no} is not a JSON object")
        key = obj.get(key_field)
        if isinstance(key, str):
            result[key] = obj
    return result


def append_jsonl_row(path: Path, row: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("a", encoding="utf-8") as f:
        f.write(canonical_json(row) + "\n")
        f.flush()


TransportFn = Callable[[dict[str, Any], int], tuple[int, str, dict[str, str]]]


def _default_urllib_transport(spec: dict[str, Any], timeout_s: int) -> tuple[int, str, dict[str, str]]:
    data = json.dumps(spec["body"]).encode("utf-8")
    req = urllib.request.Request(
        url=spec["url"],
        data=data,
        headers=spec["headers"],
        method="POST",
    )
    try:
        with urllib.request.urlopen(req, timeout=timeout_s) as resp:
            status = int(resp.status)
            body = resp.read().decode("utf-8", errors="replace")
            hdrs = {k.lower(): v for k, v in resp.headers.items()}
            return status, body, hdrs
    except urllib.error.HTTPError as exc:
        body = exc.read().decode("utf-8", errors="replace")
        hdrs = {k.lower(): v for k, v in (exc.headers.items() if exc.headers else [])}
        return int(exc.code), body, hdrs


def _sanitize_error_snippet(text: str, secret: str) -> str:
    cleaned = text[:400].replace("\n", " ")
    if secret and secret in cleaned:
        cleaned = cleaned.replace(secret, "<REDACTED>")
    return cleaned


class BudgetedAPIClient:
    """Thread-safe, disk-backed, USD-capped client shared across all packs."""

    def __init__(
        self,
        cost_ledger_path: Path = DEFAULT_COST_LEDGER_PATH,
        hard_stop_usd: Decimal = DEFAULT_HARD_STOP_USD,
        pack_caps_usd: dict[str, Decimal] | None = None,
        transport: TransportFn | None = None,
        sleep_fn: Callable[[int], None] = time.sleep,
        max_retries: int = 4,
        timeout_s: int = 90,
    ) -> None:
        self.cost_ledger_path = Path(cost_ledger_path)
        self.hard_stop_usd = Decimal(str(hard_stop_usd))
        self.pack_caps_usd: dict[str, Decimal] = {
            k: Decimal(str(v)) for k, v in (pack_caps_usd or {}).items()
        }
        self._transport: TransportFn = transport or _default_urllib_transport
        self._sleep = sleep_fn
        self.max_retries = max_retries
        self.timeout_s = timeout_s
        self._lock = threading.Lock()
        self._cumulative_usd = Decimal("0")
        self._pack_spend_usd: dict[str, Decimal] = {}
        self._load_existing_ledger()

    def _load_existing_ledger(self) -> None:
        total = Decimal("0")
        by_pack: dict[str, Decimal] = {}
        if self.cost_ledger_path.exists():
            for raw in self.cost_ledger_path.read_text(encoding="utf-8").splitlines():
                s = raw.strip()
                if not s:
                    continue
                obj = json.loads(s)
                c = _to_decimal_safe(obj.get("cost_usd_exact"))
                if c is not None:
                    total += c
                    pk = str(obj.get("pack", "unknown"))
                    by_pack[pk] = by_pack.get(pk, Decimal("0")) + c
        self._cumulative_usd = total
        self._pack_spend_usd = by_pack

    def current_spend_usd(self) -> Decimal:
        with self._lock:
            return self._cumulative_usd

    def pack_spend_usd(self, pack: str) -> Decimal:
        with self._lock:
            return self._pack_spend_usd.get(pack, Decimal("0"))

    def summarize_costs(self) -> dict[str, Any]:
        with self._lock:
            by_pack: dict[str, Decimal] = {}
            by_provider_model: dict[str, Decimal] = {}
            calls_by_pm: dict[str, int] = {}
            total_calls = 0
            if self.cost_ledger_path.exists():
                for raw in self.cost_ledger_path.read_text(encoding="utf-8").splitlines():
                    s = raw.strip()
                    if not s:
                        continue
                    obj = json.loads(s)
                    c = _to_decimal_safe(obj.get("cost_usd_exact")) or Decimal("0")
                    pk = str(obj.get("pack", "unknown"))
                    pm = f"{obj.get('provider', '?')}:{obj.get('model', '?')}"
                    by_pack[pk] = by_pack.get(pk, Decimal("0")) + c
                    by_provider_model[pm] = by_provider_model.get(pm, Decimal("0")) + c
                    calls_by_pm[pm] = calls_by_pm.get(pm, 0) + 1
                    total_calls += 1
            return {
                "total_calls": total_calls,
                "total_usd": str(self._cumulative_usd.quantize(COST_QUANT)),
                "hard_stop_usd": str(self.hard_stop_usd.quantize(COST_QUANT)),
                "by_pack_usd": {k: str(v.quantize(COST_QUANT)) for k, v in sorted(by_pack.items())},
                "by_provider_model_usd": {
                    k: str(v.quantize(COST_QUANT)) for k, v in sorted(by_provider_model.items())
                },
                "calls_by_provider_model": dict(sorted(calls_by_pm.items())),
            }

    def _check_budget_locked(self, pack: str) -> None:
        if self._cumulative_usd >= self.hard_stop_usd:
            raise BudgetCapReached(
                f"Global hard stop reached: spend=${self._cumulative_usd} >= cap=${self.hard_stop_usd}"
            )
        pack_cap = self.pack_caps_usd.get(pack)
        if pack_cap is not None and self._pack_spend_usd.get(pack, Decimal("0")) >= pack_cap:
            raise BudgetCapReached(
                f"Pack {pack!r} cap reached: spend=${self._pack_spend_usd.get(pack, Decimal('0'))} >= cap=${pack_cap}"
            )

    def _record_call_locked(
        self,
        *,
        pack: str,
        run_id: str,
        provider: str,
        model: str,
        prompt_tokens: int,
        completion_tokens: int,
        reasoning_tokens: int,
        cost_usd: Decimal,
        http_status: int,
        latency_ms: int,
        usage_estimated: bool,
    ) -> dict[str, Any]:
        self._cumulative_usd += cost_usd
        self._pack_spend_usd[pack] = self._pack_spend_usd.get(pack, Decimal("0")) + cost_usd
        entry = {
            "timestamp_utc": _utc_now_iso(),
            "pack": pack,
            "run_id": run_id,
            "provider": provider,
            "model": model,
            "prompt_tokens": prompt_tokens,
            "completion_tokens": completion_tokens,
            "reasoning_tokens": reasoning_tokens,
            "cost_usd_exact": str(cost_usd.quantize(COST_QUANT)),
            "cumulative_usd_exact": str(self._cumulative_usd.quantize(COST_QUANT)),
            "http_status": http_status,
            "latency_ms": latency_ms,
            "usage_estimated": usage_estimated,
        }
        append_jsonl_row(self.cost_ledger_path, entry)
        return entry

    def call(
        self,
        *,
        pack: str,
        run_id: str,
        provider: str,
        model: str,
        prompt_text: str,
        system_prompt: str | None = None,
        max_tokens: int = 1024,
        temperature: int = 0,
        api_key_env: str | None = None,
        gemini_disable_thinking: bool = True,
        json_mode: bool = False,
    ) -> dict[str, Any]:
        env_name = api_key_env or PROVIDER_DEFAULT_ENV.get(provider, "")
        secret = os.environ.get(env_name, "")
        if not secret:
            raise APICallError(f"Environment variable {env_name!r} is missing or empty")

        spec = build_request_spec(
            provider=provider,
            model=model,
            prompt_text=prompt_text,
            system_prompt=system_prompt,
            max_tokens=max_tokens,
            temperature=temperature,
            api_key_value=secret,
            api_key_env=env_name,
            gemini_disable_thinking=gemini_disable_thinking,
            json_mode=json_mode,
            redact=False,
        )

        last_err: str = ""
        for attempt in range(self.max_retries + 1):
            with self._lock:
                self._check_budget_locked(pack)

            t0 = time.monotonic()
            try:
                status, raw_body, hdrs = self._transport(spec, self.timeout_s)
            except (urllib.error.URLError, TimeoutError, OSError) as exc:
                last_err = f"network_error: {_sanitize_error_snippet(str(exc), secret)}"
                if attempt < self.max_retries:
                    self._sleep(min(30, 2 ** (attempt + 1)))
                    continue
                raise APICallError(f"{provider}:{model} {run_id} failed: {last_err}") from exc
            latency_ms = max(0, int((time.monotonic() - t0) * 1000))

            if status == 200:
                try:
                    parsed = json.loads(raw_body, parse_float=Decimal)
                except json.JSONDecodeError as exc:
                    raise APICallError(
                        f"{provider}:{model} {run_id} returned invalid JSON body: {exc}"
                    ) from exc
                info = extract_response_and_usage(provider, parsed, prompt_text)
                cost = compute_cost_usd(
                    provider=provider,
                    model=model,
                    prompt_tokens=info["prompt_tokens"],
                    completion_tokens=info["completion_tokens"],
                    reasoning_tokens=info["billed_extra_reasoning"],
                    reported_cost_usd=info["reported_cost_usd"],
                )
                with self._lock:
                    ledger_row = self._record_call_locked(
                        pack=pack,
                        run_id=run_id,
                        provider=provider,
                        model=model,
                        prompt_tokens=info["prompt_tokens"],
                        completion_tokens=info["completion_tokens"],
                        reasoning_tokens=info["reasoning_tokens"],
                        cost_usd=cost,
                        http_status=status,
                        latency_ms=latency_ms,
                        usage_estimated=info["usage_estimated"],
                    )
                return {
                    "text": info["text"],
                    "prompt_tokens": info["prompt_tokens"],
                    "completion_tokens": info["completion_tokens"],
                    "reasoning_tokens": info["reasoning_tokens"],
                    "cost_usd_exact": ledger_row["cost_usd_exact"],
                    "cumulative_usd_exact": ledger_row["cumulative_usd_exact"],
                    "latency_ms": latency_ms,
                    "usage_estimated": info["usage_estimated"],
                }

            snippet = _sanitize_error_snippet(raw_body, secret)
            last_err = f"HTTP {status}: {snippet}"
            if status in TRANSIENT_HTTP_CODES and attempt < self.max_retries:
                wait_s = min(30, 2 ** (attempt + 1))
                ra = hdrs.get("retry-after", "")
                if ra.isdigit():
                    wait_s = min(30, max(1, int(ra)))
                self._sleep(wait_s)
                continue
            raise APICallError(f"{provider}:{model} {run_id} failed: {last_err}")

        raise APICallError(f"{provider}:{model} {run_id} exhausted retries: {last_err}")
