# Protocol — `L11-EXTERNAL-LLM-V1` (Budget-Capped External Multi-LLM Suite)

## 1. Authorization & Hard Budget Lock
- Authorized total ceiling: **`$20.00` USD** (Ren, 2026-12-22).
- Code-enforced global hard stop: **`$18.00` USD** (`api_client.py` `DEFAULT_HARD_STOP_USD = Decimal("18.00")`), verified against both in-memory and on-disk `cost_ledger.jsonl` before every HTTP call.
- Pack sub-caps:
  - `smoke`: `$0.25`
  - `pack_a` (`Q14-GENESIS-V2`): `$9.00`
  - `pack_b` (`Q10 / Q13+3-Principles / Q15 v2`): remaining headroom up to global `$18.00` hard stop.
- Real-human experiments: explicitly deferred until after external multi-LLM results and post-run reflection.

## 2. Verified Independent External Model Families (Smoke-Tested Pre-Execution)
All three independent model families verified live via `smoke_test.py` + `json_mode=True` transport probe (2026-12-22; zero prompt modification, `response_format={"type":"json_object"}`):
1. **OpenAI (`OPENAI_API_KEY`)**: `openai:gpt-4o-mini` (`temperature=0`, `max_tokens=1024`, `json_mode=True`; conservative rate `$0.15 / $0.60` per 1M tokens).
2. **Google Gemini via OpenRouter (`OPENROUTER_API_KEY`)**: `openrouter:google/gemini-2.5-flash-lite` (`temperature=0`, `max_tokens=1024`, `json_mode=True`, `usage.include=true`, verified `reasoning_tokens=0`; `$0.10 / $0.40` per 1M tokens). *Note:* direct `GEMINI_API_KEY` hit free-tier RPM HTTP 429 during calibration and deprecated `gemini-2.5-flash*`/`gemini-2.0-flash` with HTTP 404, so Gemini family was routed via OpenRouter prior to full/Pack-B execution.
3. **DeepSeek via OpenRouter (`OPENROUTER_API_KEY`)**: `openrouter:deepseek/deepseek-chat-v3-0324` (`temperature=0`, `max_tokens=1024`, `json_mode=True`, `usage.include=true`, verified `reasoning_tokens=0`; conservative rate `max(reported_cost, $0.35 / $1.00)` per 1M tokens).

## 3. Architectural Boundary Honesty (`DE-30` / `DE-31`)
1. **Channel Transmission ≠ Autonomous Discovery**: Pack A (`Q14-GENESIS-V2` Track B / Track B-Online) tests autonomous probe/distinction genesis with zero candidate rules; Pack B (`B4`, `Q15 v2`) tests cross-context-window transmission of provided channel state bits (`symptom_code`, `pending_revision`).
2. **Non-Sovereign Coordination ≠ Zero Shared Conservation Floor**: Pack B `B1` (`Q10`) tests shared aggregate conservation accounting (`sharedFloor + totalDraw ≤ env + regen`), while `B2` (`Q13` rotating anchor + epoch fencing) and `B3` (3-cycle holonomy audit) test non-sovereign coordination & audit layers.
3. **External-Model ≠ External-Human**: Outputs are strictly `clean_external_api` (`external-model` stratum), never logged to human ledgers (`pilot_runs_ledger.jsonl` / `live_runs_ledger.jsonl`) or `q14-genesis-v2/live_runs_ledger_v2.jsonl`. All 7 frozen files under `empirical/agents/q14-genesis-v2/FREEZE-SPEC-V2.json` remain untouched.
