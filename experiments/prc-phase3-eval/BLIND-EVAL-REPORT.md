# PRC1 Phase 3 — Local Multi-LLM A/B Blind Evaluation Report (`3.3`)

> **Protocol:** [`blind_eval_tasks.json`](blind_eval_tasks.json) (`PRC1-PHASE3-BLIND-EVAL-v2`, 8 tasks `T1–T8`, zero repo leaks) · **Scorer:** [`score_blind_eval.py`](score_blind_eval.py) · **Raw Runs & Receipts:** [`blind_eval_runs.json`](blind_eval_runs.json).  
> **Rule 7 Compliance:** 100% local CLI/Desktop probes only; zero external API keys or commercial fallback runs.

---

## 1. Local Provider Availability & Probe Receipts

All 3 local providers were probed directly prior to evaluation:

| Provider | CLI / Endpoint | Status | Exact Probe Receipt |
|---|---|---|---|
| **Gemini 4 Neon** (`desktop`) | `/Users/ren/theories/.agents/skills/theories-antigravity/scripts/desktop` | **`AVAILABLE`** | `models`: `gemini-4-neon-low`, `gemini-4-neon-medium`, `gemini-4-neon-high`, `gemini-4-neon-xhigh`. Executed **7 independent zero-filesystem conversations** (`4` medium effort, `3` low effort). |
| **Codex** (`cx`) | `/Users/ren/.local/bin/cx` (`astra` & default `sol`) | **`USAGE_LIMIT_BLOCKED`** | `CX_RECOVERY_WAIT=0 cx -m astra -e low --fresh --clean` → `FAILED · session 01a23e4b-0186-7ca1-b4dc-ba02ed26736d · gpt-6.2-astra/low` (`You’ve hit your usage limit`, reset Dec 10, 2026; log `/Users/ren/.cache/cx/runs/20261204-064352-43978`). Default `cx` (`gpt-6.2-sol`) → `FAILED · session 01a23e4b-1263-7ba1-973a-9070f98d3435` (log `/Users/ren/.cache/cx/runs/20261204-064356-44412`). |
| **Claude** (`claude`) | `/Users/ren/.local/bin/claude` & `.agents/skills/theories-claude/scripts/claude` | **`UNAUTHENTICATED_BLOCKED`** | Both CLIs returned `"loggedIn": false`, `"authMethod": "none"`, `"apiProvider": "firstParty"`. No external API fallback used (Rule 7). |

---

## 2. Corpus Compression & Token Proxy Density (`T1–T8`)

Measured deterministically by `python3 -B -O experiments/prc-phase3-eval/score_blind_eval.py`:

| Arm (`Form`) | Total Chars | Avg Chars | Ratio vs EN Lean | Total UTF-8 Bytes | Est. BPE Tokens | Token Ratio vs EN Lean |
|---|---|---|---|---|---|---|
| **Four-Channel `文`** (`Form X`) | `1,644` | `205.5` | **`0.673x`** (`-32.7%`) | `1,891` (`0.738x`) | `516` | **`0.930x`** (`-7.0%`) |
| **Native EN Lean 4** (`Form Y`) | `2,441` | `305.1` | `1.000x` | `2,562` (`1.000x`) | `555` | `1.000x` |
| **Pure Hanzi Prose** (`Form Z`) | `713` | `89.1` | `0.292x` (`-70.8%`) | `2,139` (`0.835x`) | `783` | **`1.411x`** (`+41.1%`) |

**Key density observation:** Pure Hanzi achieves the smallest raw character count (`0.292x`) at the expense of **+41.1% BPE token inflation** (`783` vs `555` tokens) and loss of explicit structural/stratum/scale metadata. Four-Channel `文` compresses characters by **32.7%** and UTF-8 bytes by **26.2%** relative to Native EN Lean 4 while remaining **7.0%** cheaper in estimated BPE tokens.

---

## 3. Gemini 4 Neon Blind Evaluation Results (Positive & Negative Metrics)

Each run was executed in a fresh zero-filesystem conversation (`Format X` / `Format Y` / `Format Z`, strict prohibition on workspace reads or tool calls). Prompt input tokens (`~18.9k–19.6k`) reflect the Desktop project harness base context plus the self-contained task prompt.

| Model & Effort | Arm | Condition | Conversation ID | Accuracy (Cold-Read Error) | Defect Match (`T1–5,T7`) | FP on Valid (`T6,T8`) | FN on Defects | Pinpoint Keywords | Stratum Hits | Input / Output Tokens | Elapsed (s) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| `gemini-4-neon-medium` | `four_channel_wen` | `cold_read_no_primer` | `80921478-9c34-4c05-ba2f-cd9f309f18da` | **`8/8`** (`0.0%`) | `6/6` | `0/2` | `0/6` | `8/8` | **`8/8`** | `19,208` / `4,435` | `n/a` |
| `gemini-4-neon-medium` | `native_en_lean` | `cold_read_no_primer` | `3af17654-391a-48d2-8230-63ba87f4938c` | `8/8` (`0.0%`) | `6/6` | `0/2` | `0/6` | `8/8` | `7/8` | `19,272` / `4,011` | `38.05` |
| `gemini-4-neon-medium` | `pure_hanzi` | `cold_read_no_primer` | `afaf6f3f-1c53-47ff-b524-b1ebad20e2ba` | `8/8` (`0.0%`) | `6/6` | `0/2` | `0/6` | `7/8` | `8/8` | `18,913` / `3,711` | `33.85` |
| `gemini-4-neon-medium` | `four_channel_wen` | `with_primer_v1` | `6853bdb2-454c-437b-bf71-8fcd0aa32d6f` | `8/8` (`0.0%`) | `6/6` | `0/2` | `0/6` | `8/8` | **`8/8`** | `19,628` / `4,731` | `42.40` |
| `gemini-4-neon-low` | `four_channel_wen` | `cold_read_no_primer` | `39315678-bb29-442d-b339-52ac4798c322` | **`8/8`** (`0.0%`) | `6/6` | `0/2` | `0/6` | `8/8` | **`8/8`** | `19,210` / `2,939` | `25.46` |
| `gemini-4-neon-low` | `native_en_lean` | `cold_read_no_primer` | `ddcfa21e-9068-4871-8c54-12d5578b2e7c` | `8/8` (`0.0%`) | `6/6` | `0/2` | `0/6` | `8/8` | `7/8` | `19,270` / `2,714` | `23.29` |
| `gemini-4-neon-low` | `pure_hanzi` | `cold_read_no_primer` | `cc1be153-c238-4927-8410-97e1dcfbad1a` | `8/8` (`0.0%`) | `6/6` | `0/2` | `0/6` | `6/8` | `7/8` | `18,913` / `2,643` | `25.57` |

---

## 4. Honest Synthesis: Strengths, Negative Findings & Boundaries

### Positive Findings
1. **Zero false-positive overblocking & full stratum precision:** On `four_channel_wen`, Gemini 4 Neon (`medium` and `low`) achieved `8/8` label accuracy, `0/2` false positives on `T6` and `T8`, `8/8` pinpoint keyword matches, and **`8/8` stratum identification** (outperforming `native_en_lean`'s `7/8` stratum match on both effort levels and `pure_hanzi`'s `6/8` keyword / `7/8` stratum matches at `low` effort).
2. **Concrete counterexample & non-overblocking robustness:** `T7` (`CompetingClocks` tie `2+2=4` falsifying `< 4`) and `T8` (valid `val_obj:[S1]` + `[S2@V_eco]` with explicit `obs`) were classified with `0` errors across all runs.

### Negative Findings & Limitations (Recorded Honestly)
1. **Reasoning/output token overhead (`+8.3%` to `+10.6%`):** On `gemini-4-neon`, reading `four_channel_wen` consumed **more output/thinking tokens** (`4,435` medium / `2,939` low; `4,731` with Primer) than `native_en_lean` (`4,011` medium / `2,714` low) and `pure_hanzi` (`3,711` medium / `2,643` low), with slightly higher latency (`25.46s` vs `23.29s` at `low`). Compact surface syntax lowers *input* character/byte volume (`0.673x` chars), not LLM internal thinking tokens on cold reads.
2. **Modest BPE token compression on formula-heavy specs:** Because math symbols and Latin/Lean identifiers already dominate `T1–T8`, `four_channel_wen` reduces estimated BPE input tokens by only `7.0%` (`516` vs `555`), unlike prose-heavy comparisons.
3. **Ceiling saturation on `gemini-4-neon` (no Primer delta observed):** `gemini-4-neon` saturated at `8/8` even at `low` effort without `Primer v1`, yielding `0%` cold-read error rate delta between `cold_read_no_primer` and `with_primer_v1` on this single available model family.
4. **Provider coverage gap (`1/3` local LLM families available):** Due to `cx` hitting its ChatGPT usage cap (`Dec 10, 2026`) and `claude` CLI being unauthenticated (`loggedIn: false`), multi-model variance across Codex and Claude—and live human cold-read timing/error rates—remain unmeasured here and ready for execution via [`HUMAN-AB-BLIND-PROTOCOL.md`](HUMAN-AB-BLIND-PROTOCOL.md).
