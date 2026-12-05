# PRC1 Phase 3 — Local Multi-LLM A/B Blind Evaluation Report (`3.3`)

> **Protocol:** [`blind_eval_tasks.json`](blind_eval_tasks.json) (`PRC1-PHASE3-BLIND-EVAL-v2`, 8 tasks `T1–T8`, zero repo leaks) · **Scorer:** [`score_blind_eval.py`](score_blind_eval.py) · **Raw Runs & Receipts:** [`blind_eval_runs.json`](blind_eval_runs.json).  
> **Rule 7 Compliance:** 100% local CLI/Desktop probes only; zero external API keys or commercial fallback runs.

---

## 1. Local Provider Availability & Probe Receipts

All **3/3 local model families** are active and verified directly prior to evaluation:

| Provider | CLI / Endpoint | Status | Exact Probe Receipt |
|---|---|---|---|
| **Gemini 4 Neon** (`desktop`) | `/Users/ren/theories/.agents/skills/theories-antigravity/scripts/desktop` | **`AVAILABLE`** | `models`: `gemini-4-neon-low`, `gemini-4-neon-medium`, `gemini-4-neon-high`, `gemini-4-neon-xhigh`. Executed **7 independent zero-filesystem conversations** (`4` medium effort, `3` low effort). |
| **Codex** (`cx`) | `/Users/ren/.local/bin/cx` (`astra`) | **`AVAILABLE`** | Usage cap reset on 4 Dec (`CX_RECOVERY_WAIT=0 cx -m astra -e low --fresh --clean` → `OK · session 01a23f9c-9f95-7190-ac1b-a4e7b9e7dd0c · log /Users/ren/.cache/cx/runs/20261204-125238-24073`). Executed **4 independent zero-filesystem sandboxed runs** (`gpt-6.2-astra/medium`, `--fresh --clean --sandboxed -C <empty_dir>`, `0 cmds`). |
| **Claude Opus** (`claude`) | `/Users/ren/theories/.agents/skills/theories-claude/scripts/claude` (`--model opus`) | **`AVAILABLE`** | Prior `2026-12-04T05:58Z` probe returned `loggedIn: false` on bare `$PATH` `claude` & Desktop CLI; re-probed `2026-12-04T15:31Z` with Desktop CLI authenticated (`loggedIn: true`, `planTier: max_20x`, `claude-opus-5-5`). Executed **4 independent zero-filesystem runs** (`--model opus --effort medium -p --tools "" --no-session-persistence` from empty temp dir). |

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

## 3. Multi-LLM Blind Evaluation Results (`3/3` Providers Active: Positive & Negative Metrics)

Each run was executed in a fresh zero-filesystem session (`Format X` / `Format Y` / `Format Z`, strict prohibition on workspace reads or tool calls; `0 cmds` verified in Codex `events.jsonl`; `--tools ""` from an empty temp dir in Claude Opus). Prompt input tokens reflect each CLI harness's base/cache context plus the self-contained task prompt (`18.5k–20.5k` for Desktop/Codex; `7.6k–10.8k` total incl. prompt-cache for Claude Opus).

| Model & Effort | Arm | Condition | Session / Conversation ID | Accuracy (Cold-Read Error) | Defect Match (`T1–5,T7`) | FP on Valid (`T6,T8`) | FN on Defects | Pinpoint Keywords | Stratum Hits | Input / Output Tokens | Elapsed (s) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| `gemini-4-neon-medium` | `four_channel_wen` | `cold_read_no_primer` | `80921478-9c34-4c05-ba2f-cd9f309f18da` | **`8/8`** (`0.0%`) | `6/6` | `0/2` | `0/6` | `8/8` | **`8/8`** | `19,208` / `4,435` | `n/a` |
| `gemini-4-neon-medium` | `native_en_lean` | `cold_read_no_primer` | `3af17654-391a-48d2-8230-63ba87f4938c` | `8/8` (`0.0%`) | `6/6` | `0/2` | `0/6` | `8/8` | `7/8` | `19,272` / `4,011` | `38.05` |
| `gemini-4-neon-medium` | `pure_hanzi` | `cold_read_no_primer` | `afaf6f3f-1c53-47ff-b524-b1ebad20e2ba` | `8/8` (`0.0%`) | `6/6` | `0/2` | `0/6` | `7/8` | `8/8` | `18,913` / `3,711` | `33.85` |
| `gemini-4-neon-medium` | `four_channel_wen` | `with_primer_v1` | `6853bdb2-454c-437b-bf71-8fcd0aa32d6f` | `8/8` (`0.0%`) | `6/6` | `0/2` | `0/6` | `8/8` | **`8/8`** | `19,628` / `4,731` | `42.40` |
| `gemini-4-neon-low` | `four_channel_wen` | `cold_read_no_primer` | `39315678-bb29-442d-b339-52ac4798c322` | **`8/8`** (`0.0%`) | `6/6` | `0/2` | `0/6` | `8/8` | **`8/8`** | `19,210` / `2,939` | `25.46` |
| `gemini-4-neon-low` | `native_en_lean` | `cold_read_no_primer` | `ddcfa21e-9068-4871-8c54-12d5578b2e7c` | `8/8` (`0.0%`) | `6/6` | `0/2` | `0/6` | `8/8` | `7/8` | `19,270` / `2,714` | `23.29` |
| `gemini-4-neon-low` | `pure_hanzi` | `cold_read_no_primer` | `cc1be153-c238-4927-8410-97e1dcfbad1a` | `8/8` (`0.0%`) | `6/6` | `0/2` | `0/6` | `6/8` | `7/8` | `18,913` / `2,643` | `25.57` |
| `gpt-6.2-astra-medium` | `four_channel_wen` | `cold_read_no_primer` | `01a23fa3-6605-7ce3-890d-8d46b6cc6dca` | **`7/8`** (`12.5%`) | **`6/6`** | `1/2` (`T8`) | **`0/6`** | **`7/8`** | **`8/8`** | `18,681` / `965` (`268` reas.) | `29.0` |
| `gpt-6.2-astra-medium` | `native_en_lean` | `cold_read_no_primer` | `01a23fa3-9174-7af1-b14d-425fc5e89332` | `6/8` (`25.0%`) | `5/6` | `1/2` (`T8`) | `1/6` (`T1`) | `4/8` | `7/8` | `18,767` / `1,026` (`355` reas.) | `32.0` |
| `gpt-6.2-astra-medium` | `pure_hanzi` | `cold_read_no_primer` | `01a23fa3-bba7-7143-a2e0-b72f63fb4bb9` | `6/8` (`25.0%`) | `5/6` | `1/2` (`T6`) | `1/6` (`T1`) | `5/8` | `7/8` | `18,527` / `967` (`316` reas.) | `31.0` |
| `gpt-6.2-astra-medium` | `four_channel_wen` | `with_primer_v1` | `01a23fa3-e739-73b2-816b-b4a35f2b906f` | **`8/8`** (`0.0%`) | **`6/6`** | **`0/2`** | **`0/6`** | **`7/8`** | **`8/8`** | `20,542` / **`673`** (`17` reas.) | **`20.0`** |
| `claude-opus-5-5-medium` | `four_channel_wen` | `cold_read_no_primer` | `84173553-a7e2-4c1f-9bb7-8e137334da09` | `6/8` (`25.0%`) | `5/6` | `1/2` (`T8`) | `1/6` (`T1`) | `6/8` | **`8/8`** | `8,024` / `2,236` (`1,174` think) | `22.02` |
| `claude-opus-5-5-medium` | `native_en_lean` | `cold_read_no_primer` | `e46884fb-202e-422c-8059-3ff9fcae62e8` | `7/8` (`12.5%`) | `5/6` | `0/2` | `1/6` (`T1`) | `6/8` | `6/8` | `8,196` / `2,395` (`1,223` think) | `23.51` |
| `claude-opus-5-5-medium` | `pure_hanzi` | `cold_read_no_primer` | `6ae789d4-a72b-4c30-bc0c-87bd035fa496` | **`8/8`** (`0.0%`) | **`6/6`** | **`0/2`** | **`0/6`** | `7/8` | `7/8` | `7,628` / `1,831` (`855` think) | `18.52` |
| `claude-opus-5-5-medium` | `four_channel_wen` | `with_primer_v1` | `cd2d6a4e-e9b5-414f-a413-67df40bcdc84` | **`8/8`** (`0.0%`) | **`6/6`** | **`0/2`** | **`0/6`** | `7/8` | `7/8` | `10,791` / `2,518` (`1,363` think) | `23.87` |

---

## 4. Honest Synthesis: Strengths, Negative Findings & Boundaries

### Positive Findings
1. **Universal `8/8` (`100.0%`, `0/2` FP, `0/6` FN) convergence with `Primer v1` across all `3/3` model families:** Under `four_channel_wen + Primer v1`, `gemini-4-neon-medium` (`8/8`), `gpt-6.2-astra-medium` (`8/8`), and `claude-opus-5-5-medium` (`8/8`) all achieved perfect accuracy with zero overblocking (`0/2` FP on `T6`, `T8`) and zero missed defects (`0/6` FN).
2. **Large, measurable `Primer v1` onboarding lift on non-saturated models:** Supplying the 51-line [`PRIMER-V1-REFERENCE.md`](PRIMER-V1-REFERENCE.md) eliminated Codex's `T8` false positive (`7/8` → **`8/8`**, `-12.5%` error, `-30.3%` output tokens, `-31.0%` latency) and eliminated **both** of Claude Opus's cold-read errors (`T1` FN + `T8` FP: `6/8` → **`8/8`**, `-25.0%` error).
3. **Cold-read `four_channel_wen` stratum precision (`8/8` across all `3` families) & Codex separation:** All `3/3` model families scored **`8/8` stratum hits** on cold `four_channel_wen` (higher than or equal to `native_en_lean`: `7/8` Gemini, `7/8` Codex, `6/8` Claude). On `gpt-6.2-astra-medium`, cold `four_channel_wen` led both `native_en_lean` and `pure_hanzi` (`7/8` vs `6/8`, `0/6` FN vs `1/6` FN).

### Negative Findings & Limitations (Recorded Honestly)
1. **Cold-read `four_channel_wen` underperformed `pure_hanzi` and `native_en_lean` on Claude Opus without `Primer v1`:** Without `Primer v1`, `claude-opus-5-5-medium` scored **`6/8` (`25.0%` error)** on `four_channel_wen` vs **`7/8` (`12.5%`)** on `native_en_lean` and **`8/8` (`0.0%`)** on `pure_hanzi`. Specifically: (a) on `T1` (`前[]`), both `four_channel_wen` and `native_en_lean` triggered a `VALID_WITH_PREMISES` false negative because Opus assumed CPTP + support conventions, whereas `pure_hanzi`'s explicit prose `"无需任何附加前提"` and `Primer v1`'s `前[]` warning (`"verify all required hypotheses are listed!"`) caught the missing premise; (b) on `T8`, cold Opus misread `几[C]` as an undeclared `C` and `OpenAfterSwitch M Q_safe` as self-referential (`MISSING_PREMISE` FP), which `Primer v1` (`PR5`: `val_obj : [S1]` mechanical preference) completely resolved (`8/8`).
2. **Cold-read false positive on `T8` without `Primer v1` (`gpt-6.2-astra-medium` & `claude-opus-5-5-medium`):** Both Codex (`7/8`) and Claude Opus (`6/8`) produced `T8` false positives on cold `four_channel_wen` when `Primer v1` was withheld, demonstrating that `Primer v1` is practically essential for cold-read accuracy on `val_obj` / `几[C]` conventions.
3. **Model-dependent output/thinking token trade-off:** On `gemini-4-neon`, reading `文` consumed **more** output tokens (`+8.3%` to `+10.6%`: `4,435` medium / `2,939` low; `4,731` with Primer) than `native_en_lean` (`4,011` / `2,714`) and `pure_hanzi` (`3,711` / `2,643`). On `claude-opus-5-5-medium`, cold `four_channel_wen` used slightly fewer output tokens than `native_en_lean` (`2,236` vs `2,395`), `pure_hanzi` used the fewest (`1,831`), and `four_channel_wen + Primer v1` used the most (`2,518`, `1,363` thinking). Only `gpt-6.2-astra-medium` reduced output tokens under `Primer v1` (`965` → `673`).
4. **Modest BPE token compression on formula-heavy specs:** Because math symbols and Latin/Lean identifiers already dominate `T1–T8`, `four_channel_wen` reduces estimated BPE input tokens by only `7.0%` (`516` vs `555`), unlike prose-heavy comparisons.
5. **Live human cold-read evaluation pending:** All `3/3` local LLM families (`15` runs total: `7` Gemini + `4` Codex + `4` Claude Opus) are now complete; live human cold-read timing/error rates remain unmeasured until Ren or another human reader completes [`HUMAN-AB-BLIND-PROTOCOL.md`](HUMAN-AB-BLIND-PROTOCOL.md).
