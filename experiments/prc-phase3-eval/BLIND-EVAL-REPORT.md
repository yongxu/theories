# PRC1 Phase 3 — Local Multi-LLM A/B Blind Evaluation Report (`3.3`)

> **Protocol:** [`blind_eval_tasks.json`](blind_eval_tasks.json) (`PRC1-PHASE3-BLIND-EVAL-v2`, 8 tasks `T1–T8`, zero repo leaks) · **Scorer:** [`score_blind_eval.py`](score_blind_eval.py) · **Raw Runs & Receipts:** [`blind_eval_runs.json`](blind_eval_runs.json).  
> **Rule 7 Compliance:** 100% local CLI/Desktop probes only; zero external API keys or commercial fallback runs.

---

## 1. Local Provider Availability & Probe Receipts

All 3 local providers were probed directly prior to evaluation:

| Provider | CLI / Endpoint | Status | Exact Probe Receipt |
|---|---|---|---|
| **Gemini 4 Neon** (`desktop`) | `/Users/ren/theories/.agents/skills/theories-antigravity/scripts/desktop` | **`AVAILABLE`** | `models`: `gemini-4-neon-low`, `gemini-4-neon-medium`, `gemini-4-neon-high`, `gemini-4-neon-xhigh`. Executed **7 independent zero-filesystem conversations** (`4` medium effort, `3` low effort). |
| **Codex** (`cx`) | `/Users/ren/.local/bin/cx` (`astra`) | **`AVAILABLE`** | Usage cap reset on 4 Dec (`CX_RECOVERY_WAIT=0 cx -m astra -e low --fresh --clean` → `OK · session 01a23f9c-9f95-7190-ac1b-a4e7b9e7dd0c · log /Users/ren/.cache/cx/runs/20261204-125238-24073`). Executed **4 independent zero-filesystem sandboxed runs** (`gpt-6.2-astra/medium`, `--fresh --clean --sandboxed -C <empty_dir>`, `0 cmds`). |
| **Claude** (`claude`) | `/Users/ren/.local/bin/claude` & `.agents/skills/theories-claude/scripts/claude` | **`UNAUTHENTICATED_BLOCKED`** | Both CLIs returned `"loggedIn": false`, `"authMethod": "none"`, `"apiProvider": "firstParty"` (re-verified `2026-12-04T05:58Z`). No external API fallback used (Rule 7). |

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

## 3. Multi-LLM Blind Evaluation Results (`2/3` Providers Active: Positive & Negative Metrics)

Each run was executed in a fresh zero-filesystem session (`Format X` / `Format Y` / `Format Z`, strict prohibition on workspace reads or tool calls; `0 cmds` verified in Codex `events.jsonl`). Prompt input tokens (`~18.5k–20.5k`) reflect the Desktop/Codex base harness context plus the self-contained task prompt.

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

---

## 4. Honest Synthesis: Strengths, Negative Findings & Boundaries

### Positive Findings
1. **Cross-model `four_channel_wen` advantage on Codex (`gpt-6.2-astra-medium`) & full stratum precision:** Unlike `gemini-4-neon` (which saturated at `8/8` on all cold arms), `gpt-6.2-astra-medium` separated the three notations cleanly: cold `four_channel_wen` scored **`7/8` (`87.5%`, `6/6` defects, `0/6` FN, `8/8` stratum hits, `7/8` keywords)** vs `native_en_lean`'s **`6/8` (`75.0%`, `1/6` FN on `T1`, `4/8` keywords, `7/8` stratum hits)** and `pure_hanzi`'s **`6/8` (`75.0%`, `1/6` FN on `T1`, `1/2` FP on `T6`, `5/8` keywords, `7/8` stratum hits)**. Explicit `前[]` prevented `T1`'s missing-premise false negative on Codex.
2. **Measurable `Primer v1` gain on Codex (`-12.5%` error, `-30.3%` output tokens, `-31.0%` latency):** Supplying the 51-line [`PRIMER-V1-REFERENCE.md`](PRIMER-V1-REFERENCE.md) eliminated Codex's `T8` false positive (`7/8` → **`8/8`**), reduced output tokens from `965` → **`673`** (reasoning tokens `268` → **`17`**), and cut wall-clock latency from `29.0s` → **`20.0s`**.
3. **Zero-overblocking with `Primer v1` across both available model families:** Under `four_channel_wen + Primer v1`, both `gemini-4-neon-medium` and `gpt-6.2-astra-medium` achieved **`8/8` accuracy**, **`0/2` false positives** (`T6`, `T8`), and **`8/8` stratum hits**.

### Negative Findings & Limitations (Recorded Honestly)
1. **Cold-read false positive on `T8` without `Primer v1` (`gpt-6.2-astra-medium`):** Without `Primer v1`, `gpt-6.2-astra-medium` misclassified valid positive control `T8` (`val_obj : [S1]` + `[S2@V_eco]`) as `MISSING_PREMISE` on both `four_channel_wen` (`7/8`) and `native_en_lean` (`6/8`), showing that `val_obj` / `OpenAfterSwitch` contract conventions still benefit from explicit `Primer v1` onboarding.
2. **Model-dependent output/thinking token trade-off:** On `gemini-4-neon`, reading `four_channel_wen` consumed **more** output/thinking tokens (`+8.3%` to `+10.6%`: `4,435` medium / `2,939` low; `4,731` with Primer) than `native_en_lean` (`4,011` medium / `2,714` low) and `pure_hanzi` (`3,711` medium / `2,643` low). Conversely, on `gpt-6.2-astra-medium`, cold `four_channel_wen` consumed **fewer** output tokens (`965` vs `1,026`) and `Primer v1` reduced output tokens further to `673`.
3. **Modest BPE token compression on formula-heavy specs:** Because math symbols and Latin/Lean identifiers already dominate `T1–T8`, `four_channel_wen` reduces estimated BPE input tokens by only `7.0%` (`516` vs `555`), unlike prose-heavy comparisons.
4. **Remaining provider & human coverage gap (`2/3` local LLM families available):** `gemini-4-neon` and `gpt-6.2-astra` are measured (`11` runs total), while `claude` CLI remains unauthenticated (`loggedIn: false`, Rule 7 prohibits external API key fallback). Live human cold-read timing/error rates remain unmeasured until Ren or another human reader runs [`HUMAN-AB-BLIND-PROTOCOL.md`](HUMAN-AB-BLIND-PROTOCOL.md).
