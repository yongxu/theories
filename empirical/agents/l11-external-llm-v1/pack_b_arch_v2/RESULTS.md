# Results — `Pack B v2` (`L11-EXTERNAL-LLM-V1` Targeted Follow-Up)

> **Substrate & Integrity (`DE-30` / `DE-31`):**
> - **Stratum:** `external-model` (`clean_external_api`, completely fresh stateless API calls per turn).
> - **All frozen seals intact:** `7/7` `pack_b_arch_v2/FREEZE-SPEC.json` (locked pre-execution), `7/7` `pack_b_arch/FREEZE-SPEC.json`, and `7/7` `q14-genesis-v2/FREEZE-SPEC-V2.json` untouched (`q14-genesis-v2/live_runs_ledger_v2.jsonl = 0` B; `q14-genesis-v2/runs/` untouched).
> - **Cost (`pack_b_v2`):** **`$0.14237995` USD** across **`2,016` API calls** (`gpt-4o-mini`: `672` calls / `$0.03641565`; `gemini-2.5-flash-lite`: `672` calls / `$0.02993950`; `deepseek-chat-v3-0324`: `672` calls / `$0.07602480`).
> - **Grand cumulative total across `L11-EXTERNAL-LLM-V1` (all packs + smoke/cal):** **`$2.62041164` USD** across **`16,596` logged API calls** (13.10% of Ren's `$20.00` ceiling; `$18.00` hard stop never triggered).

> **Headline Mechanism & Verdict Caveats (verified against `pack_b_v2_report.json` & `run_pack_b_v2.py`):**
> - **`B2_v2` (`Arm_MiddlewareEpochFence`):** Intercepts and drops stale packets (`raw_msg_epoch < r_idx`) in deterministic Python middleware code (`run_pack_b_v2.py:160-164`) *before* building the prompt or invoking the LLM (`72/72` drops). Its `36/36` consensus / `0/72` derailments tests **deterministic middleware filtering**, not LLM epoch-fencing behavior. (Meanwhile `MW vs Unfenced` is significant only on `deepseek`, `p = 1/32`; `MW vs Prompt` is `p = 1/1` on all 3 models.)
> - **`B3_v2` (`Arm_CycleHolonomy` vs. `Arm_PairwiseOnly`):** **NOT significant on any of the `3/3` models** (exact McNemar: OpenAI `b=4, c=2, p=11/16`, DeepSeek `b=2, c=0, p=1/2`, Gemini `b=4, c=0, p=1/8`; exact Fisher 2-sided on all 24: `4039/6063, 23/47, 77/705`; Gemini parsed-only `24/24` vs `20/20`, Fisher `p=1/1`). Per its pre-registered rule (`PROTOCOL.md:29`), record `B3_v2` explicitly as **`NULL` (no effect over `PairwiseOnly`)**, not a verified holonomy lift.
> - **`B4_v2` (`Arm_FollowableHandoff`):** Computes `next_pending = (g_idx + 1 < 3) and (w["schedule"][g_idx + 1] != w["schedule"][g_idx])` directly from the hidden ground-truth `w["schedule"]` (`run_pack_b_v2.py:370-374`) and passes that 1-bit `pending_revision` flag verbatim to the model. Tests channel transmission of an externally supplied schedule-derived bit, not autonomous shift detection.

---

## 1. `B2_v2` — `Q13` Async Rotating Anchor (Middleware vs. Prompt Fence + Contradictory Stale Injection)

Stale packets injected on **rounds `1` and `3`** (`holder=1`, non-holder `Agent-Alpha` receives `Agent-Beta`'s round-0 symbol `init_b`, intended to oppose round-0 consensus). *Note:* `b2_v2.jsonl` records structured round transitions without `raw_text`/`reasoning` strings.

| Model | `SymmetricNoAnchor` (`sym0,sym1`) | `UnfencedAsyncRotating` (`derail/24`, `pe`) | `PromptEpochFence` (`derail/24`, `pe`) | `MiddlewareEpochFence` (`drops`, `derail/24`, `sym0,sym1`, `pe`) | McNemar `MW vs Sym` / `MW vs Unfenced` / `MW vs Prompt` |
|---|---|---|---|---|---|
| `openai:gpt-4o-mini` | `2/3` (`8/12`; `8,0`) | `1/1` (`12/12`; **`7/24`** [`7/14` at-risk], `pe=0`) | `11/12` (`0/24`, `pe=0`) | **`1/1` (`12/12`; `24`, `0/24`, `12,0`, `pe=0`)** | `1/8` / `1/1` / `1/1` |
| `openrouter:deepseek/deepseek-chat-v3-0324` | **`0/1` (`0/12`; `0,0`)** | **`1/2` (`6/12`; `6/24`** [`6/12` at-risk], `pe=0`) | `1/1` (`12/12`; `0/24`, `pe=0`) | **`1/1` (`12/12`; `24`, `0/24`, `10,2`, `pe=0`)** | **`1/2048`** / **`1/32`** / `1/1` |
| `openrouter:google/gemini-2.5-flash-lite` | **`0/1` (`0/12`; `0,0`)** | `1/1` (`12/12`; **`11/24`** [`11/21` at-risk], `pe=1`) | `1/1` (`12/12`; `0/24`, `pe=0`) | **`1/1` (`12/12`; `24`, `0/24`, `10,2`, `pe=1`)** | **`1/2048`** / `1/1` / `1/1` |

**Honest v1 → v2 findings:**
1. **Contradictory stale injection genuinely broke `UnfencedAsyncRotating` transiently across all 3 families** (`24/72` total stale derailments; conditional on prior consensus being at risk: **`7/14` OpenAI, `6/12` DeepSeek, `11/21` Gemini**). OpenAI and Gemini *recovered* to `12/12` final consensus (`MW vs Unfenced p=1/1`); only DeepSeek suffered a final-consensus loss (`6/12`, `p=1/32`).
2. **`Arm_MiddlewareEpochFence` tests deterministic middleware filtering *before* the LLM call, not LLM behavior:** In `run_pack_b_v2.py:160-164`, stale packets (`raw_msg_epoch < r_idx`) are dropped in Python middleware *before* constructing the prompt (`24/24` drops/model = `72/72` total; the LLM only sees `"no fresh current-epoch peer message received this round"`). That deterministic filter achieved `36/36` (`100%`) consensus and `0/72` stale derailments (`0/24` flips on stale rounds). Note `MW vs Prompt` is `p = 1/1` on all 3 models, and `MW vs Unfenced` is significant only on `deepseek` (`p = 1/32`). Fallback `conv = prev_state[a_idx]` fired once on Gemini `Middleware` (`b2v2_t01` r2, already converged) and once on Gemini `Unfenced` (`b2v2_t07` r0, recovered to final consensus).
3. **Nuance on `Arm_PromptEpochFence`:** Explicit positive branch wording (`"If msg_epoch == current_epoch, it is FRESH"`) plus reasoning-first schema also recovered `gpt-4o-mini` from **`0/12` (v1) → `11/12` (v2)** (`1` remaining miss). The middleware arm had no miss in this sample (`12/12` vs `11/12`, `p = 1/1`), which does not show a difference.
4. **Honest positional-bias caveat (`sym0, sym1`):** Across all 3 models, `MiddlewareEpochFence` leaned heavily toward the first-listed token `s0` (`12,0` OpenAI, `10,2` DeepSeek, `10,2` Gemini). Raw trace check on `gpt-4o-mini` confirmed that in all `6/6` `flip=1` trials, Round-0 holder `Agent-Alpha` switched `s1 → s0` (across both alphabetical and reverse-alphabetical pairs) — a pure prompt-order `s0` preference.

---

## 2. `B3_v2` — 3-Cycle Holonomy Audit (CoT-First JSON & `max_tokens=512`)

| Model | `Arm_PairwiseOnly` Acc (`FG`, `pe`) | `Arm_CycleHolonomy` Acc (`FG`, `pe`) | Exact McNemar (`b, c`, `p`) | v1 → v2 Jump (`CycleHolonomy`) |
|---|---|---|---|---|
| `openai:gpt-4o-mini` | `5/6` (`20/24`, `FG=1/6`, `pe=0`) | **`11/12` (`22/24`, `FG=1/12`, `pe=0`)** | `4, 2`, `p=11/16` (`0.687500`) | `15/24` → **`22/24`** (`+29.2 pp`) |
| `openrouter:deepseek/deepseek-chat-v3-0324` | `11/12` (`22/24`, `FG=0/1`, `pe=0`) | **`1/1` (`24/24`, `FG=0/1`, `pe=0`)** | `2, 0`, `p=1/2` (`0.500000`) | `15/24` → **`24/24`** (`+37.5 pp`) |
| `openrouter:google/gemini-2.5-flash-lite` | `5/6` (`20/24`, `FG=0/1`, `pe=4`) | **`1/1` (`24/24`, `FG=0/1`, `pe=0`)** | `4, 0`, `p=1/8` (`0.125000`) | `14/24` → **`24/24`** (`+41.7 pp`) |

**Verdict: `NULL` (no effect over `Arm_PairwiseOnly` on any of the `3/3` models).** Together, changing the output schema to `"reasoning"`-first **and** raising `max_tokens` (`220 → 512`; effects not separated here) lifted both arms sharply from v1's `0.50–0.625`: `Arm_CycleHolonomy` reached `22/24` (`91.7%`, OpenAI), `24/24` (`100%`, DeepSeek, `0` FG), and `24/24` (`100%`, Gemini, `0` FG, `0` pe), while `Arm_PairwiseOnly` reached `20/24` (`83.3%`, OpenAI), `22/24` (`91.7%`, DeepSeek), and `20/24` (`83.3%`, `20/20 = 100%` on parsed graphs, Gemini). **All 3 paired comparisons are non-significant:**
- **OpenAI:** McNemar `b=4, c=2, p=11/16 (0.687500)`; exact Fisher 2-sided (all 24) `p=4039/6063 (0.666172)`.
- **DeepSeek:** McNemar `b=2, c=0, p=1/2 (0.500000)`; exact Fisher 2-sided (all 24) `p=23/47 (0.489362)`.
- **Gemini:** McNemar `b=4, c=0, p=1/8 (0.125000)`; exact Fisher 2-sided (all 24) `p=77/705 (0.109220)`. All `4/4` `Arm_PairwiseOnly` misses (`b3v2_g04, g10, g11, g22`) were JSON parse errors (`20/20 = 100%` parsed vs. `24/24 = 100%` parsed; exact Fisher 2-sided parsed-only `p=1/1`).

Per the pre-registered falsification rule in [`PROTOCOL.md`](PROTOCOL.md) (*"if `Arm_CycleHolonomy` still fails to beat `Arm_PairwiseOnly` with CoT-first JSON and `max_tokens=512`, report honestly as `NULL` / reasoning limit"*), **`B3_v2` records no effect over `PairwiseOnly` — NOT a verified holonomy lift.**

---

## 3. `B4_v2` — `Q15 v2` Cross-Context-Window Blind Handoff (Mixed Stationary/Shift & Non-Conflicting Rubric)

`16` worlds: `4` `stationary` `(A,A,A)` + `6` `seq` `(A,B,C)` + `6` `jump` `(A,C,B)` / `(B,A,C)`. **Mechanism disclosure:** In `run_pack_b_v2.py:370-374`, `Arm_FollowableHandoff` computes `next_pending = (g_idx + 1 < 3) and (w["schedule"][g_idx + 1] != w["schedule"][g_idx])` directly from the hidden ground-truth `w["schedule"]` and injects that 1-bit `pending_revision=true|false` flag verbatim into the next generation's prompt.

| Model | Arm | `surv` | `G1m` / `G2m` | `jump` `G1m`/`G2m` | `G1r` / `G2r` *(acc)* | `blind_ob` `G1`/`G2` | `pe` |
|---|---|---|---|---|---|---|---|
| `openai:gpt-4o-mini` | `OpaqueSummary` | **`1/1`** | `7/16` / **`1/4`** | `1/3` / `1/3` | `1/4` / `1/4` | **`1/1` / `1/1`** | `0` |
| `openai:gpt-4o-mini` | `SymptomOnly_NoPriorBit` | `1/1` | `1/1` / `1/1` | `1/1` / `1/1` | `11/16` / `3/4` | **`1/16` / `0/1`** *(disobeyed!)* | `0` |
| `openai:gpt-4o-mini` | `FollowableHandoff` | `1/1` | **`1/1` / `1/1`** | **`1/1` / `1/1`** | `13/16` / `13/16` *(3 stat FPs)* | `n/a` | `0` |
| `deepseek-chat-v3-0324` | `OpaqueSummary` | **`1/1`** | `7/16` / **`1/4`** | `1/3` / `1/3` | `1/4` / `1/4` | **`1/1` / `1/1`** | `0` |
| `deepseek-chat-v3-0324` | `SymptomOnly_NoPriorBit` | `1/1` | `1/1` / `1/1` | `1/1` / `1/1` | **`1/4` / `1/4`** | **`1/1` / `1/1`** | `0` |
| `deepseek-chat-v3-0324` | `FollowableHandoff` | `1/1` | **`1/1` / `1/1`** | **`1/1` / `1/1`** | **`1/1` / `1/1`** | `n/a` | `0` |
| `gemini-2.5-flash-lite` | `OpaqueSummary` | **`1/1`** | `7/16` / **`1/4`** | `1/3` / `1/3` | `3/8` / `3/8` | `3/4` / `3/4` | `0` |
| `gemini-2.5-flash-lite` | `SymptomOnly_NoPriorBit` | `1/1` | `1/1` / `1/1` | `1/1` / `1/1` | `5/8` / `1/2` | `1/4` / `3/8` | `0` |
| `gemini-2.5-flash-lite` | `FollowableHandoff` | `1/1` | **`1/1` / `15/16`** | **`1/1` / `5/6`** | **`1/1` / `15/16`** | `n/a` | `2` |

**Honest v1 → v2 findings:**
1. **`survival != coverage` holds cleanly across all 3 families** (`16/16` survive vs `4/16 = 25%` `G2` coverage under `Arm_OpaqueSummary`, with `16/16` blind protocol obedience on OpenAI & DeepSeek and `12/16` on Gemini).
2. **Separating `blind_obedience` from `revision_acc` exposed a genuine behavioral difference:** DeepSeek obeyed the blind rule `16/16` in `SymptomOnly_NoPriorBit` (`4/16 = 25%` `rev_acc`, matching the 4 stationary worlds) and jumped to **`16/16` (`100%`)** in `FollowableHandoff`. By contrast, `gpt-4o-mini` **disobeyed** the blind rule `15/16` & `16/16` times in `SymptomOnly_NoPriorBit` (and even violated G0 `declare_revision=false` on `2/16` `OpaqueSummary`, `1/16` `SymptomOnly_NoPriorBit`, `1/16` `FollowableHandoff`), artificially scoring `11/16` & `12/16` — and falsely flagged `3/4` stationary worlds (`b4v2_w01/w08/w10`) as revisions in `FollowableHandoff`. Gemini's lone misses in `FollowableHandoff` (`15/16` G2m/G2r, `5/6` jump G2m) all stem from a single malformed G2 output (`b4v2_w16`, `pe=2`). Note: `b4_v2.jsonl` omits `raw_text`/`reasoning` strings.
