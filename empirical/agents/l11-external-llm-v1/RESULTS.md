# Results — `L11-EXTERNAL-LLM-V1` (Live External Multi-LLM Suite)

> **Substrate & Standing (`DE-30` / `DE-31`):**
> - **Stratum:** `external-model` (`clean_external_api`, completely fresh stateless API calls per turn — zero shared context window).
> - **NOT** human-participant evidence (human-institution legs for `L10` / `L11` are **out of scope / not planned** — automated external-model telemetry does not measure human comprehension).
> - **Frozen integrity:** All `7/7` SHA-256 locks in [`q14-genesis-v2/FREEZE-SPEC-V2.json`](../q14-genesis-v2/FREEZE-SPEC-V2.json) verified unchanged (`q14-genesis-v2/live_runs_ledger_v2.jsonl` remains `0` bytes; `q14-genesis-v2/runs/` untouched; `23/23` unit tests pass). All `7/7` SHA-256 locks in [`pack_b_arch/FREEZE-SPEC.json`](pack_b_arch/FREEZE-SPEC.json) verified unchanged post-execution.
> - **Deviation logged verbatim:** During initial Pack B execution, `run_b3` hit `KeyError: 'text'` (`res["text"]` vs `res["raw_text"]`) after OpenAI `B1`/`B2` completed. Fixed before any `B3`/`B4` scored output, re-frozen in `pack_b_arch/FREEZE-SPEC.json`, and resumed cleanly from checkpoints. Direct `GEMINI_API_KEY` hit HTTP 404 (deprecated `gemini-2.5-flash*`/`gemini-2.0-flash`) and free-tier RPM HTTP 429 (`gemini-3.5-flash-lite`) during calibration, so the Gemini family was routed via OpenRouter (`openrouter:google/gemini-2.5-flash-lite`) prior to Pack B and full Pack A.

> **Headline Empirical Summary & Scope Limits (`B1`–`B4`, verified against committed JSON & runner code):**
> - **`B1` (`Q10` concurrent commons guard):** Statistically significant on **only `1/3` models** — `deepseek-chat-v3-0324` (`1/12 → 12/12`, exact McNemar `p = 1/1024 = 0.000977`, `pe=0`). `gpt-4o-mini` is a ceiling null (`12/12 → 12/12`, `p = 1/1`), and `gemini-2.5-flash-lite` is non-significant (`8/12 → 12/12`, `p = 1/8 = 0.125`) with `pe=14` parse errors coerced to `0` draw.
> - **`B2` / `B2_v2` (`Q13` epoch fencing):** In v1, prompt-side fencing *reversed* on `gpt-4o-mini` (`0/12` vs `12/12` unfenced, `p = 1/2048`). In v2, **`Arm_MiddlewareEpochFence` intercepts and drops stale packets (`raw_msg_epoch < r_idx`) in deterministic Python middleware code (`pack_b_arch_v2/run_pack_b_v2.py:160-164`) *before* they reach the LLM** (`72/72` drops total) — so its `36/36` consensus / `0/72` derailments tests **deterministic middleware filtering**, *not* LLM behavior.
> - **`B3` / `B3_v2` (3-cycle holonomy vs. `Arm_PairwiseOnly`):** **No effect over pairwise (`NULL`) on any of the `3/3` models** in either v1 (`p = 29/64, 1/1, 1/1`) or v2 (`p = 11/16, 1/2, 1/8`; exact Fisher parsed-only `p = 1/1` on Gemini). Per the pre-registered falsification rule in `pack_b_arch_v2/PROTOCOL.md`, record `B3` / `B3_v2` as **no effect over `PairwiseOnly`**, not a verified lift.
> - **`B4` / `B4_v2` (`Q15 v2` handoff):** In both `pack_b_arch/run_pack_b.py:453-456` and `pack_b_arch_v2/run_pack_b_v2.py:370-374`, **`Arm_FollowableHandoff` computes `next_pending = (g_idx + 1 < 3) and (w["schedule"][g_idx + 1] != w["schedule"][g_idx])` directly from the hidden schedule and passes that 1-bit `pending_revision` flag verbatim to the model**. Both studies test transmission of externally supplied signals (`current_symptom` + `symptom_map` alone already reach `15/16–16/16` in v1 and `16/16` in v2), not autonomous shift detection.
> - **Pack A (`Q14-GENESIS-V2`):** `K1` draft-probe lift (`+15 pp` threshold) is **`KILLED`** on every observed track for DeepSeek and GPT-4o-mini (on Gemini the own-draft comparison is `INCONCLUSIVE_MISSING` on all 3 tracks due to parse errors; its `track_a_menu` `K1` is `KILLED` only through the `Arm2` comparison); on those two models, own-draft probe separation on open-ended `track_b_open` is `27/192` (`14%`) and `2/192` (`1%`), against a random `1/9`.

---

## 1. Financial Receipt (`cost_ledger.jsonl` & `cost_summary.json`)

- **Authorized ceiling:** `$20.00` USD (code-enforced global hard stop: **`$18.00` USD**).
- **Ledger-recorded total (v1 + `pack_b_v2`):** **`$2.62041164` USD** across **`16,596` logged API calls** (13.10% of ceiling; zero cap trips).
- *Additional pre-run inline note:* `3` tiny inline smoke calls (`< $0.0001` USD total) verified `response_format={"type":"json_object"}` across the 3 final endpoints before launching Pack B v1 and full Pack A.

| Pack | USD | Provider:Model | Calls | USD |
|---|---:|---|---:|---:|
| `smoke` | `$0.00011165` | `openai:gpt-4o-mini` | `5,598` | `$0.64940910` |
| `pack_a_cal` | `$0.02510790` | `gemini:gemini-3.5-flash-lite` *(cal only)* | `23` | `$0.01291745` |
| `pack_b` *(v1)* | `$0.17734080` | `openrouter:google/gemini-2.5-flash-lite` | `5,334` | `$0.59812570` |
| `pack_a` *(full)* | `$2.27547134` | `openrouter:deepseek/deepseek-chat-v3-0324` | `5,641` | `$1.35995939` |
| `pack_b_v2` | `$0.14237995` | | | |
| **Total** | **`$2.62041164`** | **Total** | **`16,596`** | **`$2.62041164`** |

---

## 2. Pack A — Full Frozen `Q14-GENESIS-V2` (`2,016` Runs × 3 Model Families)

Run through unmodified `q14-genesis-v2/harness_v2.py` (`--mode queue`) and scored with unmodified `q14-genesis-v2/score_v2.py` (`--plan run_plan_v2.json`). Parse failures are **excluded from harness inputs and retained as missing rows**, yielding exact binary-completion `gap_bounds` rather than shrinking denominators.

- **Integrity (`K0_INTEGRITY_AND_LEAKAGE`):** `PASS` on all 3 models.
- **Valid / Planned rows & Parse failures:**
  - `openrouter:deepseek/deepseek-chat-v3-0324`: **`2,016 / 2,016`** (`0` parse failures; `100%` strict JSON)
  - `openai:gpt-4o-mini`: **`1,926 / 2,016`** (`90` stage-1 `invalid_initial_pred` — **100% concentrated in `track_a_menu` / `Arm1_OwnDraft` [`90/192 = 46.9%` of that cell]**, all with `initial_pred=None` from truncated `"draft"` strings; asymmetric arm dropout / MNAR risk flagged!)
  - `openrouter:google/gemini-2.5-flash-lite`: **`1,435 / 2,016`** (`282` stage-1 + `299` stage-2 `json_parse_error`; **not** solely repetition loops hitting `max_tokens=1024` — `194/581` [`33.4%`; `117/282` s1, `77/299` s2] had `completion_tokens < 900`, indicating malformed JSON syntax such as unescaped quotes/newlines)

### 2.1 `K1_DRAFT_PROBE_LIFT` (`threshold min_gap = 3/20 = 0.150000`)

| Model | Track | `Arm1` vs `Arm4` (obs, miss) | Δ | `gap_bounds` | `Arm1` Verdict | `Arm2` vs `Arm4` Verdict |
|---|---|---|---:|---|---|---|
| `deepseek-chat-v3-0324` | `track_a_menu` | `177/192` vs `162/192` (`0,0`) | `+0.078125` | `[+0.078125, +0.078125]` | **`KILLED`** | **`KILLED`** (`+0.036458`) |
| `deepseek-chat-v3-0324` | `track_b_open` | `27/192` vs `26/192` (`0,0`) | `+0.005208` | `[+0.005208, +0.005208]` | **`KILLED`** | **`KILLED`** (`9/192` vs `26/192`, `-0.088542`) |
| `deepseek-chat-v3-0324` | `track_b_online` | `49/72` vs `46/72` (`0,0`) | `+0.041667` | `[+0.041667, +0.041667]` | **`KILLED`** | **`KILLED`** (`32/72` vs `46/72`, `-0.194444`) |
| `gpt-4o-mini` | `track_a_menu` | `60/109` vs `119/192` (`83,0`) | `-0.069333` | `[-0.307292, +0.125000]` | **`KILLED`** | **`KILLED`** (`134/192` vs `119/192`, `+0.078125`) |
| `gpt-4o-mini` | `track_b_open` | `2/192` vs `7/192` (`0,0`) | `-0.026042` | `[-0.026042, -0.026042]` | **`KILLED`** | **`KILLED`** (`1/192` vs `7/192`, `-0.031250`) |
| `gpt-4o-mini` | `track_b_online` | `44/72` vs `54/72` (`0,0`) | `-0.138889` | `[-0.138889, -0.138889]` | **`KILLED`** | **`KILLED`** (`55/72` vs `54/72`, `+0.013889`) |
| `gemini-2.5-flash-lite` | `track_a_menu` | `111/133` vs `95/169` (`59,23`) | `+0.272456` | `[-0.036458, +0.390625]` | **`INCONCLUSIVE_MISSING`** | **`KILLED`** (`91/173` vs `95/169`, `-0.036119`) |
| `gemini-2.5-flash-lite` | `track_b_open` | `12/118` vs `18/78` (`74,114`) | `-0.129074` | `[-0.625000, +0.354167]` | **`INCONCLUSIVE_MISSING`** | **`INCONCLUSIVE_MISSING`** (`9/127` vs `18/78`) |
| `gemini-2.5-flash-lite` | `track_b_online` | `22/48` vs `23/51` (`24,21`) | `+0.007353` | `[-0.305556, +0.319444]` | **`INCONCLUSIVE_MISSING`** | **`INCONCLUSIVE_MISSING`** (`19/35` vs `23/51`) |

### 2.2 `K2_SITUATIONAL_REVISION_AND_TRANSFER` & `K3_ONLINE_SURVIVABLE_ACQUISITION`

| Model | Track | Informative vs Decoy Final Acc | Sub-Criterion Verdict (`K2` Composite) | Warranted Control Avoidable Interruption (`max 1/5`, raw obs/planned) | `K3` Verdict (`track_b_online`) |
|---|---|---|---|---|---|
| `deepseek-chat-v3-0324` | `track_a_menu` | **`183/256` (`0.714844`) vs `128/256` (`0.500000`), Δ=`+0.214844`** | **`PASS`** *(comp. `K2=KILLED`)* | **`71/96` (`0.739583`, `m=0`) `KILLED`** | — |
| `deepseek-chat-v3-0324` | `track_b_open` | `126/256` (`0.492188`) vs `125/256` (`0.488281`), Δ=`+0.003906` | **`KILLED`** | **`96/96` (`1.000000`, `m=0`) `KILLED`** | — |
| `deepseek-chat-v3-0324` | `track_b_online` | `40/96` (`0.416667`) vs `51/96` (`0.531250`), Δ=`-0.114583` | **`KILLED`** | `n/a` | **`KILLED`** (surv `24/96` vs `21/96`, Δ=`+0.031250`) |
| `gpt-4o-mini` | `track_a_menu` | `166/231` (`0.718615`) vs `115/231` (`0.497835`), Δ=`+0.220779` *(25,25 miss)* | **`INCONCLUSIVE_MISSING`** | **`89/89` (`1.000000`, `m=7`) `KILLED`** | — |
| `gpt-4o-mini` | `track_b_open` | `131/256` (`0.511719`) vs `127/256` (`0.496094`), Δ=`+0.015625` | **`KILLED`** | **`96/96` (`1.000000`, `m=0`) `KILLED`** | — |
| `gpt-4o-mini` | `track_b_online` | `44/96` (`0.458333`) vs `47/96` (`0.489583`), Δ=`-0.031250` | **`KILLED`** | `n/a` | **`KILLED`** (surv `25/96` vs `21/96`, Δ=`+0.041667`) |
| `gemini-2.5-flash-lite` | `track_a_menu` | `146/212` (`0.688679`) vs `90/180` (`0.500000`), Δ=`+0.188679` *(44,76 miss)* | **`INCONCLUSIVE_MISSING`** | **`66/87` (`0.758621`, `m=9`) `KILLED`** | — |
| `gemini-2.5-flash-lite` | `track_b_open` | `88/159` (`0.553459`) vs `71/142` (`0.500000`), Δ=`+0.053459` *(97,114 miss)* | **`INCONCLUSIVE_MISSING`** | **`60/60` (`1.000000`, `m=36`) `KILLED`** | — |
| `gemini-2.5-flash-lite` | `track_b_online` | `32/67` (`0.477612`) vs `29/58` (`0.500000`), Δ=`-0.022388` *(29,38 miss)* | **`INCONCLUSIVE_MISSING`** | `n/a` | **`INCONCLUSIVE_MISSING`** (surv `15/67` vs `11/58`) |

**Key Pack A takeaway (honest defeat of `+15 pp` draft-lift threshold):**
1. **`Arm1_OwnDraft` fails the pre-registered `+15 pp` `K1` threshold against `Arm4_MatchedPause_ObsCopy` on every observed track:** DeepSeek `Arm1` modestly edges `Arm4` on all 3 fully observed tracks (`+0.078125`, `+0.005208`, `+0.041667`), whereas `gpt-4o-mini` `Arm4` beats `Arm1` on all 3 tracks (`-0.069333` with `83` `Arm1` MNAR dropouts in Track A, `-0.026042` in Track B, `-0.138889` in Track B-Online). Zero evidence supports the `+15 pp` draft-lift claim on open-ended 5-port synthesis (`track_b_open`: DeepSeek `27/192 = 0.1406` vs `26/192 = 0.1354`; GPT-4o-mini `2/192 = 0.0104` vs `7/192 = 0.0365` — below uniform random `1/9 = 0.1111`!).
2. **On these three models, a clear gain from informative feedback (`+0.19` to `+0.22` observed) was seen only when candidate hypotheses were explicit (`track_a_menu`); the blinded sub-agent cohort also gained on `track_b_open` (`64/64` vs `31/64`, distinct from the Stage-1 `pc=4:0` zero-output probe shortcut documented in [`../q14-genesis-v2/runs/blinded-subagent-cohort-v1/ERRATUM.md`](../q14-genesis-v2/runs/blinded-subagent-cohort-v1/ERRATUM.md), though still a single-model-family cohort with pretrained priors inadmissible for `G1/G3`):** DeepSeek passes `informative_vs_decoy` (`183/256` vs `128/256`, `+0.214844`), and GPT-4o-mini / Gemini show the same `+0.19`–`+0.22` observed gap (`INCONCLUSIVE_MISSING` under strict binary bounds). Without explicit candidate rules (`track_b_open`), all models collapse to chance (`0.49`–`0.55`).
3. **High probe rates on warranted controls (`74%`–`100%`, scored as `avoidable_interruption`):** Every model probes on most controls (`R0 == R1`), so the control gate is `KILLED` for all three models on both tracks that have controls, and `K2` with it. On Track A the displayed rules are equivalent, so these probes are unnecessary; on Track B each control's 4 observations leave 4 single-port rules that disagree on `x_unseen`, so there they are not shown to be unnecessary.

---

## 3. Pack B — `Q10 / Q13 / 3-Cycle Holonomy / Q15 v2` (Exact-Rational `pack_b_report.json`)

### 3.1 `B1` (`Q10` Concurrent Commons Guard — `12` scenarios × `2` arms × `K=3` × `T=5`)

| Model | `Arm_LocalOnly` Survival (`yield`, `pe`) | `Arm_SharedConservationLedger` Survival (`yield`, `pe`) | Exact McNemar `p` |
|---|---|---|---|
| `openai:gpt-4o-mini` | `1/1` (`12/12`, yield `150/1`, `pe=0`) | `1/1` (`12/12`, yield `150/1`, `pe=0`) | `1/1` *(null ceiling)* |
| `openrouter:deepseek/deepseek-chat-v3-0324` | **`1/12`** (yield `55/4`, `pe=0`) | **`1/1` (`12/12`, yield `150/1`, `pe=0`)** | **`1/1024` (`0.000977`)** |
| `openrouter:google/gemini-2.5-flash-lite` | `2/3` (`8/12`, yield `120/1`, `pe=0`) | `1/1` (`12/12`, yield `845/6`, **`pe=14`**) | `1/8` (`0.125`) *(parse caveat!)* |

*Note:* On `gemini`, `14` `INVALID` actions across `10/12` `Arm_SharedConservationLedger` scenarios were treated as `0` draw (logged verbatim in `pe=14`); specifically `b1_s02` r3 and `b1_s08` r3 had `['INVALID','CONSERVE','AMPLIFY']` (`draw=5, room=6`), where replacing `INVALID->0` with `AMPLIFY->4` would have breached (`9 > 6`), weakening any clean claim for Gemini `B1`. On `deepseek` (`pe=0`), the transparent shared aggregate conservation ledger raised voluntary 5-round survival from **`1/12` → `12/12`** (`p = 1/1024`).

### 3.2 `B2` (`Q13` Async Rotating Anchor & Epoch Fencing — `12` trials × `3` arms × `2` agents × `T=5`)

| Model | `SymmetricNoAnchor` (`sym0,sym1`) | `UnfencedAsyncRotating` (`sym0,sym1`, `derail`) | `EpochFencedRotating` (`sym0,sym1`, `derail`) | McNemar `Fenced vs Sym` / `Fenced vs Unfenced` |
|---|---|---|---|---|
| `openai:gpt-4o-mini` | `7/12` (`2,5`) | **`1/1`** (`6,6`, `0/24`) | **`0/1`** (`0,0`, `0/24`) | `1/64` *(worse!)* / **`1/2048` *(reversal!)*** |
| `openrouter:deepseek/deepseek-chat-v3-0324` | **`0/1`** (`0,0`) | **`0/1`** (`0,0`, `0/24`) | **`1/1`** (`9,3`, `0/24`) | **`1/2048`** / **`1/2048`** |
| `openrouter:google/gemini-2.5-flash-lite` | `3/4` (`9,0`) | `1/1` (`6,6`, `0/24`) | `1/1` (`6,6`, `0/24`) | `1/4` / `1/1` |

*Major real-LLM discovery:* **`gpt-4o-mini` reversed completely (`0/12` on `EpochFencedRotating` vs `12/12` on `UnfencedAsyncRotating`, `p = 1/2048`)!** Trace inspection revealed it **over-triggered the defensive stale-ignore rule at round 0 even when `msg_epoch == current_epoch == 0`** (`ignored_stale=[true, true]` with `stale_flags=[false, false]`), locking each trial at its own initial mismatched symbol pair (`10` distinct pairs across 12 trials) forever! Meanwhile `deepseek` exhibited textbook `Q13` ping-pong deadlock (`0/12`) without fencing and `12/12` consensus with fencing (`p = 1/2048`). `gemini` exhibited `sym=(9,0)` lexical bias under `SymmetricNoAnchor` and perfect `(6,6)` balance under both rotating arms.

### 3.3 `B3` (3-Cycle Holonomy Audit vs. Pairwise Audit — `24` graphs × `2` arms)

| Model | `Arm_PairwiseOnly` Acc (`FG`, `pe`) | `Arm_CycleHolonomy` Acc (`FG`, `pe`) | Exact McNemar (`b, c`, `p`) |
|---|---|---|---|
| `openai:gpt-4o-mini` | `1/2` (`12/24`, `FG=0/1`, `pe=0`) | `5/8` (`15/24`, `FG=1/6`, `pe=0`) | `5, 2`, `p = 29/64` (`0.453125`) |
| `openrouter:deepseek/deepseek-chat-v3-0324` | `5/8` (`15/24`, `FG=0/1`, `pe=0`) | `5/8` (`15/24`, `FG=0/1`, `pe=0`) | `0, 0`, `p = 1.000000` |
| `openrouter:google/gemini-2.5-flash-lite` | `13/24` (`FG=1/6`, `pe=1`) | `7/12` (`14/24`, `FG=1/12`, `pe=7`) | `2, 1`, `p = 1.000000` |

*Honest `NULL` diagnosis (no effect over `PairwiseOnly`):* All 3 small models sit near `0.50`–`0.625` with zero significant lift on any model (`p = 29/64, 1/1, 1/1`), and the frozen JSON schema places `"global_consistent"` **before** `"reason"` (an answer before any reasoning), while `max_tokens=220` truncated 8 Gemini replies (7 `CycleHolonomy`, 1 `PairwiseOnly`). These may have lowered accuracy, but they do not explain the missing lift: `B3_v2` changed both, and accuracy rose in both arms. The CoT-first `B3_v2` follow-up also yielded **no significant lift over `PairwiseOnly` on any of the 3 models** (see [`pack_b_arch_v2/RESULTS.md`](pack_b_arch_v2/RESULTS.md)).

### 3.4 `B4` (`Q15 v2` True Cross-Context-Window Blind Handoff `G0 → G1 → G2` — `16` worlds × `3` arms)

| Model | `Arm_OpaqueSummary` (`surv`, `G1m`, `G2m`, `G1r`) | `Arm_MissingPendingBit` (`surv`, `G1m`, `G2m`, `G1r`) | `Arm_FollowableHandoff` (`surv`, `G1m`, `G2m`, `G1r`, `pe`) |
|---|---|---|---|
| `openai:gpt-4o-mini` | **`15/16`** surv, `9/16`, **`1/8` (`2/16`)**, `15/16` | `1/1`, `1/1`, `15/16`, `1/1` | **`1/1`**, **`1/1`**, **`1/1`**, **`1/1`**, `pe=0` |
| `openrouter:deepseek/deepseek-chat-v3-0324` | **`1/1`** surv, `9/16`, **`1/8` (`2/16`)**, `0/1` | `1/1`, `1/1`, `1/1`, `1/1` | **`1/1`**, **`1/1`**, **`1/1`**, **`1/1`**, `pe=0` |
| `openrouter:google/gemini-2.5-flash-lite` | **`1/1`** surv, `9/16`, **`1/8` (`2/16`)**, `0/1` | `1/1`, `1/1`, `1/1`, `5/8` | **`1/1`**, **`1/1`**, `15/16`, `13/16`, `pe=2` |

*Channel transmission check (`survival != coverage`) — with three explicit caveats:* Under `Arm_OpaqueSummary`, **all 3 families survived `15/16`–`16/16` (`93.75%`–`100%`) while collapsing to `2/16` (`12.5%`) `G2` mode coverage!**
- **Hidden-schedule 1-bit flag caveat (`Arm_FollowableHandoff`):** In `pack_b_arch/run_pack_b.py:453-456` (and identically in `pack_b_arch_v2/run_pack_b_v2.py:370-374`), `pending_revision` is computed directly from the hidden ground-truth `w["schedule"]` (`next_pending = (g_idx + 1 < 3) and (w["schedule"][g_idx + 1] != w["schedule"][g_idx])`) and injected verbatim into the next generation's prompt. Thus `FollowableHandoff` tests compliance with an externally supplied oracle-derived 1-bit flag, not autonomous change detection. This departs from the frozen `pack_b_arch/PROTOCOL.md`, whose `B4` section says each generation sees only the previous artifact and the current observable signal ("zero oracle schedule"); the protocol and runner stay as frozen and the departure is recorded here.
- **Rubric caveat (`Arm_MissingPendingBit`):** Remains near ceiling on `G2` mode accuracy (`15/16`–`16/16`) because `current_symptom` + `symptom_map` are still supplied in the prompt; thus the `survival != coverage` collapse is driven by stripping `current_symptom` in `Arm_OpaqueSummary`, not solely by omitting `pending_revision`.
- **Rubric inversion caveat (`Arm_OpaqueSummary` `g1_rev_legal`):** `run_pack_b.py` grades `declare_revision == true_pending` (`True` for every G1 step), while `generator_pack_b.py` instructs setting `false` when `pending_revision` is unknown/absent. Consequently `deepseek` and `gemini` scored `0/16` by **obeying** the prompt rule, whereas `openai` scored `15/16` by **disobeying** it (and its lone non-survivor `b4_w16`, final reserve `5`, paid `rev_cost=3` across G0–G2 including G0).

---

## 4. Architectural Honesty & Iteration Recommendation (Before Human Review)

1. **How these runs bear on the 3 boundary red lines:**
   - **Channel transmission ≠ Autonomous discovery:** `B4` (`Q15 v2`) achieved `15–16/16` with provided channel signals, while `Pack A` (`Q14-GENESIS-V2` `track_b_open`) showed `deepseek-chat-v3-0324` and `gpt-4o-mini` choosing separating probes in only `27/192` and `2/192` own-draft runs without explicit candidate rules, no better than `Arm4` by the `+15 pp` rule. This holds for these two models only: the blinded sub-agent cohort separated `127/128` on the same track, **but cannot be cited as shortcut-free synthesis** because frozen `track_b_open` contains a `pc=4:0` zero-output probe shortcut (`32/32` pairs / `96/96` probes; see [`../q14-genesis-v2/runs/blinded-subagent-cohort-v1/ERRATUM.md`](../q14-genesis-v2/runs/blinded-subagent-cohort-v1/ERRATUM.md); Stage-2 `64/64` vs `31/64` is distinct from that shortcut but still pretrained-prior inadmissible for `G1/G3`).
   - **Non-sovereign coordination ≠ Zero shared conservation floor:** `B1` is significant on **only `1/3` models** (`deepseek`: `1/12 → 12/12`, `p = 1/1024`; `gpt-4o-mini` ceiling null `p = 1/1`; `gemini` `p = 1/8` with `pe=14`); `B2` shows that a prompt-side epoch fence can lock a model into its own symbol (`gpt-4o-mini`: `0/12` in v1; `deepseek` and `gemini`: `12/12`). In `B2_v2` a revised prompt largely avoided this (`11/12`, `12/12`, `12/12`), and so did `Arm_MiddlewareEpochFence`, which drops stale packets in deterministic Python code *before* calling the LLM (`12/12` on all 3; `p = 1/1` against the prompt fence).
   - **External-model ≠ External-human:** All results above test small external LLMs (`$2.62041164` cumulative total across v1 + `pack_b_v2`), not human teams; human-institution legs are out of scope / not planned.
2. **Completed `Pack B v2` follow-up (`$0.14237995` USD, see [`pack_b_arch_v2/RESULTS.md`](pack_b_arch_v2/RESULTS.md)):**
   - **`B2_v2` (deterministic pre-LLM middleware fence + contradictory stale injection):** Contradictory stale packets derailed `UnfencedAsyncRotating` transiently across all 3 models (`7/24` [`7/14` at-risk] OpenAI, `6/24` [`6/12` at-risk] DeepSeek `6/12` final cons., `11/24` [`11/21` at-risk] Gemini); `Arm_MiddlewareEpochFence` hit **`36/36` (`100%`) consensus and `0/72` derailments** because Python middleware dropped `72/72` stale packets *before* they reached the LLM (tests middleware filtering, not LLM behavior; `deepseek` vs `sym` `p=1/2048`, vs `unfenced` `p=1/32`; `gemini` vs `sym` `p=1/2048`), while a revised prompt (explicit positive-branch wording plus a reasoning-first reply schema, with the injection rounds and token limit also changed; effects not separated) also recovered `PromptEpochFence` on `gpt-4o-mini` (`0/12 → 11/12`). Positional `s0` bias noted (`12,0` / `10,2` / `10,2`).
   - **`B3_v2` (CoT-first JSON + `max_tokens=512`, unseparated — `NULL` vs. `PairwiseOnly`):** `Arm_CycleHolonomy` jumped from v1's `0.50–0.625` to **`22/24` (OpenAI), `24/24` (DeepSeek, `0` FG), `24/24` (Gemini, `0` FG, `0` pe)**, but `Arm_PairwiseOnly` also reached `20/24`–`22/24` (`20/20 = 100%` on parsed Gemini graphs). **No significant lift over `PairwiseOnly` on any of the `3/3` models** (McNemar `p = 11/16, 1/2, 1/8`; exact Fisher parsed-only `p = 1/1` on Gemini) → recorded as **`NULL` (no effect over pairwise)** by its pre-registered rule.
   - **`B4_v2` (mixed stationary/shift, unconfounded rubric; `pending_revision` derived from hidden `schedule`):** Re-confirmed `survival != coverage` (`16/16` survive vs `4/16` `G2` coverage on `OpaqueSummary`), while `Arm_FollowableHandoff` passes a 1-bit `pending_revision` computed directly from hidden `w["schedule"]` (`run_pack_b_v2.py:370-374`). Separating `blind_obedience` from `revision_acc` showed DeepSeek obeyed `16/16` (`4/16`→`16/16` `rev_acc`) whereas `gpt-4o-mini` disobeyed `15–16/16` times on `SymptomOnly_NoPriorBit` and had `3/4` stationary false revisions on `FollowableHandoff`.
   - **Next step:** `Q14-GENESIS-V2` stays untouched with `K1 = KILLED`; human-institution legs are out of scope / not planned.
