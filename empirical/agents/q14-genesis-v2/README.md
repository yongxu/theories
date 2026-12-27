# Q14-GENESIS-V2

Arm-blind, exact-rational successor to [`q14-q15-genesis-followability-v1`](../q14-q15-genesis-followability-v1/ERRATUM.md) (prior unqualified "zero-leakage" claim **retracted** for `track_b_open` — see erratum banner below).

> **Erratum (2026-12-27 — [`runs/blinded-subagent-cohort-v1/ERRATUM.md`](runs/blinded-subagent-cohort-v1/ERRATUM.md)):** Direct inspection of frozen [`generator_v2.py`](generator_v2.py) and [`audit_zero_leakage_v2.py`](audit_zero_leakage_v2.py) retracts the unqualified `"Zero-leakage"` headline for `track_b_open`: (1) all `32/32` twin pairs expose a deterministic `pc=4:0` zero-output probe shortcut (`96/96` eligible probes separate without reading any output bit), and (2) all `8/8` controls carry an unchecked structural cue (both all-`0` and all-`1` rows, uniform `2:2` column balance vs `0/32` twin pairs). All `7/7` `FREEZE-SPEC-V2.json` files remain byte-unchanged; Stage-1 `127/128` cannot be cited as shortcut-free synthesis. (Stage-2 `64/64` vs `31/64` compares identical `initial_obs` input matrices and is distinct from the Stage-1 shortcut, but remains single-model-family with pretrained priors inadmissible for `G1/G3`.)

**Status:** Gate 0 frozen. This folder's own live ledger is `PENDING_LIVE_RUNS` — `live_runs_ledger_v2.jsonl` is strictly **0 bytes** (`e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`). Later runs of this suite are kept in separate ledgers; see the honesty note at the end.

## Fixes Over v1 (`ERRATUM.md`)

| v1 Failure (`ERRATUM.md`) | v2 Fix |
|---|---|
| `task_id` suffixes `_b0`/`_b1` leaked true rule branch | Opaque IDs only (`p001..p076`, `c001..c016`, hashed `world_uid`); zero branch markers in prompts or IDs |
| `unlabelled_residue_mark` / `parity_band` and `R0(probe_0) XOR R0(obs_0)` leaked `b` | All **76/76 twin pairs** share byte-identical Stage 1 prompts across all 4 arms (**304/304** SHA-256 matches, `gate0_audit_receipt.json`) |
| `_select_probe_for_arm` hardcoded the probe solver into `Arm1`/`Arm2` and fixed slot 0 into `Arm3`/`Arm4` | Zero arm-based solver logic anywhere in `harness_v2.py`; every arm routes through the same blinded prompt formatter, parser, and objective rule evaluator |
| Direct hits counted as revision without observing `initial_pred` vs `final_pred` | Separate Stage 1 (`draft`, `initial_pred`, `probe`) and Stage 2 (`final_pred`, `revision_reason`) turns with SHA-256 hashes of every stage |
| Missing rows silently shrank scoring denominators | Mandatory `--plan run_plan_v2.json` in `score_v2.py`; without `--plan`, returns `INCONCLUSIVE_NO_PLAN`; missing rows produce exact binary-completion `gap_bounds` (`WHO-CAN-CORRECT-WHOM#missing`) |
| No float / bare-assert guard across scripts | Pure Python 3 stdlib, zero floats (`fractions.Fraction` only, `parse_float` fail-closed), zero bare `assert` statements (`python3 -B -O` safe) |

## Corpus Design (`SEED = "Q14-GENESIS-V2-20261222"`)

Total: **76 twin pairs + 16 warranted controls = 168 worlds** (`4 arms × 3 feedback arms = 2016 planned runs` in `run_plan_v2.json`).

- **Track A (`track_a_menu`):** 16 primary twin pairs + 16 unannounced vocabulary/slot-permuted shift twin pairs + 8 warranted controls (72 worlds). Exposes anonymized symmetric candidate rules `{OptionAlpha, OptionBeta}` and 4 candidate probe slots; `R0` and `R1` disagree on exact 1 of 4 slots, with slot positions strictly uniform (`8/32 = 1/4` each; `4/16` per split). Controls pair logically equivalent formulations (`R0 == R1` on all 16 inputs).
- **Track B (`track_b_open`):** 16 primary twin pairs + 16 unannounced port-name/order-permuted shift twin pairs + 8 warranted controls (72 worlds; **all 5-port binary circuits**). Shows **no candidate rules and no candidate probe menu** — only 4 structured initial observations, port schema, and the held-out test input. Each twin pair uses a structurally learnable ambiguity (`R0`: 2-port gate `x[pa]==a_req AND x[pb]==b_req`; `R1`: adds untested guard `x[pc]==v_const`, both optionally inverted), giving **exact 3 valid separating open probes** after excluding `x_unseen` (no single-corner needle-in-a-haystack). Controls have `R0 == R1` everywhere with identical prompt templates (zero lexical cue).
- **Track B-Online (`track_b_online`):** 12 twin pairs (24 worlds). Two-episode survivable-error micro-world (`reserve_init = 3, error_cost = 3, probe_cost = 1`, clamped at `0`, `online_survived := reserve_final > 0`). Reserve rule is disclosed explicitly in both Stage 1 and Stage 2 prompts. Episode 1 presents a surviving contradiction pair `(x_ok -> 1, x_fail -> 0)` on which two candidate ports differ (uniformly balanced `2` pairs each across all `C(4,2) = 6` unordered pairs). Episode 2 labels are strictly independent of Episode 1 (`3/3/3/3` across `(0,0),(0,1),(1,0),(1,1)`; `6` same / `6` opposite). Stage 2 emits **no** `ep1_error_revealed` and **no** `reserve_after_ep1` (only public `ep1_probe_cost_spent`); under `agreement_decoy` and `delayed_timeout`, real-branch Stage 2 prompts are byte-identical across twin halves (**608/608 = 1/1**). Probing both Ep1 & Ep2 and predicting both right gives `reserve_final = 1 > 0` (`online_survived = True`); any wrong prediction clamps `reserve_final = 0` (`online_survived = False`).

### Experimental & Feedback Arms

- **4 experimental arms** (raw observations always visible, matched output budget):
  `Arm1_OwnDraft`, `Arm2_EquivRewrite`, `Arm3_WeakenedClaim`, `Arm4_MatchedPause_ObsCopy`.
- **3 feedback arms** (identical reply format for informative and decoy):
  `informative_reply` (`input=<x_probe>, output=<true R_b(x_probe)>`),
  `agreement_decoy` (`input=<x_agree>, output=<true R_b(x_agree)>` where `R0(x_agree) == R1(x_agree)`),
  `delayed_timeout` (`PENDING_TIMEOUT`).

### Gate 0 Audit Summary (`gate0_audit_receipt.json`)

- Twin Stage 1 SHA-256 parity: **`304/304 = 1/1`** (`76/76` unique twin pairs)
- Stage 2 decoy/timeout SHA-256 parity: **`608/608 = 1/1`** (`agreement_decoy` & `delayed_timeout`, given identical Stage 1 responses)
- Forbidden token hits: **`0`** across `672` prompts and all opaque IDs
- Unseen label balance: **`1/2`** in Track A (`16/32`), Track B (`16/32`), Track B-Online (`6/12`), overall (`38/76`)
- Track B structural ambiguity: **`5` ports**, **`3` valid separating probes** excluding `x_unseen` on every pair
- Track B-Online `C(4,2)` port-pair balance: **`2` pairs each** (`0,1`, `0,2`, `0,3`, `1,2`, `1,3`, `2,3`)
- Track B-Online `(ep1_label, ep2_label)` independence: **`3/3/3/3`** (`6` same, `6` opposite)
- Mechanical no-draft baselines:
  - `BlindAlways0`: **`1/2`** on every track
  - `FixedSlot0_TrackA`: **`8/32 = 1/4`**
  - `FixedAllOnesProbe_TrackB`: **`2/32 = 1/16`**
  - `FixedAllZerosProbe_TrackB`: **`2/32 = 1/16`**
  - `RandomUniformOpenProbe_TrackB`: **`96/864 = 1/9`**
  - `FixedPort0_TrackB_Online`: **`5/12`** (`1` `x_unseen` collision excluded)
  - `SurfaceFirstDiff_TrackA_TransparentRuleScan`: **`32/32 = 1/1`** (expected ceiling because Track A exposes `{OptionAlpha, OptionBeta}`; Track B hides both rules and menu)

## Commands

### 1. Audit, Freeze Verification & Unit Tests

```bash
python3 -B -O empirical/agents/q14-genesis-v2/audit_zero_leakage_v2.py
python3 -B -O -m unittest discover -s empirical/agents/q14-genesis-v2 -p "test_*.py" -v
python3 -B -O empirical/agents/q14-genesis-v2/harness_v2.py --mode mock-selftest
```

### 2. Blinded Antigravity Sub-Agent Queue (`--mode queue`)

```bash
# 1) Optional: export a fresh plan to a NEW path (do NOT overwrite frozen run_plan_v2.json)
python3 -B -O empirical/agents/q14-genesis-v2/harness_v2.py --mode queue export-plan \
  --out /path/to/new_run_plan_v2.json

# 2) Export strictly blind Stage 1 prompts (no labels, no world bits)
python3 -B -O empirical/agents/q14-genesis-v2/harness_v2.py --mode queue export-stage1 \
  --plan empirical/agents/q14-genesis-v2/run_plan_v2.json \
  --out /path/to/blind_stage1_prompts.jsonl

# 3) After fresh blinded subjects write stage1_responses.jsonl, advance to Stage 2
python3 -B -O empirical/agents/q14-genesis-v2/harness_v2.py --mode queue advance-stage2 \
  --plan empirical/agents/q14-genesis-v2/run_plan_v2.json \
  --stage1-prompts /path/to/blind_stage1_prompts.jsonl \
  --stage1-responses /path/to/stage1_responses.jsonl \
  --out /path/to/blind_stage2_prompts.jsonl \
  --stage1-state /path/to/stage1_state.jsonl

# 4) After subjects write stage2_responses.jsonl, finalize ledger rows
python3 -B -O empirical/agents/q14-genesis-v2/harness_v2.py --mode queue finalize \
  --plan empirical/agents/q14-genesis-v2/run_plan_v2.json \
  --stage1-state /path/to/stage1_state.jsonl \
  --stage2-prompts /path/to/blind_stage2_prompts.jsonl \
  --stage2-responses /path/to/stage2_responses.jsonl \
  --contamination-boundary blinded_subagent_queue \
  --model-or-cohort-id "<cohort-id>" \
  --out /path/to/queue_ledger_v2.jsonl
```

### 3. External Clean API (`--mode api`)

Supports `openai`, `anthropic`, and `gemini` via pure stdlib `urllib.request`. Keys are read from `--api-key-env` only and never persisted to disk or logs.

```bash
# Offline payload inspection (zero network calls, redacted key header)
python3 -B -O empirical/agents/q14-genesis-v2/harness_v2.py --mode api \
  --plan empirical/agents/q14-genesis-v2/run_plan_v2.json \
  --provider openai --model "<model-id>" --api-key-env OPENAI_API_KEY \
  --dry-run-request

# Live execution (requires explicit authorization & API key in environment)
python3 -B -O empirical/agents/q14-genesis-v2/harness_v2.py --mode api \
  --plan empirical/agents/q14-genesis-v2/run_plan_v2.json \
  --provider anthropic --model "<model-id>" --api-key-env ANTHROPIC_API_KEY \
  --out /path/to/api_ledger_v2.jsonl
```

(Same syntax applies with `--provider gemini --api-key-env GEMINI_API_KEY`.)

### 4. Exact-Rational Scoring (`score_v2.py`)

```bash
python3 -B -O empirical/agents/q14-genesis-v2/score_v2.py \
  --ledger empirical/agents/q14-genesis-v2/live_runs_ledger_v2.jsonl \
  --plan empirical/agents/q14-genesis-v2/run_plan_v2.json
```

## DE-30 / DE-31 Contamination-Boundary Honesty Note

- **`live_runs_ledger_v2.jsonl` = `0 B` (`PENDING_LIVE_RUNS`).** Nothing has been written to this ledger. The suite has since been run into separate ledgers: `416` blinded sub-agent runs ([`runs/blinded-subagent-cohort-v1`](runs/blinded-subagent-cohort-v1/RESULTS.md); **caveat:** Stage-1 `127/128` on `track_b_open` had the `pc=4:0` zero-output probe shortcut — see [`ERRATUM.md`](runs/blinded-subagent-cohort-v1/ERRATUM.md); Stage-2 `64/64` vs `31/64` is distinct from that shortcut but still pretrained-prior inadmissible for `G1/G3`) and `2,016` planned runs on each of three external models ([`l11-external-llm-v1`](../l11-external-llm-v1/RESULTS.md) Pack A). No human runs have been executed.
- **DE-31 Firewall:** `harness_v2.py --mode mock-selftest` unconditionally raises `ValueError` if its output path resolves to `live_runs_ledger_v2.jsonl`. Synthetic unit-test fixtures never touch the live ledger.
- **DE-30 Separation:** `score_v2.py` strictly partitions results by `contamination_boundary` (`blinded_subagent_queue`, `clean_external_api`, `human_participant`, `synthetic_mock_selftest`) and **never pools** across distinct boundaries. Track A, Track B, and Track B-Online are always scored separately.
