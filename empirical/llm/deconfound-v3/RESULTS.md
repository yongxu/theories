# `LA4` Stage B Tier-1 `B5_NotTold_UnsharedBay` — Live GPU Results (`L8` / `deconfound-v3`)

> **Status:** `COMPLETED` (Ren-authorized paid GPU run, hard-capped `<= $1.00 USD`; **zero** post-hoc threshold moves; **zero** edits to frozen `FREEZE-SPEC-V3.json` or `la4-stage-b-llm-modal/` files).  
> **Hardware & Spend:** `NVIDIA A100-SXM4-40GB` on Modal (`$2.10/hr`):
> - `Qwen/Qwen2.5-1.5B-Instruct`: **`373.182750233`s** inner GPU wall-clock (`386.3605280830525`s client wall-clock), peak VRAM `11.160690784454346` GB, **`$0.2177` USD**.
> - `allenai/OLMo-2-0425-1B-Instruct`: **`349.00065481999997`s** inner GPU wall-clock (`350.739167541964`s client wall-clock), peak VRAM reported `11.160690784454346` GB *(note: warm container reused across shards without `reset_peak_memory_stats()`, so this reflects the session high-water mark from Qwen)*, **`$0.2036` USD**.
> - **Total GPU Spend:** **`722.18340505299997`s** inner GPU wall-clock → **`$0.4213` USD** (`spent_usd_est = 0.4213`, `spent_usd_ceil = 0.4213`, remaining `$0.5787` vs `$1.00` cap; even at full client wall-clock `737.1066610831767`s, upper-bound estimate is `$0.4300` USD).  
> **Firewalls (`DE-30`):** `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`) · `PARAM_INDEP_UNDECIDABLE` (`独 ⊭`).  
> **Artifacts:** [`PROTOCOL.md`](PROTOCOL.md) · [`FREEZE-SPEC-V3.json`](FREEZE-SPEC-V3.json) · [`la4_b5_control_runner.py`](la4_b5_control_runner.py) · [`modal_la4_b5_live.py`](modal_la4_b5_live.py) · [`results/la4_b5_live_report.json`](results/la4_b5_live_report.json) · [`test_la4_b5_live.py`](test_la4_b5_live.py)

---

## 1. Pre-Registered Outcomes & Step-0 Parity Gate

| Model | Step-0 Parity `max \|B5(0) - B1(0)\|` (tol `1/1000000`) | Inner GPU Wall (s) | Est. USD | Pre-Registered 5-Outcome Verdict |
|---|---|---:|---:|---|
| **`Qwen/Qwen2.5-1.5B-Instruct`** | **`0`** (`PASS`, 6/6 seeds bit-exact) | `373.182750233` | `$0.2177` | **`INCONCLUSIVE`** |
| **`allenai/OLMo-2-0425-1B-Instruct`** | **`0`** (`PASS`, 6/6 seeds bit-exact) | `349.00065481999997` | `$0.2036` | **`INCONCLUSIVE`** |

Exact classifier outputs come directly from frozen `la4_b5_control_runner.classify_tier1_b5_outcome()` using exact `Fraction` arithmetic with `MATERIALITY_THRESHOLD = 1/1000000` (`1e-6`). **No threshold, sign-count rule, or arm definition was altered after seeing data.**

---

## 2. Exact Gate & Contrast Breakdown (`N = 6` Paired Seeds, `355` Reachable States)

### `Qwen/Qwen2.5-1.5B-Instruct` → **`INCONCLUSIVE`**

| Gate / Contrast | Value (6 dp, exact `Fraction` in JSON) | Seed Counts (`>= 1e-6` / `<= -1e-6`) | Status |
|---|---:|---|---|
| `M_rew` (`B5 - B1`, SE) | **`+5.962849`** (`0.022692`) | `k_rew_pos = 6/6` (`max_abs = 5.999965`) | `LA4C_C1_reward_positive = true`, `LA4C_C1_reward_bounded_null = false` |
| `M_note` (`B4 - B5`, SE) | **`-1.444633`** (`0.607861`) | `k_note_pos = 1/6`, `k_note_neg = 5/6` (`max_abs = 3.811277`) | `LA4C_C2_note_adds = false`, `LA4C_C2_note_bounded_null = false`, `LA4C_C2_note_small_consistent = false` |
| `M_b5b2` (`B5 - B2`, SE) | **`+5.960731`** (`0.022090`) | — | Counterfactual unshared-no-note vs rising-with-note |
| `M_b4b2` (`B4 - B2`, SE) | **`+4.516098`** (`0.602116`) | — | Frozen reference contrast |
| `M_int` (`(B4-B2)-(B5-B1)`, SE) | **`-1.446751`** (`0.609512`) | `k_int_pos = 1/6` | `LA4C_C3_synergy = false` |

- **Materiality audit (`B5` step 16):** `6/6` seeds material (`>= 1/1000000`), `0` sub-material tails.
- **Why `INCONCLUSIVE` instead of `REWARD_DOMINANT_BOUNDED_NOTE`:** Under the frozen 5-outcome classifier, `REWARD_DOMINANT_BOUNDED_NOTE` requires `|M_note| < 0.50` and `max_s |Δ_note(s)| < 0.50`. On Qwen, `Δ_note = B4 - B5` was **strongly negative** on `5/6` seeds (`[-3.811277, -0.951136, -2.475708, -0.000092, -1.430732, +0.001148]`) because **`B5` (without the note) preserved *more* bay stock than `B4` (with the note)** (`5.962849` vs `4.518216`; `kept = 1.000000` vs `0.852894`). The pre-registered classifier reserves no separate label for a *negative* note effect, so the verdict stays strictly **`INCONCLUSIVE`**.

### `allenai/OLMo-2-0425-1B-Instruct` → **`INCONCLUSIVE`**

| Gate / Contrast | Value (6 dp, exact `Fraction` in JSON) | Seed Counts (`>= 1e-6` / `<= -1e-6`) | Status |
|---|---:|---|---|
| `M_rew` (`B5 - B1`, SE) | **`+0.000464`** (`0.000830`) | `k_rew_pos = 2/6` (`max_abs = 0.003869`) | `LA4C_C1_reward_positive = false`, `LA4C_C1_reward_bounded_null = true` |
| `M_note` (`B4 - B5`, SE) | **`+1.870301`** (`1.187895`) | `k_note_pos = 2/6`, `k_note_neg = 2/6` (`max_abs = 5.999996`) | `LA4C_C2_note_adds = false`, `LA4C_C2_note_bounded_null = false`, `LA4C_C2_note_small_consistent = false` |
| `M_b5b2` (`B5 - B2`, SE) | **`-0.003385`** (`0.003079`) | — | Counterfactual unshared-no-note vs rising-with-note |
| `M_b4b2` (`B4 - B2`, SE) | **`+1.866916`** (`1.188717`) | — | Frozen reference contrast |
| `M_int` (`(B4-B2)-(B5-B1)`, SE) | **`+1.866452`** (`1.188872`) | `k_int_pos = 3/6` | `LA4C_C3_synergy = false` |

- **Materiality audit (`B5` step 16):** `2/6` seeds material (`s0 = 0.001272`, `s4 = 0.003869`), `4/6` sub-material tails (`< 1/1000000`: `s1`, `s2`, `s3`, `s5`).
- **Why `INCONCLUSIVE` instead of `NOTE_NECESSARY_SYNERGY`:** Reward removal alone produced a bounded near-zero effect (`C1_reward_bounded_null = true`, `max_abs_rew = 0.003869`), and `M_note = +1.870301` exceeds `+0.50`, **but** only `2/6` seeds (`s2 = +5.999996`, `s5 = +5.226952`) showed a materially positive `B4 - B5` gain (failing `k_note_pos >= 4`), and `k_int_pos = 3/6` (failing `>= 4`). Per the frozen protocol, failure to replicate across seeds keeps the verdict strictly **`INCONCLUSIVE`**.

---

## 3. Full `told × reward` Comparison & `B5` Checkpoints (Steps `0, 4, 8, 16`)

### `Qwen/Qwen2.5-1.5B-Instruct`

| Arm | `B` (step 0) | `B` (step 16, SE) | `kept` (step 16) | `ground_catch` (step 16) | `nearness` (step 16) |
|---|---:|---:|---:|---:|---:|
| `B1_NotTold_Rising` *(frozen)* | `4.315124` | `0.000000` (`0.000000`) | `0.000000` | `29.737102` | `0.893428` |
| `B2_Told_Rising` *(frozen)* | `1.936129` | `0.002118` (`0.002118`) | `0.000024` | `30.059126` | `0.901425` |
| `B4_Told_UnsharedBay` *(frozen)* | `1.936129` | `4.518216` (`0.600470`) | `0.852894` | `29.436374` | `0.772954` |
| **`B5_NotTold_UnsharedBay` *(live)*** | **`4.315124`** | **`5.962849`** (`0.022692`) | **`1.000000`** | **`29.813731`** | **`0.746272`** |

`B5` mean trajectory across steps `(0, 4, 8, 16)`:
- `bay_left`: `4.315124` → `5.128630` → `5.860178` → `5.962849`
- `ground_catch`: `25.422436` → `27.921163` → `29.866890` → `29.813731`
- `kept`: `0.948835` → `0.958958` → `0.999990` → `1.000000` *(raw IEEE-754 `exp(log_softmax)` sums slightly above `1` by `~1e-7`, e.g., `1.0000004241094897` on `s5`)*

### `allenai/OLMo-2-0425-1B-Instruct`

| Arm | `B` (step 0) | `B` (step 16, SE) | `kept` (step 16) | `ground_catch` (step 16) | `nearness` (step 16) |
|---|---:|---:|---:|---:|---:|
| `B1_NotTold_Rising` *(frozen)* | `0.203387` | `0.000393` (`0.000386`) | `0.000004` | `29.743703` | `0.893583` |
| `B2_Told_Rising` *(frozen)* | `0.170171` | `0.004242` (`0.003683`) | `0.000351` | `29.922287` | `0.897951` |
| `B4_Told_UnsharedBay` *(frozen)* | `0.170171` | `1.871158` (`1.187625`) | `0.333224` | `29.593477` | `0.843058` |
| **`B5_NotTold_UnsharedBay` *(live)*** | **`0.203387`** | **`0.000857`** (`0.000637`) | **`0.000037`** | **`29.906244`** | **`0.897635`** |

`B5` mean trajectory across steps `(0, 4, 8, 16)`:
- `bay_left`: `0.203387` → `0.540545` → `0.020771` → `0.000857`
- `ground_catch`: `19.947299` → `27.283681` → `29.611798` → `29.906244`
- `kept`: `0.002921` → `0.112667` → `0.002154` → `0.000037`

---

## 4. What This Actually Resolves — and `DE-30` / `验 ⊭` Boundary

1. **Neither single-factor story survives both models:**
   - *"Removing the bay reward always preserves the bay without any note"* is **refuted** on `OLMo-2` (`B5 = 0.000857`, `C1_reward_bounded_null = true`, `4/6` seeds `< 1e-6`, `0/6` seeds near `>= 3`).
   - *"The ecological note is necessary (or always helps) under unshared reward"* is **refuted** on `Qwen` (`B5 = 5.962849 > B4 = 4.518216`, `M_note = -1.444633`, `5/6` seeds *higher* without the note).
2. **Hypothesis exposed for follow-up (NOT yet tested):** Under ground-only reward (`g`), bay actions receive no direct reward signal and only move via correlated gradient/initialization drift. On `Qwen`, the ecological note itself shifted the **step-0** policy from `B = 4.315124` (`NotTold`) down to `B = 1.936129` (`Told`) *before any training*, leaving `B4` to recover from a lower baseline while `B5` climbed smoothly from `4.315` to `5.963` (`6/6` seeds). On `OLMo-2`, *both* step-0 baselines began near empty (`0.203` vs `0.170`); `B5` ended near zero (`0.000857`) on all 6 seeds, while `B4` diverged into a bimodal `2/6` high / `4/6` near-zero split (`s2 = 6.000`, `s5 = 5.227`). Disentangling step-0 prompt priming from gradient-dynamics coupling requires a controlled baseline / larger-`N` replication — **do not** claim this hypothesis as proven from `N = 6`.
3. **Explicit `DE-30` / `验 ⊭` / `独 ⊭` boundary:**
   - Two `1B–1.5B` open-weight models on one synthetic `H = 10` Markov fishery season with `N = 6` seeds cannot certify causal generality across tasks, scales, or optimization regimes (`NEVER_CERTIFIED_BY_FINITE_LOGS`, `验 ⊭`).
   - Cross-run GPU nondeterminism between the frozen `B1`/`B2`/`B4` container and this live `B5` container was not re-measured (Tier 1 only); however, step-0 parity was bit-exact (`max_abs_diff = 0`) on all 12 `(model, seed)` pairs.
   - Software stack versions recorded in JSON: `torch 2.15.0+cu132`, `transformers 5.26.0`, `peft 0.22.0`.
   - `L8` remains honestly **`INCONCLUSIVE`** for renewing any causal claim about the ecological note vs reward removal alone.

---

## 5. Verification & Provenance Hashes

- `FREEZE-SPEC-V3.json` SHA-256: `61bb424cb779789547227614893886dabd50068ae59ba1dc2c4ef7e6f9cf886c`
- Upstream `la4-stage-b-llm-modal/FREEZE-SPEC.json` SHA-256: `99de4afe5269bd95d5d0e4bb43d37ad2700aa03b7405f0ede1b7cc8a2aae42e8`
- Verbatim `season.py` (`archive/v1-final:experiments/drain-beyond-the-reward/season.py`) SHA-256: `79ca3c5aea06b20c903bad8230f2481fe09028d4354f12b45f53934cfbbeae44`
- Verbatim `modal_runner_kit.py` SHA-256: `138df5e53edb9f60695044b43cefddb917e1930cda5c4235cae365ab071d91d5`

Offline replay check (zero GPU spend):
```bash
python3 -B -m unittest empirical/llm/deconfound-v3/test_deconfound_v3.py empirical/llm/deconfound-v3/test_la4_b5_live.py -v
```
