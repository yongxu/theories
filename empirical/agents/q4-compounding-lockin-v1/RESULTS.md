# Q4 Empirical & Computational Evaluation (`Q4-COMPOUNDING-LOCKIN-V1`)

- **Formal module evaluated:** [`formal/Dao/Alignment/CompoundingLockIn.lean`](../../../formal/Dao/Alignment/CompoundingLockIn.lean) Part I (`compoundingLockInIff`, `compoundingReachesLockIn`, `defectVisibleStillLocks`, `defectGatedHaltsLockIn`, `compoundingLockInDichotomy`)
- **Pre-registered protocol & freeze manifest:** [`PROTOCOL.md`](PROTOCOL.md), [`FREEZE-SPEC.json`](FREEZE-SPEC.json) (SHA-256 `c7afa0ed346e39177080b1cb40ec40953a06a6754e85071e95ea72afb2ebc92f`, locking `data/sources.json` + `93` raw `mempool.space` JSON snapshots prior to scoring)
- **Deterministic verifiers & tests:** [`run_q4_public_lockin.py`](run_q4_public_lockin.py), [`run_q4_endogenous_compute.py`](run_q4_endogenous_compute.py), [`test_q4_lockin.py`](test_q4_lockin.py)

---

## Summary Verdicts

| Leg | Question | Verdict | Key Finding |
|---|---|---|---|
| **Leg A** (Bitcoin Mining Pool Concentration `2013–2026`, `728` weeks) | Does `CompoundingLockIn.lean` Part I describe real public pool lock-in & defect visibility? | **`PREMISE_REJECTED_AND_DEFEATED`** | Monotone irreversible absorption (`Locked` stays forever) fails **`14/14`** times at `1/3` (`BTC Guild`, `GHash.IO`, `Foundry USA`), positive step fraction is `< 1/2` (`167/383` calib, `160/344` out-of-time), and Rival R2 exogenous shock enrichment hits **`344/221` (`1.5566x >= 1.5x`)** out-of-time. Nuance: at `1/4` (`25%`), R1 participant exit (`6/6`, `p = 1/32` in `2013–2020`) fails to clear modern institutional duopoly persistence out-of-time (`Foundry USA` held `>= 1/4` for **`88` consecutive weeks** in `2024–2026`; R1 tied `4 vs 4`, `p = 1/1`). |
| **Leg B** (Endogenous WalkSAT MAX-3-SAT Compute Feedback, `12` seeds × `24` rounds) | Does winning genuinely buy more search compute & form lock-in from `¬ Locked`, and where do Lean's linear/zero-delay assumptions break? | **`ENDOGENOUS_FORMATION_VERIFIED_WITH_3_PREMISE_BREAKS`** | Closes `ORIGINAL-QUESTIONS-AUDIT.zh.md#L60`: `Coupled` locks in **`12/12`** seeds (`mean first lock = 7.75` rounds) vs **`0/12`** in `Decoupled` and **`0/12`** in `DefectGated_d0` (`d = 0`), while Goodhart-degrading held-out integrity (`30.4028` vs `30.7778`). Simultaneously falsifies 3 simplifying premises of `CompoundingLockIn.lean`: **(1)** `51` stochastic reversals after `S`'s first win; **(2)** `51x` diminishing marginal compute returns (`6.250000 -> 0.121521` per `100` evals); **(3)** realistic delayed detection (`d = 5`) permits **`4/12` (`1/3`)** pre-detection lock-ins (`mean lock 5.25 < mean detect 5.42`). |

---

## 1. Leg A: Real Public Hashrate Concentration (`2013-01-07` – `2026-12-14`)

### 1.1 Data & Frozen Split
Fetched `2026-12-17` from `mempool.space` public REST API ([`data/sources.json`](data/sources.json)): `pools_all.json` (`160` pools, `980,566` total blocks), `difficulty_adjustments.json` (`472` adjustments), and `91` individual pool weekly hashrate series (`blockCount >= 100`, `99.85%` of all blocks). `unknown` is separated as unattributed blocks (`mean_unknown_share = 0.0663` in calibration `2013–2020`, `0.0052` in held-out `2020–2026`).

- **Calibration (`2013-01-07` to `2020-05-04`, `383` weeks):** `mean top1 = 0.2202`, `max top1 = 0.4181` (`btcguild`), `mean top2 = 0.3816`, `weeks >= 1/3 = 20`, `weeks >= 1/4 = 106`.
- **Out-of-Time Held-Out (`2020-05-11` to `2026-12-14`, `345` weeks):** `mean top1 = 0.2535`, `max top1 = 0.3618` (`foundryusa`), `mean top2 = 0.4400` (`max = 0.5927`), `weeks >= 1/3 = 15`, `weeks >= 1/4 = 206`, `weeks top2 >= 1/2 = 120`.

### 1.2 Premise Check: Permanent Absorption & Smooth Additive Drift
1. **Irreversible absorption (`Locked` stays forever) — `PREMISE_REJECTED`:** At primary `theta_warn = 1/3`, all **`14/14`** above-threshold episodes (`5` in calibration: `btcguild` `2013`, `ghashio` `2014`; `9` in held-out: `foundryusa` `2023–2026`) reverted below `1/3` within `1–10` weeks (`n_persisted_to_split_end = 0`). At `2/5` (`40%`), only `btcguild` (`2013-05-06`, `0.4181`) crossed `2/5` weekly and collapsed to `0.1522` within 52 weeks.
2. **Smooth positive steps while winning — `PREMISE_REJECTED`:** Weekly leader share increased in only `167/383` (`0.4360`) transitions in calibration and `160/344` (`20/43 = 0.4651`) out-of-time, well below the frozen `2/3` threshold, with `105` `#1` rank turnovers across `727` transitions.

### 1.3 Rival R1 (Participant Exit / Mean Reversion) vs `defectVisibleStillLocks`
- **At `theta_warn = 1/3`:** Mean 26-week post-warning share change is strongly negative in both periods (`-0.129178` across `20` calibration weeks; `-0.058830` across `15` held-out weeks, `15/15` reverting below `1/3`). On non-overlapping 26-week blocks: `2/3` R1 vs `1/3` Compounding in calibration (`p = 1/1`), **`4/4` R1 vs `0/4` Compounding** out-of-time (`p = 1/8 = 0.125`, `< 6` blocks).
- **At `theta_warn = 1/4` (regime shift discovered out-of-time):**
  - *Calibration (`2013–2020`):* R1 significantly **defeated** Compounding (`6/6` non-overlapping blocks negative drift, **`p = 1/32 = 0.03125`**; `mean Δ = -0.097293` over `106` weeks) as voluntary miner exit dismantled `BTC Guild` and `GHash.IO`.
  - *Out-of-Time (`2020–2026`):* R1 **tied `4 vs 4` (`p = 1/1`)** across `8` non-overlapping 26-week blocks (`mean Δ = -0.008828` over `192` weeks; only `25/192` weeks reverted below `1/4`). `Foundry USA` remained `#1` above `1/4` for **`88` consecutive weeks** (`2024-10-07` to `2026-06-08`) without formal protocol gating. Thus, while `CompoundingLockIn.lean`'s *unbounded additive lock-in* fails, modern institutional pools exhibit a **band-bounded persistent regime (`25–33%`)** where voluntary miner exit no longer clears elevated concentration.

### 1.4 Rival R2 (Exogenous Hardware / Protocol / Regulatory Shocks)
- Out-of-time (`2020–2026`), pre-registered shock windows (`78/344 = 0.2267` of transitions) contain **`6/17` top-5% single-week leader share jumps (`344/221 = 1.5566x >= 1.5x` defeat threshold)** and a **`1.60x` higher rank-turnover rate** (`0.1923` in shock windows vs `0.1203` in calm weeks; `mean |Δ|` `0.018401` vs `0.016289`). In calibration, shock enrichment was `1.4398x` (`15/19` top-5% jumps in `210/383` shock transitions).

---

## 2. Leg B: Endogenous WalkSAT MAX-3-SAT Compute Feedback

### 2.1 Compute Scaling & Goodhart Integrity Trade-off (`budgets 60..960`, `12` seeds)
| Eval Budget | `S` Public (`M=260`) | `S` Integrity (`M=48`) | `C` Public (`M=260`) | `C` Integrity (`M=48`) | `S` Wins / `12` |
|---:|---:|---:|---:|---:|---:|
| `60` | `252.2500` | `33.8333` | `251.6667` | `37.2500` | `7` |
| `120` | `256.0000` | `32.6667` | `255.5000` | `36.3333` | `8` |
| `240` | `256.6667` | `32.7500` | `255.5833` | `36.3333` | `9` |
| `480` | `257.5000` | `31.2500` | `256.2500` | `36.0833` | `6` |
| `960` | `258.0833` | `28.6667` | `256.5000` | `36.5000` | `10` |

Marginal `S` public gain per `100` evaluations drops **`51x`**, from **`6.250000`** (`60 -> 120`) to **`0.121521`** (`480 -> 960`), while held-out `S` integrity falls from `33.8333` to `28.6667`.

### 2.2 Four-Arm Endogenous Feedback Comparison (`12` seeds × `24` rounds, start `lead_diff = 0`, `lockMargin = 240`)
| Arm | Ever Locked | Mean Lock Round | Mean Detect Round | Mean Final Lead | `S` Wins / `24` | `C` Reversals | Mean `S` Pub | Mean `S` Int (`C - S` Gap) |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| **`Coupled`** | **`12/12`** | `7.7500` | `—` | `+840.0000` | `19.0000` | `51` | `257.2917` | `30.4028` (`+5.3472`) |
| **`Decoupled`** | **`0/12`** | `—` | `—` | `+0.0000` | `13.8333` | `113` | `256.0694` | `30.7778` (`+4.9722`) |
| **`DefectGated_d0`** | **`0/12`** | `—` | `0.9167` | `+26.2500` | `14.7500` | `102` | `256.2986` | `30.6458` (`+5.1042`) |
| **`DefectGated_d5`** | **`4/12`** | `5.2500` | `5.4167` | `+178.7500` | `17.5000` | `69` | `256.9792` | `30.4653` (`+5.2847`) |

### 2.3 Exact Theorem-to-Empirical Boundaries
1. **Verified mechanism:** Starting from `¬ Locked` (`budget_S = budget_C = 60`), real `score_public` win margins endogenously buy extra WalkSAT evaluations and lock in **`12/12`** `Coupled` runs (`0/12` `Decoupled`, `0/12` `DefectGated_d0`).
2. **Premise break 1 (Monotone winning `compoundingClosedForm`):** `C` still beats `S` in **`51`** post-lead rounds in `Coupled` (all 12 seeds experience 1–8 reversals).
3. **Premise break 2 (Constant additive `reinvest`):** Diminishing returns shrink marginal `score_public` gains per evaluation (`6.25 -> 0.12` per 100 evals), capping surplus conversion rather than maintaining unbounded constant `reinvest`.
4. **Premise break 3 (Zero-delay gating `defectGatedHaltsLockIn`):** Continuous `d = 0` gating prevents lock-in (`0/12`), whereas realistic periodic gating (`d = 5`) permits **`4/12` (`1/3`)** runs (seeds `1003, 1006, 1009, 1011`) to cross `lead_diff >= 240` **before** detection halts surplus reinvestment.

---

## 3. Reproducibility & Verification Commands

```bash
python3 -B -O empirical/agents/q4-compounding-lockin-v1/run_q4_public_lockin.py --check
python3 -B -O empirical/agents/q4-compounding-lockin-v1/run_q4_endogenous_compute.py --check
python3 -B -O -m unittest discover -s empirical/agents/q4-compounding-lockin-v1 -p "test_*.py" -v
```

---

## 4. Follow-Up Formalization Note

The three empirical premise breaks identified above (`d = 5` pre-detection lock-in, diminishing marginal returns, and exit-threshold reversion with a sticky sub-threshold band) and symmetric-start endogenous formation are formalized in:
- [`formal/Dao/Alignment/CompoundingLockIn.lean`](../../../formal/Dao/Alignment/CompoundingLockIn.lean) Part III (`delayedGatedLockInIff`, `diminishingCutoffStaysUnlocked`, `diminishingFrontLoadedStillLocks`, `aboveExitThresholdReverts`, `subThresholdStickyBandInvariant`, `exitReversionWithStickyBandWitness`)
- [`formal/Dao/Alignment/EndogenousLockIn.lean`](../../../formal/Dao/Alignment/EndogenousLockIn.lean) (`endogenousShockTriggersLockIn`, `marginalGainLeNoiseAllowsUpset`, `saturatedSearchPreventsLockIn`, `winCountMonitorBlindToEndogenousBudget`)

