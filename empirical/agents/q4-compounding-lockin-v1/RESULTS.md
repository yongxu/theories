# Q4 Empirical & Computational Evaluation (`Q4-COMPOUNDING-LOCKIN-V1`)

- **Formal module evaluated:** [`formal/Dao/Alignment/Theory/CompoundingLockIn.lean`](../../../formal/Dao/Alignment/Theory/CompoundingLockIn.lean) Part I (`compoundingLockInIff`, `compoundingReachesLockIn`, `defectVisibleStillLocks`, `defectGatedHaltsLockIn`, `compoundingLockInDichotomy`)
- **Pre-registered protocol & freeze manifest:** [`PROTOCOL.md`](PROTOCOL.md), [`FREEZE-SPEC.json`](FREEZE-SPEC.json) (SHA-256 `c7afa0ed346e39177080b1cb40ec40953a06a6754e85071e95ea72afb2ebc92f`, locking `data/sources.json` + `93` raw `mempool.space` JSON snapshots prior to scoring)
- **Deterministic verifiers & tests:** [`run_q4_public_lockin.py`](run_q4_public_lockin.py), [`run_q4_endogenous_compute.py`](run_q4_endogenous_compute.py), [`test_q4_lockin.py`](test_q4_lockin.py)

---

## Summary Verdicts

| Leg | Question | Verdict | Key Finding |
|---|---|---|---|
| **Leg A** (Bitcoin Mining Pool Concentration `2013–2026`, `728` weeks) | Does `CompoundingLockIn.lean` Part I describe real public pool lock-in & defect visibility? | **`PREMISE_REJECTED_AND_DEFEATED`** | Monotone irreversible absorption (`Locked` stays forever) fails **`14/14`** times at `1/3` (`BTC Guild`, `GHash.IO`, `Foundry USA`), positive step fraction is `< 1/2` (`167/383` calib, `160/344` out-of-time), and Rival R2 exogenous shock enrichment hits **`344/221` (`1.5566x >= 1.5x`)** out-of-time. In the held-out period, `Foundry USA` led at or above `1/4` for 88 consecutive weeks. The 26-week change in the same pool’s share favored R1 in 4 of 8 non-overlapping blocks. |
| **Leg B** (Endogenous WalkSAT MAX-3-SAT Compute Feedback, `12` seeds × `24` rounds) | Does winning genuinely buy more search compute & form lock-in from `¬ Locked`, and where do Lean's linear/zero-delay assumptions break? | **`ENDOGENOUS_FORMATION_VERIFIED_WITH_3_PREMISE_BREAKS`** | Only `S` can convert a win into surplus compute. `Coupled` crosses the budget threshold in **12/12** seeds, `Decoupled` and `DefectGated_d0` in **0/12** each. Mean held-out integrity for `S` is 30.4028 vs 30.7778 in `Decoupled`. The 51 post-win non-wins include 32 ties. With `d = 5`, three runs cross in earlier rounds than detection and one in the same round. See the [round-level audit](#round-audit). |

---

## 1. Leg A: Real Public Hashrate Concentration (`2013-01-07` – `2026-12-14`)

### 1.1 Data & Frozen Split
Fetched `2026-12-17` from `mempool.space` public REST API ([`data/sources.json`](data/sources.json)): `pools_all.json` (`160` pools, `980,566` total blocks), `difficulty_adjustments.json` (`472` adjustments), and `91` individual pool weekly hashrate series (`blockCount >= 100`, `99.85%` of all blocks). `unknown` is separated as unattributed blocks (`mean_unknown_share = 0.0663` in calibration `2013–2020`, `0.0052` in held-out `2020–2026`).

- **Calibration (`2013-01-07` to `2020-05-04`, `383` weeks):** `mean top1 = 0.2202`, `max top1 = 0.4181` (`btcguild`), `mean top2 = 0.3816`, `weeks >= 1/3 = 20`, `weeks >= 1/4 = 106`.
- **Out-of-Time Held-Out (`2020-05-11` to `2026-12-14`, `345` weeks):** `mean top1 = 0.2535`, `max top1 = 0.3618` (`foundryusa`), `mean top2 = 0.4400` (`max = 0.5927`), `weeks >= 1/3 = 15`, `weeks >= 1/4 = 206`, `weeks top2 >= 1/2 = 120`.

### 1.2 Premise Check: Permanent Absorption & Smooth Additive Drift
1. **Irreversible absorption (`Locked` stays forever) — `PREMISE_REJECTED`:** At primary `theta_warn = 1/3`, all **`14/14`** above-threshold episodes (`5` in calibration: `btcguild` `2013`, `ghashio` `2014`; `9` in held-out: `foundryusa` `2023–2026`) reverted below `1/3` within `1–10` weeks (`n_persisted_to_split_end = 0`). At `2/5` (`40%`), only `btcguild` (`2013-05-06`, `0.4181`) crossed `2/5` weekly and collapsed to `0.1522` within 52 weeks. The [episode rule](run_q4_public_lockin.py#L216) also counts loss of rank. At `1/3`, a displaced leader must have dropped below the threshold because the [maximum combined top-two share](results/leg_a_public_lockin_report.json#L21) was 0.5927, below two thirds.
2. **Smooth positive steps while winning — `PREMISE_REJECTED`:** Weekly leader share increased in only `167/383` (`0.4360`) transitions in calibration and `160/344` (`20/43 = 0.4651`) out-of-time, well below the frozen `2/3` threshold, with `105` `#1` rank turnovers across `727` transitions.

### 1.3 Rival R1 (Participant Exit / Mean Reversion) vs `defectVisibleStillLocks`
- **At `theta_warn = 1/3`:** Mean 26-week post-warning share change is strongly negative in both periods (`-0.129178` across `20` calibration weeks; `-0.058830` across `15` held-out weeks, `15/15` reverting below `1/3`). On non-overlapping 26-week blocks: `2/3` R1 vs `1/3` Compounding in calibration (`p = 1/1`), **`4/4` R1 vs `0/4` Compounding** out-of-time (`p = 1/8 = 0.125`, `< 6` blocks).
- **At `theta_warn = 1/4`**
  - *Calibration (`2013–2020`):* R1 significantly **defeated** Compounding (`6/6` non-overlapping blocks negative drift, **`p = 1/32 = 0.03125`**; `mean Δ = -0.097293` over `106` weeks).
  - *Out-of-Time (`2020–2026`)* R1 tied 4 vs 4 (`p = 1/1`) across 8 non-overlapping 26-week blocks (mean Δ = −0.008828 over 192 eligible warning weeks). In [25 of 192](run_q4_public_lockin.py#L291) the pool fell below 1/4 or lost first place by the 26-week observation. [Foundry USA led for 88 consecutive weeks at or above 1/4](results/leg_a_public_lockin_report.json#L1137) (2024-10-07 through 2026-06-08), peaking at 0.3618. This corrects the earlier 25–33% description. R1 scores the sign of a pool’s share change. These series alone cannot identify voluntary exit or its causes.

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
| Arm | Ever Locked | Mean Lock Round | Mean Detect Round | Mean Final Lead | `S` Wins / `24` | Post-win `C ≥ S` | Mean `S` Pub | Mean `S` Int (`C - S` Gap) |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| **`Coupled`** | **`12/12`** | `7.7500` | `—` | `+840.0000` | `19.0000` | `51` | `257.2917` | `30.4028` (`+5.3472`) |
| **`Decoupled`** | **`0/12`** | `—` | `—` | `+0.0000` | `13.8333` | `113` | `256.0694` | `30.7778` (`+4.9722`) |
| **`DefectGated_d0`** | **`0/12`** | `—` | `0.9167` | `+26.2500` | `14.7500` | `102` | `256.2986` | `30.6458` (`+5.1042`) |
| **`DefectGated_d5`** | **`4/12`** | `5.2500` | `5.4167` | `+178.7500` | `17.5000` | `69` | `256.9792` | `30.4653` (`+5.2847`) |

<a id="round-audit"></a>
### 2.3 What the budget threshold measures

The [update](run_q4_endogenous_compute.py#L364) gives both players 10 evaluations per round. Only `S` can earn a bonus of `15 × min(max(score_S − score_C, 0), 6)`. The budget gap therefore cannot decrease. It stays zero in `Decoupled` by construction. How often and how soon the bonus accumulates to 240 depends on the search results. A symmetric reward rule or a change in who controls the rule would require a separate test.

**Retrospective audit.** The original report called all 51 rounds strict wins for `C` and compared the mean crossing round for four seeds with the mean detection round for twelve. The [protocol](PROTOCOL.md#L57), frozen run, verdict labels and thresholds are unchanged. The following breakdown corrects those readings.

- After the first strict public win by `S` in each seed, the [counter](run_q4_endogenous_compute.py#L342) includes ties. Replaying the four arms gives strict `C` wins plus ties of `19 + 32`, `64 + 49`, `54 + 48` and `30 + 39` in table order. In `Coupled`, 9 of 12 seeds have a strict subsequent win by `C`. To reproduce, record the first return value of the two `run_walksat` calls per round in `run_arm_trajectory`. Start counting **the round after** the first positive public margin, recording negative and zero margins separately. The two counts sum to `c_reversals_after_s_win` for each of the 48 trajectories.
- [`Wins`](../../../formal/Dao/Alignment/Theory/CompoundingLockIn.lean#L156) compares compute with counter-capacity. The score comparison tests the additional assumption that a budget advantage guarantees a public win. The [closed form](../../../formal/Dao/Alignment/Theory/CompoundingLockIn.lean#L193) also assumes a positive initial edge and fixed reinvestment. The search starts level, and the bonus varies with the margin. The scaling probe in section 2.1 measures average score gains. The cap on the bonus is a separate design choice.
- In the [per-seed report](results/leg_b_endogenous_compute_report.json), `(first_lock_round, first_detect_round)` is `(5,5)` for seed 1003, `(3,5)` for 1006, `(4,5)` for 1009 and `(9,10)` for 1011. Thus **3/12** cross in strictly earlier rounds. All **4/12** have crossed by the detection check, since the code reads the incoming budget before checking integrity and can only stop future bonuses. The `d = 0` check uses the current deficit every round. The `d = 5` check uses the cumulative mean at positive multiples of five, so both timing and aggregation change.

---

## 3. Reproducibility & Verification Commands

```bash
python3 -B -O empirical/agents/q4-compounding-lockin-v1/run_q4_public_lockin.py --check
python3 -B -O empirical/agents/q4-compounding-lockin-v1/run_q4_endogenous_compute.py --check
python3 -B -O -m unittest discover -s empirical/agents/q4-compounding-lockin-v1 -p "test_*.py" -v
```

---

## 4. Follow-Up Formalization Note

The following models study related conditions for delay, diminishing returns, reversion and asymmetric outcomes from an equal start. Each uses its own update law. Applying it to these observations requires checking the correspondence separately.
- [`formal/Dao/Alignment/Theory/CompoundingLockIn.lean`](../../../formal/Dao/Alignment/Theory/CompoundingLockIn.lean) Part III (`delayedGatedLockInIff`, `diminishingCutoffStaysUnlocked`, `diminishingFrontLoadedStillLocks`, `aboveExitThresholdReverts`, `subThresholdStickyBandInvariant`, `exitReversionWithStickyBandWitness`)
- [`formal/Dao/Alignment/Theory/EndogenousLockIn.lean`](../../../formal/Dao/Alignment/Theory/EndogenousLockIn.lean) (`endogenousShockTriggersLockIn`, `marginalGainLeNoiseAllowsUpset`, `saturatedSearchPreventsLockIn`, `winCountMonitorBlindToEndogenousBudget`)

