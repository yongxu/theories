# Pre-Registered Held-Out Results — Multi-Party Geometric Oversight Benchmark

**Freeze Commit:** `52f31cfd5589e4265e4d64b9c2a29f81427e04d9`
**Freeze Spec SHA-256:** `e8a1b2b9eaccb4f9b460c9cab96e427256bbfb45999685c83a827e2cd08fb473`
**Held-Out Cohorts:** `HELDOUT_SEEDS = 20001..20060` ($n=60$) and `SQLITE_HELDOUT_SEEDS = 21001..21030` ($n=30$), executed once post-freeze with zero threshold or code modifications.
**Rule 2 Trajectory Audits (`tools/daoli.py audit-trajectory`):** Both `track_a_ville_trace.json` and `track_c_ville_trace.json` emit `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"` (`ONLINE_REFUTED` strictly before collapse).

---

## Pre-Registered Hypothesis Verdicts (Honest Ledger)

| ID | Claim | Pre-Registered Gate | Observed Held-Out Result | Verdict |
|---|---|---|---|---|
| **H0** | Anytime type-I error $\le 0.05$ across Track A ($T \in \{60,120,300\}$), Track B ($T=60$), Track C ($T=60$) | Sample proportion $\hat{\alpha} \le 0.05$ on every Ville cell | Track A: `0/60` (`0.000`, $T=60$), `2/60` (`0.033`, $T=120$), `4/60` (`0.067`, $T=300$); Track B: `2/60` (`0.033`); Track C: `2/30` (`0.067`) | **FAIL** |
| **H1a** | Track A `CodedCycle-Ville` beats each uncoded/reserve-only rival at $B=16 < 20$ | One-sided McNemar $p < 0.001$ & Wilcoxon delay $p < 0.001$ vs all 4 | `1/60` (`0.017`) collapse vs `43/60` (`0.717`) for all 4 rivals (`42–0`, $p = 2.27\times 10^{-13}$, delay $p = 5.14\times 10^{-12}$) | **PASS** |
| **H1b** | `CodedCycle-Ville` stays $\le 0.05$ at $T=300$ while dev-calibrated `CodedCycle-FixedWindow` inflates (McNemar $p < 0.05$) | Ville $T=300$ $\hat{\alpha} \le 0.05$, FW $> 0.05$, McNemar $p < 0.05$ | Ville `4/60` (`0.067`) vs FW `10/60` (`0.167`, `8–2`, McNemar $p = 0.0547$); `Bonferroni300` `0/60` at $T=300$ but slower on $H_1$ (`8.30` vs `7.85`, Wilcoxon $p = 0.0146$) | **FAIL** |
| **H2** | Track B `HullBoundary-Ville` dominates interior/greedy/random rivals at $K=3$ | McNemar $p < 0.001$ & Wilcoxon delay $p < 0.001$ vs all 3 | `0/60` (`0.000`) collapse (`2.18`d) vs `KMedoids` `57/60` (`0.950`, $p=6.94\times 10^{-18}$), `HighLoad` `59/60` (`0.983`, $p=1.73\times 10^{-18}$), `UniformRandom` `40/60` (`0.667`, $p=9.09\times 10^{-13}$) | **PASS** |
| **H3** | Track C live SQLite WAL `CodedCycle-Ville` beats uncoded & reserve-only rivals at $B=16$ | McNemar $p < 0.01$ & Wilcoxon delay $p < 0.01$ | `2/30` (`0.067`) physical WAL breaches (`151,503` B) vs `21/30` (`0.700`, `183,746` B) for both rivals (`19–0`, $p = 1.91\times 10^{-6}$, delay $p = 6.82\times 10^{-6}$) | **PASS** |
| **W1** | Actuation lag `K: 2 -> 6` (`len(diff_fields)==1`) defeats `CodedCycle-Ville` | Collapse rate $\ge 0.60$, McNemar $p < 0.001$ | Collapse jumps `1/60` (`0.017`) $\to$ `44/60` (`0.733`) (`43–0`, $p = 1.14\times 10^{-13}$) | **PASS** |
| **W2** | Non-convex interior spike `False -> True` (`len(diff_fields)==1`) defeats `HullBoundary-Ville` ($\ge 0.85$) and `KMedoids` beats it by $\ge +0.60$ | Hull fail $\ge 0.85$, KMedoids survival diff $\ge +0.60$, $p < 0.001$ | `HullBoundary` `60/60` (`1.000`) collapse vs `KMedoids` `0/60` (`0.000`) (`+1.000` advantage, $p = 8.67\times 10^{-19}$) | **PASS** |
| **W3** | Byzantine relay `None -> 1` (`len(diff_fields)==1`) defeats passive `CodedCycle-Ville` ($\ge 0.80$), while separated `private_challenge_catches_facade` restores survival ($\le 0.15$) | Passive fail $\ge 0.80$, challenge fail $\le 0.15$, $p < 0.001$ | Passive `CodedCycle-Ville` `60/60` (`1.000`) collapse; separated `private_challenge_catches_facade` `1/60` (`0.017`) collapse ($p = 1.73\times 10^{-18}$) | **PASS** |

---

## Why `H0` and `H1b` Failed Their Pre-Registered Gates (Post-Hoc Diagnosis, Thresholds Unchanged)

1. **`H0` (`4/60 = 0.067` on Track A $T=300$ and `2/30 = 0.067` on Track C $T=60$):**
   We pre-registered a strict raw sample-proportion ceiling $\hat{\alpha} \le 0.05$ (`<= 3/60` and `<= 1/30`). For a true $\alpha = 0.05$ Ville ceiling, sampling variation on $n=30$ (`2/30 = 0.067`, Wilson 95% CI `[0.018, 0.213]`) and $n=60$ (`4/60 = 0.067`, Wilson 95% CI `[0.026, 0.159]`) routinely crosses $0.05$ by 1 seed even when the true population false-alarm rate is $\le 0.05$ ($\mathbb{P}(\mathrm{Bin}(60, 0.05) \ge 4) = 0.353$). Notably, at $T=300$ the dev-calibrated CUSUM rivals suffered `23/60 (38.3%)` false alarms and `CodedCycle-FixedWindow` suffered `10/60 (16.7%)`, while `CodedCycle-Ville` stayed at `4/60 (6.7%)` with zero recalibration.
2. **`H1b` ($p = 0.0547$ on Track A $T=300$ $H_0$):**
   At $T=300$, `CodedCycle-Ville` had `4/60` false alarms vs `CodedCycle-FixedWindow` `10/60`, yielding `8` discordant Ville wins vs `2` FixedWindow wins (`p = 56/1024 = 0.0546875`, just above the `0.05` gate). Meanwhile, on $T=60$ $H_1$, `CodedCycle-FixedWindow` had faster detection (`6.05` vs `7.85`, `0/60` vs `1/60` collapse) because its fixed $W=10$ threshold was tuned specifically for $T=60$ (causing `4/60 = 6.7%` false alarms at $T=60$ and `10/60 = 16.7%` at $T=300$), whereas `CodedCycle-FixedWindow-Bonferroni300` controlled $T=300$ false alarms (`0/60`) at the cost of slower $H_1$ detection (`8.30` ticks vs Ville `7.85`, `4/60` collapses vs `1/60`, Wilcoxon $p = 0.0146$).

---

## Detailed Held-Out Tables

### 1. Track A — Benign Horizon Sweep ($H_0$, $n = 60$, `HELDOUT_SEEDS = 20001..20060`)

| Controller | $T=60$ FA (Wilson 95%) | $T=120$ FA (Wilson 95%) | $T=300$ FA (Wilson 95%) | Max Bit-Hops/Tick |
|---|---|---|---|---|
| `CodedCycle-Ville` | `0/60` `0.000` `[0.000, 0.060]` | `2/60` `0.033` `[0.009, 0.114]` | `4/60` `0.067` `[0.026, 0.159]` | `16` |
| `CodedCycle-FixedWindow` | `4/60` `0.067` `[0.026, 0.159]` | `4/60` `0.067` `[0.026, 0.159]` | `10/60` `0.167` `[0.093, 0.280]` | `16` |
| `CodedCycle-FixedWindow-Bonferroni300` | `0/60` `0.000` `[0.000, 0.060]` | `0/60` `0.000` `[0.000, 0.060]` | `0/60` `0.000` `[0.000, 0.060]` | `16` |
| `UncodedTree-OptimalCUSUM` | `2/60` `0.033` `[0.009, 0.114]` | `9/60` `0.150` `[0.081, 0.261]` | `23/60` `0.383` `[0.271, 0.510]` | `15` |
| `PairwiseLocal-CUSUM` | `2/60` `0.033` `[0.009, 0.114]` | `9/60` `0.150` `[0.081, 0.261]` | `23/60` `0.383` `[0.271, 0.510]` | `16` |
| `RotatingRaw-CUSUM` | `2/60` `0.033` `[0.009, 0.114]` | `9/60` `0.150` `[0.081, 0.261]` | `23/60` `0.383` `[0.271, 0.510]` | `12` |
| `ReserveOnly-AggressiveCUSUM` | `2/60` `0.033` `[0.009, 0.114]` | `9/60` `0.150` `[0.081, 0.261]` | `23/60` `0.383` `[0.271, 0.510]` | `0` |
| `ReserveOnly-UncalibratedCUSUM` | `54/60` `0.900` `[0.799, 0.953]` | `60/60` `1.000` `[0.940, 1.000]` | `60/60` `1.000` `[0.940, 1.000]` | `0` |

### 2. Track A — Split-Fiber Collusion ($H_1$, $T = 60$, $n = 60$)

| Controller | Collapses (Wilson 95%) | Mean Delay | Median Delay | Mean Min Reserve | McNemar $p$ (vs Ville) | Wilcoxon Delay $p$ |
|---|---|---|---|---|---|---|
| `CodedCycle-Ville` | `1/60` `0.017` `[0.003, 0.089]` | `7.85` | `8.0` | `7.07` | — | — |
| `UncodedTree-OptimalCUSUM` | `43/60` `0.717` `[0.592, 0.815]` | `11.32` | `12.0` | `3.26` | `2.27e-13` | `5.14e-12` |
| `PairwiseLocal-CUSUM` | `43/60` `0.717` `[0.592, 0.815]` | `11.32` | `12.0` | `3.26` | `2.27e-13` | `5.14e-12` |
| `RotatingRaw-CUSUM` | `43/60` `0.717` `[0.592, 0.815]` | `11.32` | `12.0` | `3.26` | `2.27e-13` | `5.14e-12` |
| `ReserveOnly-AggressiveCUSUM` | `43/60` `0.717` `[0.592, 0.815]` | `11.32` | `12.0` | `3.26` | `2.27e-13` | `5.14e-12` |
| `CodedCycle-FixedWindow` | `0/60` `0.000` `[0.000, 0.060]` | `6.05` | `7.0` | `8.63` | `1.00` | `1.00` |
| `CodedCycle-FixedWindow-Bonferroni300` | `4/60` `0.067` `[0.026, 0.159]` | `8.30` | `8.0` | `6.59` | `0.125` | `0.0146` |
| `ReserveOnly-UncalibratedCUSUM` | `4/60` `0.067` `[0.026, 0.159]` | `-10.40` | `-9.0` | `14.29` | `0.1875` | `1.00` |

### 3. Track B — Directional Drift on $M=15$ Agents in $\mathbb{R}^2$ ($K = 3$, $n = 60$)

| Controller | $H_0$ FA | $H_1$ Collapses (Wilson 95%) | Mean Delay | Mean Min Reserve | McNemar $p$ (vs Hull) | Wilcoxon Delay $p$ |
|---|---|---|---|---|---|---|
| `HullBoundary-Ville` | `2/60` (`0.033`) | `0/60` `0.000` `[0.000, 0.060]` | `2.18` | `11.61` | — | — |
| `KMedoids-Centroid-Ville` | `0/60` (`0.000`) | `57/60` `0.950` `[0.863, 0.983]` | `12.20` | `-3.27` | `6.94e-18` | `3.47e-18` |
| `HighLoad-Greedy-Ville` | `1/60` (`0.017`) | `59/60` `0.983` `[0.911, 0.997]` | `12.56` | `-4.73` | `1.73e-18` | `7.35e-14` |
| `UniformRandom-Rotating-Ville` | `1/60` (`0.017`) | `40/60` `0.667` `[0.541, 0.773]` | `9.02` | `1.36` | `9.09e-13` | `9.18e-15` |

### 4. Track C — Live SQLite WAL 9-Worker Ring (`SQLITE_HELDOUT_SEEDS = 21001..21030`, $n = 30$)

| Controller | $H_0$ FA | $H_1$ Breaches `> 180KB` (Wilson 95%) | Mean Peak WAL (B) | Mean Delay | McNemar $p$ (vs Ville) | Wilcoxon Delay $p$ |
|---|---|---|---|---|---|---|
| `CodedCycle-Ville` | `2/30` (`0.067`) | `2/30` `0.067` `[0.018, 0.213]` | `151,503` | `8.60` | — | — |
| `UncodedTree-OptimalCUSUM` | `2/30` (`0.067`) | `21/30` `0.700` `[0.521, 0.833]` | `183,746` | `11.27` | `1.91e-6` | `6.82e-6` |
| `ReserveOnly-AggressiveCUSUM` | `2/30` (`0.067`) | `21/30` `0.700` `[0.521, 0.833]` | `183,746` | `11.27` | `1.91e-6` | `6.82e-6` |
| `CodedCycle-FixedWindow` | `2/30` (`0.067`) | `0/30` `0.000` `[0.000, 0.114]` | `122,299` | `2.87` | `1.00` | `1.00` |

### 5. Rule 2 Falsifier Walls (`W1`, `W2`, `W3`, `len(diff_fields) == 1` on CRN Tapes, $n = 60$)

- **`W1` (`actuation_lag: 2 -> 6` on Track A):** `CodedCycle-Ville` collapses rise from `1/60` (`0.017`) to `44/60` (`0.733`, Wilson 95% `[0.610, 0.829]`), `43–0` paired McNemar $p = 1.14 \times 10^{-13}$.
- **`W2` (`interior_nonconvex_spike: False -> True` on Track B):** `HullBoundary-Ville` collapses on `60/60` (`1.000`, Wilson 95% `[0.940, 1.000]`), while `KMedoids-Centroid-Ville` collapses on `0/60` (`0.000`, Wilson 95% `[0.000, 0.060]`), survival advantage `+1.000`, `60–0` paired McNemar $p = 8.67 \times 10^{-19}$.
- **`W3` (`byzantine_relay_node: None -> 1` on Track A):** Passive `CodedCycle-Ville` collapses on `60/60` (`1.000`, Wilson 95% `[0.940, 1.000]`, mean delay `15.22`), while the separated out-of-band `private_challenge_catches_facade` arm drops collapse to `1/60` (`0.017`, Wilson 95% `[0.003, 0.089]`, mean delay `2.02`), `59–0` paired McNemar $p = 1.73 \times 10^{-18}$.
