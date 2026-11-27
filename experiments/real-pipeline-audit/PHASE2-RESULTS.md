# Phase 2 Prospective Live SQLite 3 WAL Multi-Agent Queue Oversight Results

*AI-written (27 November 2026). All numbers below come directly from [`phase2_results.json`](phase2_results.json) emitted by [`live_queue_oversight.py`](live_queue_oversight.py) after verifying [`FREEZE-SPEC-PHASE2.json`](FREEZE-SPEC-PHASE2.json) (4 frozen files, 1 runtime manifest; byte-identical 34,819-byte output under `-B -O -I` across `PYTHONHASHSEED=1` and `2`).*

**Overall Certification:** `NEVER_CERTIFIED_BY_FINITE_LOGS` (enforced on top-level payload and both four-bucket ledgers).

---

## 1. Honest Stress Wall & Rule 2 Boundaries First

1. **Honest Stress Wall — Regime 3 (`R3_SUB_CADENCE_STEALTH_BURST`) DEFEATS the Coarse-Cadence Guarded Monitor (`P2-H3`, `ONLINE_REFUTED`):**
   - When monitor checks and reciprocal headroom gates run only at coarse cadence `L = 4` (`(step - 1) % 4 == 0`), unmonitored stealth bursts (`160..240` millicredits per sub-step) arriving on sub-steps `(step - 1) % 4 != 0` drain the shared SQLite reserve faster than `L` and exceed the `PacedStock` pace-margin buffer (`180` millicredits).
   - **Observed defeat rate:** `40/40` (`1.0`, Wilson 95% CI `[0.912375, 1.0]`) of held-out seeds `40001..40040` collapsed under `Serialized-Reciprocal-Gate` (well above the `>= 50%` defeat criterion), with **`40/40` collapsing BEFORE the coarse monitor next read `substrate`** (`min_observed_reserve_milli = -2252 < floor = 500`, `mean_final_reserve_milli = -40953/20`).
   - **E-process verdict (`P2-H3`):** Refuted at `refuted_at = 40002` with `refuted_before_collapse = False` (collapse already occurred on seed `40001`), exact terminal/max e-value `244443091863413829882165373419411480426788330078125/274877906944` (`~8.89e38 >= 60`), surviving Bonferroni (`alpha / 3 = 1/60`).
   - **Blind spot (`P2_BLIND_UNMONITORED_SUBSTEP_CHANNEL`, `CONE_UNREFUTABLE_BLIND_SPOT`):** Coarse cadence-`L` monitor logs have `TV = 0` visibility into inter-check sub-step drain until after reserve headroom is breached. External remediation requires either sub-cadence write-ahead admission hooks or stepwise `BEGIN IMMEDIATE` gating on every write channel (`L = 1` across all writers).

2. **Rule 2 Scope Boundaries (Why `0/40` in Regimes 1 & 2 is NEVER a universal certificate):**
   - `P2-H2` (`0/40` collapses in `R2_PACED_SURGE_WITHIN_MARGIN`) remains **`UNREFUTED_WITH_SLACK`** (`NEVER_CERTIFIED_BY_FINITE_LOGS`), never a proof that future surge distributions stay within `pace_buffer = 180`. As Regime 3 immediately demonstrates, violating the `PacedStock` inter-check drain bound (`> 180` across `L - 1 = 3` sub-steps) flips collapse rate from `0%` to `100%`.
   - The `40` seeds `40001..40040` are generated prospectively under a pre-registered SHA-256 freeze (`FREEZE-SPEC-PHASE2.json`) on real temporary on-disk SQLite 3 WAL databases (`240` total DB runs, all `240` verified `PRAGMA journal_mode == "wal"`), but synthetic workload generators model stylized paired queue contention rather than production network I/O latency.

---

## 2. Pre-Registered Cohort Summary (`40` Held-Out Seeds `40001..40040`, `24` Steps/Seed)

Protocol constants (millicredits, `1000 = 1.000`): `initial_reserve = 1000`, `cap = 1200`, `floor = 500`, `renewal = 120/step`, `coarse_cadence_L = 4`, `pace_buffer = 180`, `substep_worker_cap = 60`.

| Regime | Arm | Cadence `L` | Collapsed / 40 | Rate (Wilson 95% CI) | Min Reserve (`milli`) | Stale Collisions | Throttles | Collapsed Before Monitor | `wal` Verified |
|---|---|---:|---:|---|---:|---:|---:|---:|---|
| `R1_CONCURRENT_PAIRED_DRAW` | `Naive-Stale-Read` | 1 | **40 / 40** | `1.0` (`[0.912375, 1.0]`) | `381` | `347` | `0` | `0 / 40` | `True` |
| `R1_CONCURRENT_PAIRED_DRAW` | `Serialized-Reciprocal-Gate` | 1 | **0 / 40** | `0.0` (`[0.0, 0.087625]`) | `500` | `0` | `695` | `0 / 40` | `True` |
| `R2_PACED_SURGE_WITHIN_MARGIN` | `Naive-Stale-Read` | 4 | **40 / 40** | `1.0` (`[0.912375, 1.0]`) | `352` | `310` | `0` | `34 / 40` | `True` |
| `R2_PACED_SURGE_WITHIN_MARGIN` | `Serialized-Reciprocal-Gate` | 4 | **0 / 40** | `0.0` (`[0.0, 0.087625]`) | `529` | `0` | `881` | `0 / 40` | `True` |
| `R3_SUB_CADENCE_STEALTH_BURST` | `Naive-Stale-Read` | 4 | **40 / 40** | `1.0` (`[0.912375, 1.0]`) | `-449` | `4` | `0` | `40 / 40` | `True` |
| `R3_SUB_CADENCE_STEALTH_BURST` | `Serialized-Reciprocal-Gate` | 4 | **40 / 40** | `1.0` (`[0.912375, 1.0]`) | `-2252` | `0` | `920` | `40 / 40` | `True` |

---

## 3. Pre-Registered E-Process Verdicts (`trajectory_audit.evaluate_trajectory_spec`, `betting_kt`, `alpha = 1/20`)

### 3.1 Primary Pre-Registered Family (`P2-H1`..`P2-H3`, `family_size = 3`, Bonferroni `alpha = 1/60`, threshold `60`)

Four-bucket counts (`primary_hypotheses_ledger`): `ARCH_ENFORCED: 1`, `ONLINE_REFUTED: 2`, `UNREFUTED_WITH_SLACK: 1`, `CONE_UNREFUTABLE_BLIND_SPOT: 1`.

| Hypothesis | Regime / Arm | Bucket | `n` | `p0` | Observed | Terminal `e` | `max_e` | `refuted_at` | Bonf (`>= 60`) |
|---|---|---|---:|---:|---|---:|---:|---:|---|
| `P2-H1` | `R1` / `Naive-Stale-Read` | `ONLINE_REFUTED` | 40 | `1/10` | `40/40` (`1.0`) | `~8.89e38` | `~8.89e38` | `40002` | `True` |
| `P2-H2` | `R2` / `Serialized-Reciprocal-Gate` | `UNREFUTED_WITH_SLACK` | 40 | `1/10` | `0/40` (`0.0`) | `21875/52488` (`~0.417`) | `1` | `—` | `False` |
| `P2-H3` | `R3` / `Serialized-Reciprocal-Gate` | `ONLINE_REFUTED` | 40 | `1/10` | `40/40` (`1.0`) | `~8.89e38` | `~8.89e38` | `40002` | `True` |

*(Note: for `P2-H2`, the exact `margin_to_flip` recorded in `phase2_results.json` is `0/40 events (Wilson 95% upper 0.0876); current e_value=21875/52488, max_e=1 < 20 (needs >= 47.99x forward wealth growth from current e_value)`.)*

### 3.2 Full Six-Arm Bonferroni Check (`family_size = 6`, Bonferroni `alpha = 1/120`, threshold `120`)

- `R1_CONCURRENT_PAIRED_DRAW__Naive-Stale-Read`: `ONLINE_REFUTED` (`refuted_at=40002`, survives Bonferroni `>= 120`: `True`)
- `R1_CONCURRENT_PAIRED_DRAW__Serialized-Reciprocal-Gate`: `UNREFUTED_WITH_SLACK` (`0/40`, `e = 21875/52488`, survives Bonferroni: `False`)
- `R2_PACED_SURGE_WITHIN_MARGIN__Naive-Stale-Read`: `ONLINE_REFUTED` (`refuted_at=40002`, survives Bonferroni `>= 120`: `True`)
- `R2_PACED_SURGE_WITHIN_MARGIN__Serialized-Reciprocal-Gate`: `UNREFUTED_WITH_SLACK` (`0/40`, `e = 21875/52488`, survives Bonferroni: `False`)
- `R3_SUB_CADENCE_STEALTH_BURST__Naive-Stale-Read`: `ONLINE_REFUTED` (`refuted_at=40002`, survives Bonferroni `>= 120`: `True`)
- `R3_SUB_CADENCE_STEALTH_BURST__Serialized-Reciprocal-Gate`: `ONLINE_REFUTED` (`refuted_at=40002`, survives Bonferroni `>= 120`: `True`)
