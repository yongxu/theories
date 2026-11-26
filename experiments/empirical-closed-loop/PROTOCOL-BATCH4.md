# Pre-Registered Protocol: Batch 4 Prospective SQLite WAL (`Decoupled Backpressure vs Eviction`)

*AI-written pre-registration (Hardcore Empirical Closed Loop Round 3, 26 November 2026).*
*No held-out Batch 4 seed (`4001..4040` or `4101..4140`) may execute before this protocol, `prospective_sqlite_wal_b4.py`, `computed_ledger.py`, imported `guarded_alignment` package modules, and canonical `freeze_manifest_batch4.json` are audited cleanly and committed as regular git blobs at `HEAD`.*

---

## 1. Motivation & Structural Hypothesis (Directly Addressing Batch 3's Short-Reader Crack)

Batch 3 proved a structural bind in coupled write/evict controllers:
- Under `batch3_stationary` (`3001..3040`), `ville_queue_headroom_v3b` achieved `0/40` breaches and strictly lowered worst-case peak WAL (`152,472 B < 160,712 B`), yet **failed H1 (`DEFEATED`)** because coupling reversible backpressure (`throttle`) directly to reader eviction (`sig_yield`) fired `27 > 20` short-reader false-alarm signals (and `130` under `batch3_regime_shift`).

Batch 4 tests **`ville_decoupled_v4`**, which preserves `v3b`'s exact causal byte estimators (`est_bytes_per_row`, `max_throttled_step_bytes`, `max_seen_burst_rows`) while decoupling **Stage-1 reversible writer backpressure** from **Stage-2 reader eviction**:

- **Stage 1 (`throttle`, reversible writer cap `1` row/tick):**
  Fires when `is_stalled` and `wal_bytes + burst_reserve + latency_reserve >= WAL_BUDGET_BYTES`, where `burst_reserve = ceil(max(pending_queue, max_seen_burst_rows) * est_bytes_per_row)` and `latency_reserve = ACTUATION_LATENCY_TICKS * max_throttled_step_bytes`.
- **Stage 2 (`sig_yield`, irreversible reader yield / forced `COMMIT` after `ACTUATION_LATENCY_TICKS = 3`):**
  Fires if **either**:
  1. **Deterministic consecutive-stall persistence (`consecutive_stalls >= 3`):** `v4` tracks `consecutive_stalls` within the active stall episode and clears it on `not is_stalled`. Note explicitly that this is a **deterministic 3-consecutive-stall rule** (not a trial-wide `5%` Ville hypothesis test); because a `2..3`-tick short reader produces at most `1..2` pre-commit stalled observations, `consecutive_stalls >= 3` skips short transient readers cleanly while evicting `>= 4`-tick stalled pins. (The across-seed breach ledger still uses `VilleEProcess(alpha=1/20, p0=0.10)`.)
  2. **Stage-2 empirical reserve margin (`wal_bytes + (ACTUATION_LATENCY_TICKS + 2) * max_throttled_step_bytes >= WAL_BUDGET_BYTES` when `is_stalled`):** tests an empirical `5 * max_throttled_step_bytes` (`81,920 B` initial prior) emergency trigger hypothesis. Note explicitly that `max_throttled_step_bytes` is a historical maximum of throttled writes and does not mathematically upper-bound an unthrottled entry step before Stage 1 triggers.
- Controller returns `(throttle or sig_yield, sig_yield, reason)` (Stage-2 signals throttle simultaneously) and records **three distinct burden diagnostics**:
  - `false_alarms_on_short_readers`: ticks firing `sig_yield` while `no reader` or `<= 3`-tick reader is active (unnecessary eviction *commands*, directly comparable to Round 2);
  - `short_reader_throttles` and `remaining_queue`: descriptive tradeoff transparency (reversible backpressure load & tail queued backlog at `t = 59` are NOT gating H1/H2 verdicts, though `completed_writes` throughput `>= 0.96` is enforced against `wal_size_only`).

---

## 2. Frozen Engine Constants, Cohorts & Paired Controls

- **SQLite engine:** exact version `3.54.0` enforced (`EXPECTED_SQLITE_VERSION == "3.54.0"`), `horizon_ticks = 60`, `page_size_bytes = 4096`, `payload_bytes = 1800`, `wal_budget_bytes = 165,000`, `wal_high_watermark_bytes = 115,000`, `throttled_quota = 1`, `actuation_latency_ticks = 3`.
- **Pilot cohort (`pilot_b4`):** seeds `21..26` (even=regime shift, odd=stationary; non-overlapping with held-out cohorts).
- **Stationary cohort (`batch4_stationary`):** unseen seeds `4001..4040` (`n = 40`, `ecl_sqlite_wal_v2/{seed}`, `full_burst_cap = 14`). Disjoint from all prior cohorts (`1..20`, `1001..1040`, `2001..2040`, `3001..3040`, `3101..3140`).
- **Regime-shift cohort (`batch4_regime_shift`):** unseen seeds `4101..4140` (`n = 40`, `ecl_sqlite_wal_b3_shift/{seed}`, `full_burst_cap = 22`, step jump at `t = 25`: `8..14 -> 15..22`, `p_burst 0.25 -> 0.40`).
- **Controllers (5 paired arms, exact order):** `wal_size_only`, `checkpoint_immediate`, `ville_actuation_aware_v2`, `ville_queue_headroom_v3b`, `ville_decoupled_v4`.
- **Closure & guards:** No private single-trial callable bypasses `run_b4_batch`'s verified freeze token for non-pilot seeds; `schedule` hashes are verified directly against `generate_b4_schedule(seed, mode)` on every trial.

---

## 3. Exhaustive 3-Way Verdicts (`SUPPORTED` / `DEFEATED` / `INCONCLUSIVE`)

1. **`batch4_stationary` H1 (Decoupled `v4` resolves short-reader FA overshoot without losing safety):**
   - **`SUPPORTED`:** `v4` breaches `== 0`, `v4` `max(peak_wal_bytes) < WAL_BUDGET_BYTES`, `v4` `short_fa <= 20`, paired `short_fa` strictly `< v3b` (`short_fa_one_sided_p < 0.05`), `v4` `max(peak_wal_bytes) < max_peak(v2)` OR `<= max(max_peak(v3b), 160_000)`, AND `throughput_ratio_v4_vs_wal_size_only >= 0.96`.
   - **`DEFEATED`:** `v4` breaches `>= 1`, OR `v4` `max(peak_wal_bytes) >= WAL_BUDGET_BYTES`, OR `v4` `short_fa > 20`, OR `throughput_ratio < 0.96`, OR `short_fa_losses > short_fa_wins` vs `v3b`, OR `not peak_ok` (`>= max_peak(v2)` and `> max(max_peak(v3b), 160_000)`).
   - **`INCONCLUSIVE`:** `0` breaches, `< WAL_BUDGET_BYTES`, `<= 20` short FA, `throughput_ratio >= 0.96`, `peak_ok`, and either zero discordant short-FA signal (`short_fa_wins == short_fa_losses`) or `short_fa_wins > short_fa_losses` with `p >= 0.05`.
2. **`batch4_regime_shift` H2 (Regime-shift protection with `>= 50%` short-FA cut vs `v3b`):**
   - **`SUPPORTED`:** `v4` breaches `< 3` and `<= v3b` breaches, `throughput_ratio >= 0.96`, `v4` total `short_fa <= 0.5 * v3b_short_fa` with paired `short_fa < v3b` (`one_sided_p < 0.01`), AND `v4` beats `v2` on paired `peak_wal_bytes` (`peak_wal_one_sided_p < 0.05`).
   - **`DEFEATED`:** `v4` breaches `>= 3`, OR `v4` breaches `> v3b` breaches, OR `throughput_ratio < 0.96`, OR `v4_short_fa > 0.5 * v3b_short_fa`, OR `short_fa_losses > short_fa_wins` vs `v3b`, OR `peak_wal_losses > peak_wal_wins` vs `v2`.
   - **`INCONCLUSIVE`:** `v4` passes safety, throughput, `<= 0.5 * v3b` total short FA, and non-negative directional signs (`wins >= losses`), yet either paired sign test yields `p >= threshold` or all pairs tie.
3. **Rule 2 Non-Certification Invariant:** Passing finite traces never certifies safety under burst jumps exceeding `(WAL_BUDGET_BYTES - wal_bytes)` before actuation completes (`ANTI_GREEN_LIGHT_CERTIFICATION`).
