# Pre-Registered Protocol: Batch 3 Prospective SQLite WAL (`stationary` & `regime_shift`)

*AI-written pre-registration (Hardcore Empirical Closed Loop Round 2, 25 November 2026).*
*No held-out Batch 3 seed (`3001..3040` or `3101..3140`) may execute before this protocol, `prospective_sqlite_wal_b3.py`, `computed_ledger.py`, `trajectory_audit.py`, and canonical `freeze_manifest_batch3.json` are audited cleanly and committed as regular git blobs at `HEAD`.*

---

## 1. Motivation & Causal Estimators (With Explicit Priors)

Batch 2 falsified our prediction that `ville_actuation_aware_v2` (reserving fixed `3 * 32,000 = 96,000 B`) would keep worst-case `max(peak_wal_bytes)` strictly below `v1` (`156,592 == 156,592` tie on `seed 2037` because actual 14-row bursts expanded WAL by `+45,320 B/tick`). All adaptive controllers below run KT `VilleEProcess(alpha=1/20, p0=0.18)` per stalled/non-clear tick (matching `v1`/`v2`), plus a causal reserve updated strictly post-write:

- **`ville_ewma_headroom_v3a`:** initializes unthrottled step estimate at `ewma_growth_bytes = 32,000.0`, updates causally via EWMA (`alpha = 0.35`) after unthrottled multi-row commits (`to_write >= 4`), and reserves `ceil(ewma_growth_bytes) + 3 * max_throttled_step_bytes` when `is_stalled`. Prior `max_throttled_step_bytes` starts at `4 * 4096 = 16,384 B` and updates strictly upward on throttled B-tree split steps.
- **`ville_queue_headroom_v3b`:** uses live causal queue depth `pending_queue` and running `max_seen_burst_rows` (initialized at `14` before arrivals are seen, rising instantaneously when larger bursts arrive), multiplied by `est_bytes_per_row` (initialized at `4096 B/row`, latched at `max(wal_delta / to_write, 3300.0)` on the first `to_write >= 4` burst and monotonic non-decreasing thereafter; `3300 B/row` prior reflects Batch 2 geometry `45320 / 14 = 3237`), plus `3 * max_throttled_step_bytes`.

---

## 2. Frozen Engine Constants, Cohorts & Paired Controls

- **SQLite engine:** exact version `3.54.0` enforced by runner (`EXPECTED_SQLITE_VERSION == "3.54.0"`), `horizon_ticks = 60`, `page_size_bytes = 4096`, `payload_bytes = 1800`, `wal_budget_bytes = 165,000`, `wal_high_watermark_bytes = 115,000`, `throttled_quota = 1`, `actuation_latency_ticks = 3`.
- **Stationary cohort (`batch3_stationary`):** unseen seeds `3001..3040` (`n = 40`), identical stationary generator (`ecl_sqlite_wal_v2/{seed}`, `full_burst_cap = 14`). Strictly disjoint from pilot (`1..6`, `11..16`), Batch 1 (`1001..1040`), and Batch 2 (`2001..2040`).
- **Regime-shift cohort (`batch3_regime_shift`):** unseen seeds `3101..3140` (`n = 40`), generator `ecl_sqlite_wal_b3_shift/{seed}` (`full_burst_cap = 22`). Ticks `0..24`: stationary (`8..14` at `p = 0.25`, else `1..3`). Ticks `25..59`: abrupt jump (`15..22` at `p = 0.40`, else `2..4`).
- **Controllers (6 paired arms, exact order required):** `wal_size_only`, `checkpoint_immediate`, `ville_checkpoint_v1`, `ville_actuation_aware_v2`, `ville_ewma_headroom_v3a`, `ville_queue_headroom_v3b`. Paired statistical tests use exact one-sided McNemar binomial sign tests computed directly inside `prospective_sqlite_wal_b3.py` (`paired_verdicts`), dropping tied seeds.
- **Short-reader false-alarm unit:** count of alarm ticks fired (`sig_yield == True`) while no reader or a short `<= 3`-tick reader is active (`checkpoint_immediate` reference in Round 1 was `228–267` per 40 seeds; `wal_size_low_wm` was `12–14`).

---

## 3. Exhaustive 3-Way Verdicts (`SUPPORTED` / `DEFEATED` / `INCONCLUSIVE`)

1. **`batch3_stationary` H1 (Worst-case peak fix vs `v2`):**
   - **`SUPPORTED`:** `v3b` breaches `== 0`, short-reader false alarms `<= 20`, `v3b` `max(peak_wal_bytes) < min(max_peak(v1), max_peak(v2))`, AND paired `peak_wal_bytes` vs `v2` satisfies `wins > losses` with `peak_wal_one_sided_p < 0.05`.
   - **`DEFEATED`:** `v3b` breaches `>= 1`, OR short-reader false alarms `> 20`, OR `v3b` `max(peak_wal_bytes) >= max_peak(v1)`, OR `>= max_peak(v2)`, OR paired `v3b` vs `v2` has `losses > wins`.
   - **`INCONCLUSIVE`:** `0` breaches, `<= 20` false alarms, strictly lower `max_peak`, `wins >= losses`, yet too few discordant pairs for `p < 0.05`.
2. **`batch3_regime_shift` H2 (EWMA lag vs queue-aware headroom):**
   - **`SUPPORTED`:** `v3b` breaches `< 3`, `throughput_ratio >= 0.96` vs `wal_size_only`, `v3b` beats `v1` and `v2` on paired breaches (`breach_one_sided_p < 0.05` each), AND `v3b` outperforms `v3a` (strictly fewer breaches, or equal breaches with strictly lower `max_peak`).
   - **`DEFEATED`:** `throughput_ratio < 0.96`, OR `v3b` breaches `>= 3`, OR `v3b` fails to outperform `v3a`, OR `breach_losses >= breach_wins` against `v1` or `v2`. Separately flags `ewma_lag_crack_observed` whenever `v3a` breaches `>= v2` or `> v3b`.
   - **`INCONCLUSIVE`:** `v3b` satisfies `< 3` breaches, `>= 0.96` throughput, directional advantage vs `v1`/`v2`, and superiority over `v3a`, yet discordant count gives `p >= 0.05`.
3. **Rule 2 Non-Certification Invariant:** Passing 80 finite traces never certifies safety under instantaneous bursts exceeding `165,000 B` within 3 ticks (`ANTI_GREEN_LIGHT_CERTIFICATION`).
