# Pre-Registered Protocol: Held-Out Prospective Validation (`Batch 2`, `seeds 2001..2040`)

*AI-written protocol (25 November 2026, frozen and committed cleanly in git prior to executing held-out Batch 2 `seeds 2001..2040` or generating `results/batch2_sqlite_wal.json`).*

## 1. Disjointness, Freeze Integrity & Engine Parity

1. **Out-of-sample split:** Batch 2 evaluates ONLY held-out seeds `2001..2040`, strictly disjoint from pilot seeds `1..6` and Batch 1 exploration/crack-finding seeds `1001..1040` (enforced programmatically in `prospective_sqlite_wal.py:_verify_freeze_and_git`).
2. **Git-anchored freeze:** `_verify_freeze_and_git` checks SHA-256 digests of this protocol, `freeze_manifest_batch2.json`, all empirical-loop Python modules, `EmpiricalLoopCracks.lean`, and read-only `experiments/guarded-alignment-runtime/guarded_alignment/trajectory_audit.py`, and aborts if any listed file or manifest is dirty or uncommitted in git.
3. **Engine & actuation parity:** All five controllers face the exact same disposable SQLite `3.54.0` WAL setup (`PRAGMA page_size=4096` set before `PRAGMA journal_mode=WAL`, `PRAGMA wal_autocheckpoint=0`, `PRAGMA synchronous=OFF`, `PRAGMA busy_timeout=0`), identical non-overlapping `long_pin` (`6..12`) + `short_transient` (`2..3`) reader schedule (`readers_admitted` asserted equal across all arms per seed), pre-`TRUNCATE` OS `-wal` peak sampling, `HORIZON_TICKS = 60`, `WAL_BUDGET_BYTES = 165_000`, `FULL_BURST_CAP = 14`, `THROTTLED_QUOTA = 1`, and `ACTUATION_LATENCY_TICKS = 3`.

---

## 2. Controllers Under Test (Driving Mechanism: Batch 1 Seed `1021` `168`-Byte Margin Crack)

1. `wal_size_only`: alarms iff `wal_bytes_before >= 115_000`.
2. `wal_size_low_wm`: alarms iff `wal_bytes_before >= 55_000`.
3. `checkpoint_immediate`: alarms immediately whenever `is_stalled` holds.
4. `ville_checkpoint_v1`: Batch 1 guarded controller (KT Ville `p0=0.18, alpha=0.05` on binary `is_stalled`), without actuation-latency headroom reservation.
5. `ville_actuation_aware_v2`: `v2` loop-back controller preserving Ville sequential filtering on low-WAL / short transient readers while reserving `ACTUATION_RESERVE_BYTES = ACTUATION_LATENCY_TICKS * 32_000 = 96_000` bytes (`wal_bytes_before >= 69_000` while `is_stalled`).

---

## 3. Pre-Registered Batch 2 Predictions & Binding Defeat Conditions

Verdicts are computed without circularity by `independent_checks.py:verify_sqlite_wal_batch_independently` via full 60-tick trace replay:

1. **Primary 1 (vs. `wal_size_only`):** `ville_actuation_aware_v2` achieves strictly fewer WAL budget breaches than `wal_size_only` on a one-sided paired exact sign test (`one_sided_p < 0.05`) while maintaining `write_throughput_ratio >= 0.95`.
2. **Primary 2 (vs. `ville_checkpoint_v1` — directly testing the Batch 1 crack fix):** `ville_actuation_aware_v2` achieves:
   - Strictly lower worst-case `max(peak_wal_bytes)` across the 40 seeds than `ville_checkpoint_v1`;
   - Less than or equal breach count (`breaches_v2 <= breaches_v1`); and
   - Strictly lower paired `peak_wal_bytes` (`peak_wal_one_sided_p < 0.05`).
3. **Ablation 3 (vs. `checkpoint_immediate` and `wal_size_low_wm`):** `ville_actuation_aware_v2` achieves strictly fewer `false_alarms_on_short_readers` and strictly fewer `throttled_ticks` than `checkpoint_immediate`, AND `false_alarms_on_short_readers <= wal_size_low_wm`.
4. **Binding defeat rule:** Failure of ANY condition in Primary 1, Primary 2, Ablation 3, OR ANY single `budget_breached == True` / `late_actuation == True` for `ville_actuation_aware_v2` across `seeds 2001..2040` MUST be reported verbatim in `RESULTS.md` and cannot be hidden or re-tuned on Batch 2 seeds.
