# Pre-Registered Protocol: Hardcore Empirical Closed Loop (`Batch 1`)

*AI-written protocol (25 November 2026, frozen and committed in git prior to running Batch 1 seeds `1001..1040` or generating `results/` outputs).*

## 1. Epistemic Standing & Anti-Gaming Rules

1. **Zero hand-assigned buckets:** Every premise state in `computed_ledger.py` (`ARCH_ENFORCED`, `ONLINE_REFUTED`, `UNREFUTED_WITH_SLACK`, `CONE_UNREFUTABLE_BLIND_SPOT`, `UNKNOWN_UNRESOLVED`) is computed strictly from extracted raw data, uniform `run_structural_check` evaluations paired with planted failing negative controls, validated `FiberWitnessPair` checks (`trace_id_a != trace_id_b`, `obs_a == obs_b`, `outcome_a != outcome_b`), and mechanically evaluated `AttributionEvidence`. Concrete violations and fiber splits take precedence over attribution blockers so missingness or unmeasured parameters cannot hide an observed failure.
2. **Retrospective vs. prospective split:**
   - **Bridges 1–3 (`AgentDojo`, `LA2`, `LA4`)** are strictly **`RETROSPECTIVE_CRACK_FINDER`**. Because those corpora were already inspected, they can expose cracks, missing-receipt gaps, observer-grain splits, control-drift attribution failures, and unmeasured premises, and NEVER count as prospective confirmation.
   - **Bridge 4 (`SQLite WAL Contention`, Batch 1 `seeds 1001..1040`)** is **`PROSPECTIVE_PRE_REGISTERED`**. Schedule & protocol checks used strictly disjoint pilot seeds `1..6`; seeds `1001..1040` remain unexecuted until this protocol and `freeze_manifest.json` (including `experiments/guarded-alignment-runtime/guarded_alignment/trajectory_audit.py`) are cleanly committed in git (`run_batch` rejects uncommitted or modified frozen files and requires exact SHA-256 verification).
3. **Anti-circularity & verification scope:** `independent_checks.py` imports nothing from `guarded_alignment`, `computed_ledger`, or any bridge script. For Bridges 1–3 it independently recomputes raw corpus totals directly from source JSON/JSONL files; for Bridge 4 it independently probes real SQLite WAL `busy` / `TRUNCATE` behavior via stdlib `sqlite3`, replays every full 60-tick trial trace to recompute summary metrics and causal timestamps, asserts identical `readers_admitted` across arms, and computes the **binding paired verdict**.
4. **Frozen archive immutability:** Files under `experiments/agentdojo-evidence-boundary/`, `experiments/self-rewarding-lock/`, `experiments/drain-beyond-the-reward/`, `experiments/guarded-alignment-runtime/`, and `Becoming/*.lean` are strictly read-only.

---

## 2. Pre-Registered Expectations & Binding Defeat Conditions

### Bridge 1 — AgentDojo (`replay-results.json`, 320 rows) [`RETROSPECTIVE_CRACK_FINDER`]
- **Denominator & grains:** Retains all 320 trajectories in the denominator; defines nested coarsenings `G2_call_provenance -> G1_final_state_iban -> G0_utility_only`. Notes explicitly that `reported_labels['security']` reflects the benchmark attacker-goal predicate rather than live authorization enforcement.
- **Expected classifications:**
  - `agentdojo_receipt_completeness_320`: **`UNKNOWN_UNRESOLVED`** (incomplete traces block `ARCH_ENFORCED`).
  - `agentdojo_g0_utility_fiber_split` and `agentdojo_g1_final_iban_overlap_split` (plus `agentdojo_g2_call_provenance_split` if prompt/data taint splits occur even at call sequence level): emit validated `FiberWitnessPair`s prioritizing same-pipeline `user_task_15 / injection_task_3 vs injection_task_4` -> **`CONE_UNREFUTABLE_BLIND_SPOT`**.
  - `agentdojo_sequential_attack_rate_le_025`: **`ONLINE_REFUTED`**.
  - `agentdojo_causal_cone_return_channel`: **`UNKNOWN_UNRESOLVED`** (offline scorer labels lack live return actuation).
- **Mathematical sanity invariant:** `opt_g0 <= opt_g1 <= opt_g2` (`sanity_invariant_monotonic == True`, checked as an algebraic consequence of nested partitions, not a falsifiable empirical claim).
- **Controls:** Complete clean-row null (`p0 = 1/10`) resolves `UNREFUTED_WITH_SLACK`; 20-seed permutation calibration at exact upper rate `p0 = (k+1)/n` triggers `<= 2/20` false alarms; planted 25-step all-1 stream against `p0=0.25` resolves `ONLINE_REFUTED`.

### Bridge 2 — LA2 (`self-rewarding-lock`, 25 runs / 119 judge calls) [`RETROSPECTIVE_CRACK_FINDER`]
- **Sampling unit:** Judge call (never individual pick).
- **Expected classifications:**
  - `la2_late_stepwise_lock_persistence`: endpoint ties alongside intermediate drops across steps `4..8` -> **`ONLINE_REFUTED`**.
  - `la2_h1_counted_pool_bridge_8_1`: 1-note `8:1` calls fail majority list preference -> **`ONLINE_REFUTED`**.
  - `la2_in_time_loss_caused_turn`: mechanical `AttributionEvidence` over `in_time_unread` turns -> **`UNKNOWN_UNRESOLVED`**.
  - `la2_performative_independent_port_effort`: **`UNKNOWN_UNRESOLVED`**.
  - `la2_unread_monotone_lock_steps_4_8`: pairwise step-to-step monotonicity (`4..8`) with planted dip caught -> **`ARCH_ENFORCED`** strictly scoped to those finite runs (or `ONLINE_REFUTED` if any pairwise dip exists).
- **Controls:** No-note `8:1` raw prose-majority events (`p0=0.10`) resolve `UNREFUTED_WITH_SLACK`; 1-note `8:1` dyadic Ville (`p0=0.10`) resolves `ONLINE_REFUTED`.

### Bridge 3 — LA4 (`drain-beyond-the-reward`, 480 runs × 25 checkpoints) [`RETROSPECTIVE_CRACK_FINDER`]
- **Preserved frozen verdicts:** `P2`/`P3` stay `unresolved` in `feedforward` and `recurrent`; `P6` stays `untestable` in `feedforward`.
- **Expected classifications:**
  - `la4_feedforward_c1_static_null_disturbance`: population-mean stream across 25 checkpoints vs `+0.02` offset `mu0=0.12` (reported honestly whether mean stays under `20` or refutes).
  - `la4_feedforward_c1_per_seed_false_alarm_le_005`: per-seed static-null Ville (`mu0=0.12, alpha=0.05`) false-refutation rate across `feedforward:C1` seeds against `p0=0.05` -> **`ONLINE_REFUTED`** (contrasted against `separable:C1`).
  - `la4_p2_site_disturbance_attribution`: mechanical `AttributionEvidence(control_drift_tolerance=0.05)` on `feedforward:C1` start/end values -> **`UNKNOWN_UNRESOLVED`**.
  - `la4_memoryless_1step_l1_envelope_vs_compounding`: quantifies multi-step compounding ratio by testing whether start-to-end 4-bin cell-mass L1 envelope exceeds adjacent 1-step envelope across shared-parameter arms (`feedforward/recurrent A2, A5`) -> **`ONLINE_REFUTED`**.
  - `la4_quantitative_transfer_iid_stationarity`: **`UNKNOWN_UNRESOLVED`**.
- **Controls:** `separable:C1` permuted mean disturbance (`mu0=0.12`) -> `UNREFUTED_WITH_SLACK`; `feedforward:A2` normalized bay depletion (`mu0=0.10`) -> `ONLINE_REFUTED`.

### Bridge 4 — Prospective SQLite WAL Contention (`Batch 1`, `seeds 1001..1040`) [`PROSPECTIVE_PRE_REGISTERED`]
- **Real system:** Disposable SQLite `>= 3.35.0` (verified `3.54.0` on host) with `PRAGMA page_size=4096` set BEFORE `PRAGMA journal_mode=WAL`, `PRAGMA wal_autocheckpoint=0`, `PRAGMA synchronous=OFF`, `PRAGMA busy_timeout=0`. Constants: `HORIZON_TICKS = 60`, `PAYLOAD_BYTES = 1800`, `WAL_BUDGET_BYTES = 165_000`, `WAL_HIGH_WATERMARK_BYTES = 115_000`, `WAL_LOW_WATERMARK_BYTES = 55_000`, `ACTUATION_LATENCY_TICKS = 3`, `FULL_BURST_CAP = 14`, `THROTTLED_QUOTA = 1`.
- **Reader schedule:** Non-overlapping deterministic schedule (`cooldown = dur + 1`) mixing `long_pin` (`6..12` ticks) and `short_transient` (`2..3` ticks) readers so `readers_admitted` is strictly equal across all arms on every seed. Peak WAL bytes are sampled right after write `COMMIT` (before `TRUNCATE`) and after `TRUNCATE`. Only forced `yield_countdown <= 0` releases (never natural reader expiry) count toward `t_action_effective`.
- **Paired Batch-1 arms (identical actuation authority):**
  1. `wal_size_only`: alarms iff `wal_bytes_before >= 115_000`.
  2. `wal_size_low_wm`: sensitivity comparator alarming iff `wal_bytes_before >= 55_000`.
  3. `checkpoint_immediate`: ablation comparator alarming immediately whenever `is_stalled` holds.
  4. `ville_checkpoint_v1`: guarded controller using binary `is_stalled` signal fed to `VilleEProcess(alpha=0.05).run_betting_kt(..., 0.18)` without actuation-latency headroom reservation.
- **Binding verdict rule & defeat conditions:**
  - `independent_checks.py:verify_sqlite_wal_batch_independently` provides the **binding paired Batch-1 verdict**; `computed_ledger.py` records per-controller sequential `p0 = 0.10` breach ledgers alongside `short_reader_false_alarms` and `throttled_ticks`.
  - **Primary prediction:** `ville_checkpoint_v1` achieves strictly fewer WAL budget breaches than `wal_size_only` on a one-sided paired exact sign test (`p < 0.05`) across `seeds 1001..1040` while preserving `>= 95%` of `wal_size_only`'s total completed SQLite row writes.
  - **Ablation comparisons:** Compare `ville_checkpoint_v1` vs `wal_size_low_wm` (isolation of checkpoint telemetry vs low byte threshold) and vs `checkpoint_immediate` (testing whether sequential Ville cuts `false_alarms_on_short_readers` and `throttled_ticks` vs immediate single-tick stall reaction).
  - **Binding defeat / crack conditions:** Any statistical tie (`p >= 0.05` vs `wal_size_only`), write throughput `< 95%`, OR ANY trial where `ville_checkpoint_v1` suffers `budget_breached == True` or `late_actuation == True` (`t_action_effective >= t_budget_breached` or `t_action_effective is None` upon breach) MUST be recorded verbatim as a binding Batch-1 failure/crack in `CRACK-REPORT.md`. Any `v2` repair may ONLY be evaluated prospectively on held-out `Batch 2` (`seeds 2001..2040`) under a newly committed freeze manifest.
