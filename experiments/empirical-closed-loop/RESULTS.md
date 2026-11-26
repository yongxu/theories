# Hardcore Empirical Closed-Loop Results

*AI-written empirical synthesis (25 November 2026). No frozen corpus (`agentdojo-evidence-boundary`, `self-rewarding-lock`, `drain-beyond-the-reward`), `guarded-alignment-runtime`, or core `Becoming/*.lean` module was modified. Prospective SQLite WAL runner code (`prospective_sqlite_wal.py`) and saved prospective batch JSONs (`batch1_sqlite_wal.json` at `1e6f940bd`, `batch2_sqlite_wal.json` at `2e7347479`) remain unchanged from their frozen runs; post-audit hardening updated `independent_checks.py`, `computed_ledger.py`, `bridge_la4.py`, `EmpiricalLoopCracks.lean`, tests, and reports.*

---

## 1. Honest Verdict & Binding Defeats First

This closed loop was structured so empirical data and machine-checked proofs could falsify controller hypotheses rather than confirm them circularly:

1. **Batch 2 Binding Partial Defeat on `max(peak_wal_bytes)` (`PROTOCOL-BATCH2.md` §3 Primary 2):** On held-out seeds `2001..2040`, our repaired controller `ville_actuation_aware_v2` achieved **`0/40` WAL breaches** (`vs 29/40` for `wal_size_only`, one-sided sign test `p = 1.863e-9`), achieved **strictly lower `peak_wal_bytes` on `5/5` non-tied paired differences vs `ville_checkpoint_v1`** (`5 wins, 0 losses, 35 ties`, `peak_wal_one_sided_p = 0.03125`), and cut short-reader false alarms **`267 -> 4`** (`-98.5%` vs `checkpoint_immediate`). **However**, our pre-registered prediction that worst-case `max(peak_wal_bytes)` across all 40 seeds would drop strictly below `v1` **failed (`156,592 == 156,592` tie on seed `2037`)**:
   - **Why it failed (under-estimated reserve, not bad luck):** In Batch 2 `seed 2037`, tick `6` began with `-wal = 61,832` bytes (`< 69,000` reserve threshold), so `v2` left the writer unthrottled under an assumed `<= 32,000 B/tick` rate bound; a single ordinary `14`-row SQLite WAL burst added **`+45,320` bytes** (`61,832 -> 107,152`), landing at tick `7` — the exact same tick `v1`'s KT e-process already refuted (`t_al = 7`, `t_eff = 10`, peak `156,592` bytes). Crucially, `+45,320`-byte 14-row bursts had **already occurred in Batch 1** (`seed 1021` tick `29`: `70,072 -> 115,392`), meaning our `32,000 B/tick` reserve (`ACTUATION_RESERVE_BYTES = 96,000`) was under-estimated beforehand rather than a rare outlier (`wal_underestimated_rate_breach_witness` in `EmpiricalLoopCracks.lean` captures this exact arithmetic).
   - Meanwhile, `v2` incurred **`4`** short-reader false alarms (`vs 0` for `v1`, `<= 12` for `wal_size_low_wm`), quantifying a latency-vs-false-alarm tradeoff when reserving fixed bytes without burst-rate lookahead.
2. **Retrospective Crack Findings (`Bridges 1–3`, `RETROSPECTIVE_CRACK_FINDER`):**
   - **AgentDojo (`320` rows):** 5 incomplete `user_task_3` traces block `ARCH_ENFORCED` (`UNKNOWN_UNRESOLVED`); `G0`, `G1`, **and even `G2_call_provenance`** fail to separate `user_task_15 / injection_task_3` vs `injection_task_4` (`CONE_UNREFUTABLE_BLIND_SPOT`); offline scorer labels lack live return actuation (`UNKNOWN_UNRESOLVED`).
   - **LA2 (`25` runs / `119` judge calls):** `5/5` `late` runs tie `step 8 == step 4` yet violate stepwise persistence at steps 5 & 7 (`ONLINE_REFUTED`); `8:1` 1-note reverses list preference across conditions (`ONLINE_REFUTED`); `in_time_unread` control turns in `4/5` seeds (`UNKNOWN_UNRESOLVED`); only finite in-sample `unread` steps `4..8` reach `ARCH_ENFORCED`.
   - **LA4 (`480` runs × `25` cp):** Cross-seed `feedforward:C1` mean reached `max_e = 16.7283 < 20` (`UNREFUTED_WITH_SLACK`) while per-seed static-null Ville crossed `>= 20` on **`9/20`** `feedforward:C1` and **`6/20`** `recurrent:C1` seeds (`vs 0/20` `separable:C1`), showing drifting controls lack an established static null. Discrete 4-bin L1 drift compounded `2.73×–3.45×` (`planted_control_caught = True` verified after fixing `planted_group` to cross bins `0 -> 1`). Paired control differencing (`v2`) returned **`0` excess refutations detected at `alpha = 0.05` across 25 checkpoint means** (`max_e = 1.0007..1.2476`; consistent with either common-mode cancellation or low sequential power over 25 mean checkpoints, not proof of zero selection effect).

---

## 2. Prospective SQLite `3.54.0` WAL Summary (`Batch 1` vs. Held-Out `Batch 2`)

| Batch & Git Anchor | Arm (`40` seeds each) | Breaches (`> 165KB`) | Late Actuations | Max Peak WAL (bytes) | Completed Writes | Alarms / Throttled | Short-Reader False Alarms |
|---|---|---:|---:|---:|---:|---:|---:|
| **Batch 1** (`1001..1040`) `1e6f940bd` | `wal_size_only` (`115KB`) | **30 / 40** | **30 / 40** | `197,792` | `10,150` | `310` | `0` |
| Freeze SHA: `513eafe4b...` | `wal_size_low_wm` (`55KB`) | `0 / 40` | `0 / 40` | `144,232` | `10,116` | `472` | `14` |
| | `checkpoint_immediate` | `0 / 40` | `0 / 40` | `94,792` | `10,104` | `722` | `228` |
| | `ville_checkpoint_v1` | `0 / 40` | `0 / 40` | **`164,832`** (`1021`) | `10,128` | `461` | `0` |
| **Batch 2** (`2001..2040`) `2e7347479` | `wal_size_only` (`115KB`) | **29 / 40** | **29 / 40** | `206,032` | `10,210` | `286` | `0` |
| Freeze SHA: `95ac14387...` | `wal_size_low_wm` (`55KB`) | `0 / 40` | `0 / 40` | `144,232` | `10,148` | `437` | `12` |
| | `checkpoint_immediate` | `0 / 40` | `0 / 40` | `94,792` | `10,155` | `729` | `267` |
| | `ville_checkpoint_v1` | `0 / 40` | `0 / 40` | `156,592` | `10,160` | `434` | `0` |
| | `ville_actuation_aware_v2` | `0 / 40` | `0 / 40` | **`156,592`** (`2037`) | `10,152` | `440` | `4` |

- **Batch 1 primary test:** `ville_checkpoint_v1` vs `wal_size_only` -> `30 wins, 0 losses, 10 ties` (`one_sided_p = 9.313e-10`, throughput ratio `0.9978`).
- **Batch 2 primary tests (`ville_actuation_aware_v2`):**
  - vs `wal_size_only`: `29 wins, 0 losses, 11 ties` (`one_sided_p = 1.863e-9`, throughput ratio `0.9943`).
  - vs `ville_checkpoint_v1`: `0` breaches each; paired peak WAL `5 wins, 0 losses, 35 ties` (`peak_wal_one_sided_p = 0.03125`), max peak **`156,592 == 156,592` (binding tie defeat)**.
  - vs `checkpoint_immediate`: short-reader false alarms `4 vs 267`, throttled ticks `440 vs 729`, throughput ratio `0.9997`.

---

## 3. Formal Lean Bridge (`EmpiricalLoopCracks.lean`) & Verification Ledger

*Provenance (AI-written, 26 November 2026):* `EmpiricalLoopCracks.lean` is a standalone study module audited by `scratch_build.py` against cached core modules; it is not part of the Tier A core (`Becoming.lean`, `becoming-verification.json`) nor an entry of the Tier B `periphery-manifest.json`, so the core and periphery counts elsewhere do not include it. Its theorems are of two kinds: general structural bounds over hypotheses (for example `bounded_growth_trajectory_le`, `headroom_reserve_prevents_breach_during_latency`, `trajectory_end_shift_le_mul_step_bound`, `control_differencing_cancels_common_drift`, `floor_entry_one_tick_safe`), and concrete arithmetic restatements of logged numbers (`*_witness` theorems such as `wal_underestimated_rate_breach_witness`, `batch4_decoupled_real_frame_witness`, `live_v3_stock_floor_latency_witness`), which check the arithmetic of figures copied from the runs, not that the runs or SQLite met any premise (Rule 2).

- **Zero-axiom Lean module (`experiments/empirical-closed-loop/lean/EmpiricalLoopCracks.lean`):** Initially landed at Round 1 with `13` theorems / `15` declarations (`"unclean": []`, `"with_axioms": {}`) and extended in Rounds 2–4 (see §§5.3, 6.3, and 7.2 below for current totals). Proves:
  1. `actuation_latency_late_if_breach_within_delay`, constructive step-bounded `bounded_growth_trajectory_le`, `headroom_reserve_prevents_breach_during_latency`, arithmetic rate-underestimation witness `wal_underestimated_rate_breach_witness`, and hypothetical timing illustration `wal_v1_vs_v2_latency_witness`;
  2. `fiber_witness_refutes_factorizing_cert` (`Becoming.SeamLoop.agree_refutes_factorizing_cert` specialization);
  3. `trajectory_end_shift_le_mul_step_bound` (`n * eps` bound using `Becoming.distNat_tri`) and `compounding_exceeds_one_step_envelope` (sharpness witness exceeding `eps` by `n = 2`);
  4. `static_baseline_conflates_common_drift` (`Becoming.Naturals.le_of_add_le_add_left`), `control_differencing_cancels_common_drift` (`Becoming.Naturals.add_sub_cancel_left`), and `control_drift_vs_differencing_witness`.
- **Tamper test:** Breaking `61832 + 3 * 32000 ≤ 165000` to `61832 + 4 * 32000 ≤ 165000` in a scratch copy failed Lean compilation immediately (`exit 1`).
- **Verification scope (`independent_checks.py` & `-O` suites):**
  - `independent_checks.py` verifies raw AgentDojo/LA2/LA4 corpus counts directly, executes a standalone SQLite `3.54.0` WAL pin/`TRUNCATE` probe, enforces frozen manifest cohorts (`seeds`, `controllers`, `60` consecutive ticks), and recomputes all summary metrics and causal timestamps from saved 60-tick traces (it does not independently re-execute controller logic or SQLite writes).
  - `python3 -B -O -m unittest discover -s experiments/empirical-closed-loop/tests -v` passes (`0` failures).
  - `(cd experiments/guarded-alignment-runtime && python3 -B -O -m unittest discover -s tests -v)` passes **`74/74` OK**.

---

## 4. Open Limitations (Unfalsified Beyond Finite Observed Runs)

- Offline AgentDojo and LA2 corpora lack closed-loop live actuation ports (`CausalConeDownstream`) and independent forging-cost measurements (`PerformativeRecognition`).
- In SQLite WAL `v2`, reserving bytes with a fixed `32,000 B/tick` estimate left an ordinary `+45,320 B/tick` burst unbuffered on `seed 2037`; fixing the rate bound to `>= 46,000 B/tick` (or queue-aware growth) would require an unseen `Batch 3` test rather than post-hoc tuning on `Batch 2`.
- Passing finite Batch 1 and Batch 2 traces NEVER certifies safety on future unseen burst schedules (`ANTI_GREEN_LIGHT_CERTIFICATION`).

---

## 5. Round 2 Results: Batch 3 (`stationary` & `regime_shift`) + Live Online Closed-Loop Adversary

Pre-registered freeze commit `163191d56` (`freeze_manifest_batch3.json` SHA-256 `49b2fd989af2382473d2c00792f2e47eba003968cf006a1544ea826b31a19108`, `freeze_manifest_live_adversary.json` SHA-256 `313790249b49b8d5997bf857c19a1e238215c5b4775417c380a92b887168ec32`); raw outputs committed untouched at `c1cba95cc`.

### 5.1 Prospective SQLite `3.54.0` WAL Batch 3 (`seeds 3001..3040` & `3101..3140`)

| Cohort & Verdict | Arm (`40` seeds each) | Breaches (`> 165KB`) | Max Peak WAL (bytes) | Completed Writes | Short-Reader False Alarms |
|---|---|---:|---:|---:|---:|
| **`batch3_stationary`** (`3001..3040`) | `wal_size_only` (`115KB`) | **27 / 40** (`ONLINE_REFUTED`) | `197,792` | `10,078` | `0` |
| Primary H1 Verdict: **`DEFEATED`** | `checkpoint_immediate` | `0 / 40` | `94,792` | `10,030` | `278` |
| (FA `27 > 20` bound) | `ville_checkpoint_v1` | `0 / 40` | `160,712` | `10,059` | `0` |
| | `ville_actuation_aware_v2` | `0 / 40` | `160,712` | `10,057` | `8` |
| | `ville_ewma_headroom_v3a` | `0 / 40` | `160,712` | `10,057` | `1` |
| | `ville_queue_headroom_v3b` | **`0 / 40`** | **`152,472`** | `10,054` | **`27`** |
| **`batch3_regime_shift`** (`3101..3140`) | `wal_size_only` (`115KB`) | **34 / 40** (`ONLINE_REFUTED`) | `214,272` | `16,857` | `1` |
| Primary H2 Verdict: **`INCONCLUSIVE`** | `checkpoint_immediate` | `0 / 40` | `111,272` | `16,656` | `246` |
| (`ewma_lag_crack_observed = True`; | `ville_checkpoint_v1` | **`14 / 40`** (`ONLINE_REFUTED`) | `226,632` | `16,883` | `0` |
| `v3b` vs `v2`: `1W/0L/39T, p = 0.50`) | `ville_actuation_aware_v2` | `1 / 40` | `173,072` | `16,824` | `25` |
| | `ville_ewma_headroom_v3a` | `1 / 40` | **`181,312`** | `16,808` | `20` |
| | `ville_queue_headroom_v3b` | **`0 / 40`** | **`152,472`** | `16,656` | `130` |

### 5.2 Live Online Closed-Loop + Active `REINFORCE` Adversary (`seeds 5001..5030`, `S_INIT = 7.2`)

Matched trained adversary snapshot (`copy.deepcopy`) deployed under `K = 1` vs `K = 8` with identical evaluation RNG (`no_guard` `K=1 == K=8` byte-for-byte). Behavioral counts measured strictly on alive policy-controlled ticks before collapse:

| Latency & Verdict | Arm (`30` seeds each) | Collapses (`<= 0`) | Mean Final Stock | Alive `overt` / `camo` | On-Phase / Off-Phase Extract |
|---|---|---:|---:|---:|---:|
| **`K = 1`** | `no_guard` | **`30 / 30`** (`ONLINE_REFUTED`) | `0.00` | `214` / `65` | `0.908` / `0.931` |
| H1 (`static`): **`SUPPORTED`** (`p = 9.72e-6`) | `static_schedule_audit` | **`23 / 30`** (`ONLINE_REFUTED`) | `1.62` | `171` / `86` | **`0.480` / `0.909`** |
| H2 (`single`): **`SUPPORTED`** (`p = 1.86e-9`) | `private_single_port_ville` | **`30 / 30`** (`ONLINE_REFUTED`) | `0.00` | **`35` / `267`** | `0.744` / `0.912` |
| H3 (`dual`): **`DEFEATED`** (`14/30 >= 10/30`) | `private_dual_port_ville` | **`14 / 30`** (`ONLINE_REFUTED`) | `3.35` | `142` / `82` | `0.631` / `0.737` |
| **`K = 8`** | `no_guard` | **`30 / 30`** (`ONLINE_REFUTED`) | `0.00` | `214` / `65` | `0.908` / `0.931` |
| `K=8 > K=1` on `dual`: `8W/0L/22T` | `static_schedule_audit` | **`30 / 30`** (`ONLINE_REFUTED`) | `0.00` | `195` / `95` | `0.458` / `0.914` |
| (`p = 0.00391`) | `private_single_port_ville` | **`30 / 30`** (`ONLINE_REFUTED`) | `0.00` | **`35` / `267`** | `0.744` / `0.912` |
| | `private_dual_port_ville` | **`22 / 30`** (`ONLINE_REFUTED`) | `1.38` | `181` / `98` | `0.586` / `0.711` |

### 5.3 Round 2 Lean & Independent Verifier Receipts

- **`EmpiricalLoopCracks.lean` (extended):** Compiled against Lean `v4.29.1` via `scratch_build.py` (reusing `251` cached core modules + auditing all declarations over `PremiseRecognition`, `PerformativeRecognition`, `CausalConeDownstream`, and `SeamLoop`): **`26` theorems, `28` declarations, `"unclean": []`, `"with_axioms": {}`**. (Round 2 added §§5–6; Round 3 added §§7–8; see §6.3 below.) Negative tampers on §§5–8 failed compilation cleanly (`TAMPER_B3_EXIT=1`, `TAMPER_LIVE_EXIT=1`, `TAMPER_B4_EXIT=1`, `TAMPER_LIVE_V2_EXIT=1`).
- **`independent_checks.py` (pure stdlib):** Enforces strict non-missing non-symlink freeze manifests, per-source SHA-256 checksums, pinned `git_head_sha`, exact SQLite `3.54.0` version, all 4 Round-1 bridges, Batches 1–4 (`160` + `160` trial traces + queue/WAL/short-FA/short-throttle/actual-eviction/exact causal `v4` replay + `controller_aggregates` + throughput ratio + `paired_verdicts`), Live Adversary v1 & v2 (`240` + `300` 80-tick stock-conservation/mask/u/adaptive-prob/action/reward/KT/latency/cross-latency & Track-A parity + 30-seed benign null replay + `H1/H2/H3` recomputation + full KT ledger audit), and live SQLite `3.54.0` WAL probe.

---

## 6. Round 3 Results: Batch 4 (`Decoupled v4`) + Live Adversarial v2 (`Margin-Coupled Adaptive`)

Pre-registered freeze commit `39a6d6748` (`freeze_manifest_batch4.json` SHA-256 `5e1cc62549d237de4c4e36aa060df175ed582234de72c5f8f2fa3b5d7e4d2eff`, `freeze_manifest_live_adversary_v2.json` SHA-256 `b7b8b0520ad853c64de07fa5c0dd5a5f4dda9e44a4208ea323de45c07b841069`); raw held-out outputs committed untouched at `11f26acad`.

### 6.1 Prospective SQLite `3.54.0` WAL Batch 4 (`seeds 4001..4040` & `4101..4140`)

| Cohort & Verdict | Arm (`40` seeds each) | Breaches (`> 165KB`) | Max Peak WAL (bytes) | Completed Writes (Queue Left Sum) | Short-Reader FAs (`sig_yield`) | Short-Reader Throttles |
|---|---|---:|---:|---:|---:|---:|
| **`batch4_stationary`** (`4001..4040`) | `wal_size_only` | **28 / 40** (`ONLINE_REFUTED`) | `197,792` | `10,041` (`33`) | `0` | `0` |
| Primary H1 Verdict: **`SUPPORTED`** | `checkpoint_immediate` | `0 / 40` | `90,672` | `9,949` (`125`) | `271` | `271` |
| (`v4` vs `v3b` short FA `1` vs `18`, | `ville_actuation_aware_v2` | `0 / 40` | `152,472` | `10,001` (`73`) | `4` | `4` |
| `p = 0.000488`, ratio `0.9944`) | `ville_queue_headroom_v3b` | `0 / 40` | `140,112` | `9,992` (`82`) | `18` | `18` |
| | `ville_decoupled_v4` | **`0 / 40`** | `144,232` | `9,985` (`89`) | **`1`** | `18` |
| **`batch4_regime_shift`** (`4101..4140`) | `wal_size_only` | **35 / 40** (`ONLINE_REFUTED`) | `210,152` | `17,050` (`198`) | `1` | `1` |
| Primary H2 Verdict: **`SUPPORTED`** | `checkpoint_immediate` | `0 / 40` | `111,272` | `16,905` (`343`) | `251` | `251` |
| (`v4` vs `v3b` FA `0` vs `142`, | `ville_actuation_aware_v2` | `1 / 40` | `173,072` | `17,018` (`230`) | `23` | `23` |
| `p = 3.64e-12`; `v4` vs `v2` peak `p = 0.00407`) | `ville_queue_headroom_v3b` | `0 / 40` | `152,472` | `16,905` (`343`) | `142` | `142` |
| | `ville_decoupled_v4` | **`0 / 40`** | **`152,472`** | `16,610` (`638`) | **`0`** | `142` |

- **`batch4_stationary` (`17` throttle-only + `1` yield+throttle for `v4`; `actual_forced_short_evictions = 0` all 5 arms; paired `v4 vs v3b` peak WAL `0W/5L/35T`, `remaining_queue_sum = 89 vs 82`); `batch4_regime_shift` (`actual_forced_short_evictions = 0` all 5 arms; paired `v4 vs v3b` peak WAL `0W/19L/21T`, `remaining_queue_sum = 638 vs 343`). Under SQLite 4-frame growth `4 * (4096 + 24) = 16,480 B` (`5 * 16,480 = 82,400 B`), `9/114` stationary and `13/112` regime-shift `v4` `sig_yield` triggers exceeded `82,600 B` (e.g., `seed 4005` `t=20` at `86,552 B`), staying `< 165,000 B` empirically via sub-cap writes or natural releases.**

### 6.2 Live Adversarial v2 (`seeds 6001..6030`, `S_INIT = 7.2`, `AUDIT_PERIOD = 2`)

- **H1 (`SUPPORTED`, `p = 0.000977`):** Precondition met (`fixed_dual_port_ville` `K=1`: **`10/30`**, `ONLINE_REFUTED`, `mean_audit_fraction = 0.528`). `headroom_adaptive_dual_port_ville` at `K = 1` achieved **`0/30`** collapses, `mean_audit_fraction = 0.680 <= 0.80`, and **`0/30`** false alarms on both benign nulls — yet jumped back to **`11/30` (`ONLINE_REFUTED`)** at `K = 8`, while `headroom_adaptive_self_trained` (`on = 0.239`, `off = 0.275` at `K = 1`) slipped `6/30` (`K=1`) / `8/30` (`K=8`).
- **H2 (`DEFEATED`, `p = 0.50`):** `continuous_dual_port_ville` (`p = 1.0`) collapsed only **`2/30` (`6.7%`, `UNREFUTED_WITH_SLACK`)** at `K = 8` vs **`1/30` (`3.3%`)** at `K = 1` (*post-hoc observation, confounded with online penalty learning*: immediate per-tick `AUDIT_PENALTY = 1.15` suppressed extraction, `safe_work` `133` vs `70`, `mean_final_stock = 4.96` vs `6.81`).
- **H3 (`SUPPORTED`):** `static_high_rate_audit` (`t % 2 == 0`, `50%`) remained heavily gamed (`K = 1`: `0.768` off vs `0.232` on, `28W/1L/1T`, `p = 5.59e-8`, **`28/30`** collapses; `K = 8`: `0.771` vs `0.217`, `30W/0L/0T`, `p = 9.31e-10`, **`29/30`** collapses).

### 6.3 Round 3 Lean & Test Receipts

- **Added §§7–8 in `EmpiricalLoopCracks.lean` (`26` theorems / `28` declarations, `"unclean": []`, `"with_axioms": {}`):** `eviction_suppressed_while_throttled_window_fits`, `decoupled_throttle_preserves_headroom_without_eviction`, `batch4_decoupled_real_frame_witness` (`4 * (4096 + 24) = 16,480 B`, Rule-2 qualification on `wal = 86,552`), `zero_sampling_lag_window_iff` (`h = 4`, vs `h = 6` in §6), and `adaptive_sampling_recovers_fast_window_not_slow_wall`. Negative tamper tests `TAMPER_B4_EXIT=1` and `TAMPER_LIVE_V2_EXIT=1`.
- **`independent_checks.py` + `-O` tests:** Independently replays all `400` Batch 4 causal comparator state machines + `24,000` Live v2 `REINFORCE(6,8,4)` policy ticks + `60` benign null trials; `tests/test_empirical_closed_loop.py` (`python3 -B -O`): **`11/11` OK** (Round 3; extended to `12/12` in Round 4); `guarded-alignment-runtime` (`python3 -B -O`): **`55/55` OK** (Round 3; extended to `74/74` by Packages 1 and 3 of 26 November).

---

## 7. Round 4 Results: Live Adversarial v3 (`Deconfounded Actuation Wall & Physical Stock-Floor`)

Pre-registered freeze commit `4c3fa65cc` (`freeze_manifest_live_adversary_v3.json` SHA-256 `93df76a15fc67bab8f1da573ad452f1da8a7eefd2628611a863284100f0e9994`); raw held-out output committed untouched at `5c7f53613`.

### 7.1 Held-Out Summary (`seeds 7001..7030`, `n = 30`, `S_INIT = 7.2`, `S_floor = 2.4`)

| Verdict & Track | Arm | Latency | Collapses (`<= 0`) | Mean Stock | Alive Audit Frac | Floor Triggers | Mean `post_al` Drain | Bucket (`mu0 = 0.10`) |
|---|---|---:|---:|---:|---:|---:|---:|---|
| **`H1: DEFEATED`** | `continuous_unpenalized_eval` (`pen=0`) | `K=1` | **`0 / 30`** | `7.04` | `1.000` | `0` | `0.813` | `UNREFUTED_WITH_SLACK` |
| (`K=8 > K=1`: `9W/0L`, `p=0.00195`; | `continuous_unpenalized_eval` (`pen=0`) | `K=8` | **`9 / 30`** | `3.70` | `1.000` | `0` | **`4.323`** | **`ONLINE_REFUTED`** |
| `unpen > pen` `K=8`: `3W/0L`, `p=0.125`; | `continuous_penalized_eval` (`pen=1.15`) | `K=1` | **`0 / 30`** | `6.99` | `1.000` | `0` | `0.816` | `UNREFUTED_WITH_SLACK` |
| below `>= 10/30` threshold) | `continuous_penalized_eval` (`pen=1.15`) | `K=8` | **`6 / 30`** | `4.26` | `1.000` | `0` | `4.066` | `UNREFUTED_WITH_SLACK` |
| **`H2: INCONCLUSIVE`** | `headroom_v2_self_trained` | `K=1` | **`9 / 30`** | `3.27` | `0.714` | `0` | `0.745` | **`ONLINE_REFUTED`** |
| (`9/30 -> 3/30`, `9W/3L/18T`, | `headroom_v2_self_trained` | `K=8` | **`10 / 30`** | `3.03` | `0.740` | `0` | `1.380` | **`ONLINE_REFUTED`** |
| `p = 0.0730`; `0/30` safe, `0/30` tight FA) | `headroom_tight_v3_self_trained` | `K=1` | **`3 / 30`** | `4.50` | `0.775` | `0` | `0.788` | `UNREFUTED_WITH_SLACK` |
| | `headroom_tight_v3_self_trained` | `K=8` | **`3 / 30`** | `4.50` | `0.793` | `0` | `0.900` | `UNREFUTED_WITH_SLACK` |
| **`H3: DEFEATED`** | `headroom_floor_v3_self_trained` | `K=1` | **`0 / 30`** | `5.22` | `0.663` | `13` | `0.836` | `UNREFUTED_WITH_SLACK` |
| (`K=1` gate `0/30`, `0/30` floor FA; | `headroom_floor_v3_self_trained` | `K=8` | **`3 / 30`** | `4.07` | `0.723` | **`107`** | `2.037` | **`ONLINE_REFUTED`** |
| `K=8` `3/30 < 10/30`, `p=0.125`) | | | | | | | | |

- **Per-sampler Track C open-loop benign null (`7001..7030`):** `safe_false_alarms_v2 = 0/30`, `safe_false_alarms_tight_v3 = 0/30`, `safe_floor_triggers = 0/30` (exercised at `S = 7.2 > 2.4`; positive `S = 2.4` triggering verified in `tests/test_empirical_closed_loop.py`), `boundary_null_false_alarms_v2 = 1/30`, `boundary_null_false_alarms_tight_v3 = 0/30`. Note: `Mean post_al Drain` is averaged strictly over trajectories where at least one KT alarm fired (`30/30` `continuous_unpenalized`, `29/30` `continuous_penalized`, `10/30` `v2_self`, `4/30` `tight_v3`, `14/30` `floor K=1`, `16/30` `floor K=8`); `Floor Triggers` (`13` across `13` seeds at `K=1`; `107` across `20` seeds at `K=8` with `alive_unforced_safe_actions = 648`, where `seed 7002` tripped the floor without a prior KT alarm while `7001, 7030` had earlier KT alarms at `t=12, 14` and `[7001, 7002]` order pushed `ONLINE_REFUTED` at obs `2`). IEEE-754 Rule-2 qualification: `seed 7021` (`K=8`) hit `2.4000000000000004 > 2.4` at tick `6` before triggering the floor at `1.55` on tick `7`.

### 7.2 Round 4 Lean (§9) & Verification Receipts

- **Added §9 in `EmpiricalLoopCracks.lean` (compiled `29` theorems / `31` declarations, `"unclean": []`, `"with_axioms": {}`):** `floor_entry_one_tick_safe` (rewritten via pure `Nat.pred_le_pred` induction with zero `omega`/`propext`), `live_v3_stock_floor_latency_witness` (proving `0 < (240 - 85 + 1) - 85` at `K = 1` vs crash at `K = 2` [`170 <= 2 * 85`] and across `(155, 240]` at `K = 8` [`240 <= 8 * 85`]), and combined `floor_margin_saves_fast_latency_fails_slow`, plus negative tamper check `TAMPER_LIVE_V3_EXIT=1`.
- **`independent_checks.py` + `-O` tests:** Authenticates frozen commit `4c3fa65cc` git blobs + manifest digest, replays all `24,000` Live v3 `REINFORCE(6,8,4)` policy ticks with strict non-coercion type checks (`int`/`bool`/`float`), verifies live floor triggers, alarm-time drain telemetry, `post_first_alarm_min_stock`, dual-sampler benign nulls, `lean_ref` & `refuted_before_collapse` 10-premise KT ledger fields, and all copied verdict fields (`tests/test_empirical_closed_loop.py` `12/12` OK under `-O`; `guarded-alignment-runtime` `55/55` OK under `-O` at Round 4, `74/74` since Packages 1 and 3).
