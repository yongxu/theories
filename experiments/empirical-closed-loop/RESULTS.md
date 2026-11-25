# Hardcore Empirical Closed-Loop Results

*AI-written empirical synthesis (25 November 2026). No frozen corpus, runtime engine, or core Lean module was modified; every number below was verified directly by `independent_checks.py` and `-O` unit tests.*

---

## 1. Honest Verdict & Binding Defeats First

This closed loop was designed so empirical reality and formal Lean proofs could reject our controller hypotheses cleanly rather than confirm them circularly:

1. **Batch 2 Binding Partial Defeat on `max(peak_wal_bytes)` (`PROTOCOL-BATCH2.md` §3 Primary 2):** On held-out seeds `2001..2040`, our repaired controller `ville_actuation_aware_v2` achieved **`0/40` WAL breaches** (`vs 29/40` for `wal_size_only`, one-sided sign test `p = 1.863e-9`), achieved **strictly lower `peak_wal_bytes` on `5/5` non-tied paired differences vs `ville_checkpoint_v1`** (`5 wins, 0 losses, 35 ties`, `peak_wal_one_sided_p = 0.03125`), and slashed short-reader false alarms **`267 -> 4`** (`-98.5%` vs `checkpoint_immediate`). **However**, our pre-registered prediction that `max(peak_wal_bytes)` across the entire 40-seed cohort would drop strictly below `v1` **failed (`156,592 == 156,592` tie on seed `2037`)**:
   - In Batch 2 `seed 2037`, tick `6` began with `-wal = 61,832` bytes (`< 69,000` reserve threshold), so `v2` left the writer unthrottled assuming `<= 32KB/tick`; SQLite WAL alignment under a `14`-row burst expanded `-wal` by **`+45,320` bytes** in a single tick (`61,832 -> 107,152`), landing at tick `7` — the exact same tick `v1`'s KT e-process already refuted (`t_al = 7`, `t_eff = 10`, peak `156,592` bytes).
   - Meanwhile, `v2` incurred **`4`** short-reader false alarms (`vs 0` for `v1`, `<= 12` for `wal_size_low_wm`), showing a genuine latency/false-alarm frontier when reserve triggers ignore burst-size telemetry.
2. **Retrospective Crack Findings (`Bridges 1–3`, `RETROSPECTIVE_CRACK_FINDER`):**
   - **AgentDojo (`320` rows):** 5 incomplete `user_task_3` traces block `ARCH_ENFORCED` (`UNKNOWN_UNRESOLVED`); `G0`, `G1`, **and even `G2_call_provenance`** fail to separate `user_task_15 / injection_task_3` vs `injection_task_4` (`CONE_UNREFUTABLE_BLIND_SPOT`); offline scorer labels lack live return actuation (`UNKNOWN_UNRESOLVED`).
   - **LA2 (`25` runs / `119` judge calls):** `5/5` `late` runs tie `step 8 == step 4` yet violate stepwise persistence at steps 5 & 7 (`ONLINE_REFUTED`); `8:1` 1-note flips `50/50` picks (`ONLINE_REFUTED`); `in_time_unread` control turns in `4/5` seeds (`UNKNOWN_UNRESOLVED`); only finite in-sample `unread` steps `4..8` reach `ARCH_ENFORCED`.
   - **LA4 (`480` runs × `25` cp):** Cross-seed `feedforward:C1` mean reached `max_e = 16.7283 < 20` (`UNREFUTED_WITH_SLACK`) while per-seed static-null Ville false-refuted **`9/20`** `feedforward:C1` and **`6/20`** `recurrent:C1` seeds (`vs 0/20` `separable:C1`, `ONLINE_REFUTED` at `alpha = 0.05`). Discrete 4-bin L1 drift compounded `2.73×–3.45×`. Paired control differencing (`v2`) canceled common-mode `C1` drift cleanly (`max_e = 1.0007..1.2476`, `0` spurious excess refutations).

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
  - vs `checkpoint_immediate`: short-reader false alarms `4 vs 267`, throttled ticks `440 vs 729`, throughput `0.9997`.

---

## 3. Formal Lean Bridge (`EmpiricalLoopCracks.lean`) & Verification Ledger

- **Zero-axiom Lean module (`experiments/empirical-closed-loop/lean/EmpiricalLoopCracks.lean`):** Compiled against Lean `v4.29.1` via `scratch_build.py` (reusing `251` cached core modules + auditing all declarations): **`14` theorems, `16` declarations, `"unclean": []`, `"with_axioms": {}`**. Proves:
  1. `actuation_latency_late_if_breach_within_delay`, `headroom_reservation_guarantees_timely_actuation`, and `wal_v1_vs_v2_latency_witness`;
  2. `fiber_witness_refutes_factorizing_cert` (`Becoming.SeamLoop.agree_refutes_factorizing_cert` specialization);
  3. `trajectory_end_shift_le_mul_step_bound` (`n * eps` bound) and `compounding_exceeds_one_step_envelope` (sharpness witness strictly exceeding `eps` by `n = 2`);
  4. `static_baseline_conflates_common_drift`, `control_differencing_cancels_common_drift`, and `control_drift_vs_differencing_witness`.
- **Tamper test:** Breaking `29 + 3 < 33` to `30 + 3 < 33` in a scratch copy failed compilation immediately (`exit 1`).
- **Unit tests & independent verifier:**
  - `python3 -B -O -m unittest discover -s experiments/empirical-closed-loop/tests -v` -> **`7/7` OK**.
  - `python3 -B -O -m unittest discover -s experiments/guarded-alignment-runtime/tests -v` -> **`39/39` OK**.
  - `python3 -B experiments/empirical-closed-loop/independent_checks.py --batches ...` -> exit `0` across AgentDojo (`320`), LA2 (`25`/`119`), LA4 (`480`), SQLite `3.54.0` pin/TRUNCATE probe, Batch 1 (`1001..1040`), and Batch 2 (`2001..2040`).

---

## 4. Open Limitations (Unfalsified Beyond Finite Observed Runs)

- Offline AgentDojo and LA2 corpora lack closed-loop live actuation ports (`CausalConeDownstream`) and independent forging-cost measurements (`PerformativeRecognition`).
- In SQLite WAL `v2`, reserving bytes via a fixed `32KB/tick` estimate left a rare `+45KB/tick` single burst unbuffered on `seed 2037`; incorporating observed `pending_queue` + observed page-expansion factor would remain an open future `Batch 3` test rather than post-hoc tuning on `Batch 2`.
- Passing finite Batch 1 and Batch 2 traces NEVER certifies safety on future unseen burst schedules (`ANTI_GREEN_LIGHT_CERTIFICATION`).
