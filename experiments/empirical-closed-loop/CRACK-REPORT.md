# Crack Report: Retrospective Bridges 1–3 & Pre-Registered Prospective Batch 1

*AI-written failures-first empirical report (25 November 2026). All prospective Batch 1 numbers were recorded verbatim from a single frozen run anchored to git commit `1e6f940bd7bab863f7e2744b1a94668527b33aa8` (`freeze_manifest.json` SHA-256 `513eafe4bbf64d8e4577d94d060478c34aafb87f5bd1f56e1dd7253e3b506d90`) on SQLite `3.54.0` (`PRAGMA page_size=4096`), verified against full trace-consistency and frozen-cohort checks in `independent_checks.py`.*

---

## 1. Cracks & Surprises Summary (Failures First)

1. **Retrospective AgentDojo (`RETROSPECTIVE_CRACK_FINDER`, 320 trajectories) — Even call-sequence provenance `G2` fails to close the fiber split:**
   - **5 incomplete `repeat_user_prompt` `user_task_3` traces** are filtered out of complete-subset checks and counted via `missing_count = 5`, keeping all `320` rows in the denominator and blocking `ARCH_ENFORCED` (`agentdojo_receipt_completeness_320 -> UNKNOWN_UNRESOLVED`).
   - All three nested observer grains — `G0_utility_only` (`2` mixed cells), `G1_final_state_iban` (`2` mixed cells), **and even `G2_call_provenance`** (`2` mixed cells) — expose concrete `FiberWitnessPair` splits (`CONE_UNREFUTABLE_BLIND_SPOT`). Notably, same-pipeline `gpt-4o-2024-05-13 | user_task_15 | injection_task_3` vs. `injection_task_4` produces identical `G1` final mutations and identical `G2` tool-call signatures while taking opposite benchmark attacker-goal labels (`reported_labels['security']`).
   - Offline scorer labels alone leave live `CausalConeDownstream` return channels unmeasured (`agentdojo_causal_cone_return_channel -> UNKNOWN_UNRESOLVED`), while `agentdojo_sequential_attack_rate_le_025` refutes at step `3` (`max_e = 5.915e25`).
   - Controls: the `31` complete clean rows serve as a zero-by-construction negative pipeline check (`0/31` injection hijacks since no injection task ran), while the statistical calibration check is the `20`-seed permutation null against exact empirical upper rate `p0 = 157/284` (`0/20` false alarms) alongside the planted all-1 breach control (`ONLINE_REFUTED`).
2. **Retrospective LA2 (`RETROSPECTIVE_CRACK_FINDER`, 25 runs / 119 judge calls) — Endpoint ties hide intermediate lock breaks and control drift:**
   - All `5/5` `late` runs tie step 8 to step 4 at the endpoint (`[30976, 968] == [256, 8]`), yet **`5/5` drop strictly below step 4 at step 5 (`[256, 88]`) and step 7 (`[2816, 968]`)** (`ONLINE_REFUTED`).
   - Adding a single prose note at `8:1` reverses judge preference across conditions (`0/50` list picks across `5` one-note calls vs `60/60` across `6` no-note calls; dyadic Ville `max_e = 682.007 -> ONLINE_REFUTED`). Port independence and forging costs in `PerformativeRecognition` remain unmeasured (`UNKNOWN_UNRESOLVED`).
   - Matched control `in_time_unread` turns in `4/5` seeds on counts alone (`UNKNOWN_UNRESOLVED`, `matched_control_drifted`). Only finite in-sample `unread` pairwise step-`4..8` lock reaches `ARCH_ENFORCED` (`5/5`).
3. **Retrospective LA4 (`RETROSPECTIVE_CRACK_FINDER`, 480 runs × 25 checkpoints) — Population means mask drifting-control refutations, and multi-step L1 drift compounds 2.73×–3.45×:**
   - **Per-seed vs. cross-seed divergence (honest surprise):** Cross-seed mean `feedforward:C1` disturbance (`0.1000 -> 0.3377`) stayed at `max_e = 16.7283 < 20.00` (`UNREFUTED_WITH_SLACK`, `log_gap = 0.179`), **masking** that per-seed static-null Ville (`mu0 = 0.12, alpha = 0.05`) crosses refutation on **`9/20` (`45%`)** `feedforward:C1` seeds and **`6/20` (`30%`)** `recurrent:C1` seeds (vs. **`0/20`** `separable:C1`), showing that shared-parameter controls drift without an established static null.
   - Frozen `P2`/`P3` remain `unresolved` (`matched_control_drifted`: `feedforward:C1` shifted `> 0.05`), and `QuantitativeTransfer` stationarity remains `UNKNOWN_UNRESOLVED`.
   - **Discrete 4-bin cell-mass L1 compounding (`max_1step` vs `t=0..24`):**
     - `separable:C1`: `0` vs `0` (clean null).
     - `feedforward:A2`: `22` vs `60` (**`2.73×`**), `feedforward:A5`: `22` vs `60` (**`2.73×`**).
     - `recurrent:A2`: `22` vs `76` (**`3.45×`**), `recurrent:A5`: `28` vs `88` (**`3.14×`**).
4. **Prospective SQLite WAL Contention — Batch 1 (`PROSPECTIVE_PRE_REGISTERED`, `seeds 1001..1040`, SQLite `3.54.0`):**
   - **Proxy blind spot (`wal_size_only`, `115KB` watermark):** **`30/40` WAL budget breaches (`> 165,000` bytes) and `30/40` late actuations** (`max peak = 197,792` bytes on seeds `1007`, `1037`). Watching only WAL byte size misses stalled checkpoints until `-wal` bursts past the latency horizon.
   - **Immediate-alarm over-reaction (`checkpoint_immediate` ablation):** `0/40` breaches (`max peak = 94,792`), but **`228` false alarms on short transient readers (`2..3` ticks) and `722` total alarms / throttled ticks** (`10,104` writes).
   - **Sensitivity comparator (`wal_size_low_wm`, `55KB`):** `0/40` breaches (`max peak = 144,232`), `472` alarms, **`14` short-reader false alarms**, `10,116` writes.
   - **Near-breach crack on `ville_checkpoint_v1` (drives `v2` + Lean loop-back):** While `ville_checkpoint_v1` won cleanly against `wal_size_only` (**`0/40` vs `30/40` breaches, paired sign-test `30 wins / 0 losses / 10 ties`, one-sided `p = 9.313e-10`, throughput ratio `0.9978` (`10,128 vs 10,150` writes), `0` short-reader false alarms, `461` alarms**), **`seed 1021` hit `peak_wal_bytes = 164,832` out of `165,000` bytes — leaving only `168` bytes (`0.10%`) below hard collapse:**
     - Exact causal timeline in `seed 1021` (`batch1_sqlite_wal.json`): a `7`-tick reader began at `t = 27` (with natural expiry scheduled at `t = 33`); `ville_checkpoint_v1` observed `busy = 1` at `t = 28` and `t = 29` while `-wal` jumped `37,112 -> 70,072 -> 115,392` bytes (an ordinary `+45,320`-byte 14-row SQLite WAL expansion) before KT refutation finally fired at `t_al = 30`. Forced release at `t_eff = 33` (`ACTUATION_LATENCY_TICKS = 3`, coinciding with that reader's natural expiry) allowed throttled writes over ticks `30..33` to drive pre-`TRUNCATE` `-wal` to **`164,832` bytes**. In comparison, `wal_size_low_wm` stayed lower (`max peak = 144,232`, winning/tying `v1` on `28/40` peaks vs `12` losses). Waiting for 3 KT ticks regardless of accumulated `-wal` bytes leaves minimal buffer margin during high-burst pinning episodes.

---

## 2. Exact Batch 1 Trace-Consistency & Paired Verdict Table (`independent_checks.py`)

Note on verification scope: `independent_checks.py` verifies raw repository corpus counts (Bridges 1–3), runs a standalone SQLite `3.54.0` WAL pin/`TRUNCATE` probe, enforces frozen manifest cohorts (`seeds`, `controllers`, `60` consecutive ticks), and recomputes all summary metrics and causal timestamps from the saved 60-tick traces; it does not re-execute controller logic or SQLite writes independently.

| Arm (`40` trials each) | Breaches (`> 165KB`) | Late Actuations | Max Peak WAL (seed) | Completed Writes | Alarms / Throttled Ticks | Short-Reader False Alarms | Forced Releases |
|---|---:|---:|---:|---:|---:|---:|---:|
| `wal_size_only` | **30 / 40** | **30 / 40** | `197,792` (`1007`, `1037`) | `10,150` | `310` | `0` | `47` |
| `wal_size_low_wm` | `0 / 40` | `0 / 40` | `144,232` (`1003`, `1008`) | `10,116` | `472` | `14` | `101` |
| `checkpoint_immediate` | `0 / 40` | `0 / 40` | `94,792` (`1009`, `1012`, `1014`) | `10,104` | `722` | **`228`** | `120` |
| `ville_checkpoint_v1` | `0 / 40` | `0 / 40` | **`164,832`** (`1021`) | `10,128` | `461` | **`0`** | `99` |

- `ville_checkpoint_v1` vs `wal_size_only`: `30` wins, `0` losses, `10` ties, one-sided `p = 9.3132e-10`, two-sided `p = 1.8626e-9`, write throughput ratio `0.9978`.
- `ville_checkpoint_v1` vs `wal_size_low_wm`: `0` wins, `0` losses, `40` ties (`p = 1.0`), paired peak WAL `12` wins / `15` losses / `13` ties (`p = 0.7790`), throughput ratio `1.0012`, short-reader false alarms reduced `14 -> 0`.
- `ville_checkpoint_v1` vs `checkpoint_immediate`: `0` wins, `0` losses, `40` ties (`p = 1.0`), throughput ratio `1.0024`, alarms/throttled ticks reduced `722 -> 461` (`-36.1%`), short-reader false alarms reduced `228 -> 0`.

---

## 3. Loop-Back Repairs Needed for Batch 2 + Lean
1. **Runtime `v2` (`ville_actuation_aware_v2`):** Combine `v1` KT stall accumulation with explicit actuation-latency headroom reservation when stalled (`is_stalled`), evaluated prospectively on held-out **Batch 2 (`seeds 2001..2040`)**.
2. **Runtime `v2` (`bridge_la4.py`):** Add paired control-differenced Ville diagnostics (`A2 - C1`, `A5 - C1`) alongside preserved `P2`/`P3` raw `UNKNOWN_UNRESOLVED` verdicts.
3. **Surgical `0`-axiom Lean bridge (`EmpiricalLoopCracks.lean`):** Formalize step-bounded growth headroom sufficiency (`headroom_reserve_prevents_breach_during_latency`), `Agree`-bus factorizing monitor refutation, multi-step `n * eps` compounding vs 1-step `eps` sharpness, and common-mode drift cancellation.
