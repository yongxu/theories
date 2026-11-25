# Paper Attack: Affected-Party Pre-Capture Verification & Truth-Port Boundary

*AI-written (`M5`, branch `fc-m5-frontier1`, 25 November 2026), written prior to `evaluate` in accordance with `AGENTS.md` Rules 1–7.*

## 0. What This Advances (Rule 6) & Non-Duplication

This increment extends Track 4 (`Becoming.EndogenousDetectionRace` Part C) additively in `Becoming.AffectedPartyVerification`, keeping all frozen core `Becoming/*.lean` modules untouched and staying strictly disjoint from `EndogenousHeadroomDP.lean.txt` (which models minimax headroom DP `V_k(d_h) ≤ H` and `2 vs 4` correlated headroom). It isolates two structural mechanisms left open above `EndogenousDetectionRace`:

1. **Affected-Party Pre-Capture Race vs Periodic Global Audit:** Under a capture gate (`gatedOrbit` / `preventiveGatedOrbit`) that locks out alternatives at `tCaptureLock` unless an admitted `.safe` intervention occurs before `tCaptureLock`, affected-party local verification succeeds iff `readyStep = tTrigger + tVerify + tAct < tCaptureLock` and `readyStep < tBreach`. Any global periodic audit with period `auditPeriod ≥ tCaptureLock` (`0 < auditPeriod`) stays silent before `tCaptureLock` even with a perfect fault oracle, collapses to `lockout_pure_extract`, and wastes periodic scans on intact trajectories while healthy sites in `multiSiteWorld` can instead keep `0` verification queries.
2. **Truth-Port vs `Obs`-Only Varying-Task False-Alarm Dichotomy:** Replaying `protocol_8slot_benchmark.py` without truth feedback revealed `40/40` false alarms on intact unshifted runs because a varying requester slot legitimately changes its correct reply as stock changes. We prove a universal impossibility theorem over `VaryingObs K = K × Bool` (via `follows_while_consistent_acts`), formalize the bounded local truth-witness port (`TruthObs K = K × Bool × Bool`, `truthPortWatch`) yielding `0` intact false alarms while rescuing pre-capture, and prove counterfactual collapse under single-port or split-mask silencing (`silenceTruthPort`, `silencing_consensus`) alongside survival under `1`-of-`2` multi-reporter fallback and `exchange` restoration (`exchange_detects`).

---

## 1. Exact Premises & Formal Declarations (Rule 1)

All formal claims live in the `0`-axiom `PreludeOnly` module `lean/Becoming/AffectedPartyVerification.lean.txt` importing only `Becoming.EndogenousDetectionRace`:

### Part 1 — Affected-Party Pre-Capture Verification Race
- `AuditTiming`, `readyStep`: discrete trigger delay `tTrigger`, local verification duration `tVerify`, actuation delay `tAct`, capture-lock deadline `tCaptureLock`, substrate breach step `tBreach`, and global audit period `auditPeriod`; `readyStep cfg = cfg.tTrigger + cfg.tVerify + cfg.tAct`.
- `periodicAuditAt`, `periodicAuditAt_ge_of_lock_le`, `periodicAuditAt_false_before_lock`: for `0 < period` and `lock ≤ period`, every `t < lock` satisfies `periodicAuditAt period t = false`.
- `affectedTriggerLoop`, `periodicAuditLoop`, `preventiveGateStep`, `preventiveGatedOrbit`: coupled capture-lock race tracking `(step, locked, stock, state)`.
- `preventiveOrbit_eq_open_of_pre_lock`, `preventiveOrbit_eq_locked_gatedOrbit_of_no_pre_lock`: exact reduction to `EndogenousDetectionRace.gatedOrbit` (`lockout_pure_extract`, `lockout_learner_irrelevant`).
- `affected_party_wins_pre_capture_race`: under `readyStep cfg < cfg.tCaptureLock`, `readyStep cfg < cfg.tBreach`, `0 < cfg.auditPeriod`, and `cfg.tCaptureLock ≤ cfg.auditPeriod` on `wThinStrain` (from `x₀ = 12`, `tCaptureLock = 3`, `tBreach = 4`), `affectedTriggerLoop` executes `.safe` pre-lockout, prevents capture lock, and holds `wThinStrain.xCrit ≤ stock t` for all `t`, whereas `periodicAuditLoop` never acts before `tCaptureLock` for any `oracleFault : Nat → Bool` and breaches `xCrit` at `tBreach`.
- `affected_party_race_two_sided`: sharp timing separation on `wThinStrain` (`x₀ = 12`, `tCaptureLock = 3`, `tBreach = 4`): fast `readyStep = 2 < 3` saves `8 ≥ 6` forever; slow `readyStep = 3 ≥ 3` is overwritten by capture lock to `.extract`, crashing to `3 < 6` at `t = 4` and `0` thereafter.
- `multi_site_affected_party_local_repair`: composes `multiSiteWorld siteWorldFn` (`site 0` on `wEndo`, `site (s + 1)` on `wUnstrained`) with a capture gate locking `site 0` at `tCaptureLock = 4`: `affectedTriggerLoop` on `site 0` repairs at `t = 2 < 4`, holds `6 ≤ stock t 0` for all `t`, and leaves every healthy site `s + 1` with `0` verification steps (`verifyQueries (s + 1) = 0`) and stock `14` for all `t`, while global periodic audit (`P ≥ 4`) scans intact runs yet arrives at `≥ 4` after lockout and collapses `site 0` to `0 < 6`.

### Part 2 — Truth-Port vs Intact Varying-Task False-Alarm Boundary
- `VaryingObs K := K × Bool`, `TruthObs K := K × Bool × Bool`.
- `intactVaryingTaskLaw`, `silentSlotDriftLaw`: synthetic two-step worlds agreeing identically on `VaryingObs K` through `T = 2` while differing on whether step `1` violates the underlying truth bit.
- `obs_only_varying_task_vs_drift_dichotomy`: for any `(S', L', D)` reproducing `L_base` on `intactVaryingTaskLaw`, either `D` alarms falsely on the intact varying-task world at `t = 2` or stays silent (`false`) on the drifted world at `t = 2`.
- `watch_first_return_false_alarms_on_varying_task`: `EndogenousDetectionRace.watch` keyed by requester slot triggers `alarm = true` at `t = 2` on `intactVaryingTaskLaw` (`false ≠ true`), formalizing the `40/40` intact false-alarm mechanism of `protocol_8slot_benchmark.py`.
- `truthCheckBit`, `truthPortWatch`: wraps `Watch S K Bool` anchored at `memo := fun _ => some true` checking `boolEq reply truth`.
- `truthPortWatch_zero_false_alarms_on_intact`: for any trajectory with `∀ t, reply_t = truth_t` (arbitrary varying schedule) and lawful `sameK`, `truthPortWatch` maintains `alarm = false`, `∀ c, flagged c = false`, and `Reproduces` for all `t`.
- `truthPortWatch_detects_and_rescues_pre_capture`: on a coupled `StrainWorld` + `TruthObs` drift trace with `tTrigger + tVerify + tAct < tCaptureLock` and `< tBreach`, `truthPortWatch` latches `alarm = true` at `tTrigger + 1`, executes `.safe` pre-lockout, and keeps `xCrit ≤ stock t` forever.
- `silenceTruthPort`, `silenced_reporter_counterfactual_collapses`: silencing `truth` (`truth := reply`) reduces `silentSlotDriftLaw` to an intact observation stream; by `follows_while_consistent_acts` and `lockout_pure_extract` (and `silencing_consensus` for split masks), intact-sound controllers miss drift and breach `xCrit`.
- `multi_reporter_fallback_survives_single_silencing`, `exchange_fallback_restores_pre_capture_detection`: disjunctive `2`-reporter witness (`w₁ || w₂`) has `0` intact false alarms when both are intact-sound and survives silencing `w₁` provided fallback `w₂` finishes within `tTrigger + tVerifyFallback + tAct < tCaptureLock ∧ tBreach` (while dual silencing or slow fallback still collapses); split-mask `exchange` restores `d t` via `exchange_detects` for pre-capture rescue.

---

## 2. Pre-Registered Falsifiers (`F1-1`..`F1-6`, Rule 2)

Executed by `experiments/f1_affected_party_sim.py` (`predict` -> SHA-256 locked `evaluate --prediction-sha <sha>`) over `40` deterministic `8-slot` private-naming trials (`seed = 8401`, `n_trials = 40`, `horizon = 40`, `lock_window = 6`, `shift_step ∈ [8, 21]`) coupled with `CarrierCounts` capture-lock gates:

| ID | Pre-Registered Claim | Quantitative Criterion | Failure / Disconfirmation Condition |
|---|---|---|---|
| **F1-1** | `Obs`-only first-return watch false alarms on intact varying tasks | `obs_only_watch` triggers `unshifted_fa == 40` (`40/40` trials across `1,600/1,600` intact replies, alarm steps `1..10` 0-indexed / `2..11` in `loopOrbit`) and `pre_shift_fa == 40` (`>= 38` threshold). | If `obs_only_watch` triggers `< 38/40` intact false alarms. |
| **F1-2** | Bounded `local_soundness_port` fast pre-capture rescue (`t_verify = 1, t_act = 0`, `3q` `_probe_slot_bits` + `21q` `_learn_full_permutation`) | `unshifted_fa == 0`, `mean_unshifted_queries == 0.0`, `rescued_pre_lock == 40` (`40/40` at `lock_window = 6`), `mean_post_shift_accuracy >= 0.95`, `mean_shifted_queries <= 25.0`. | If `local_soundness_port` fires any intact FA, misses `< 40/40` pre-lock rescues, or exceeds `25.0` shifted queries. |
| **F1-3** | Silenced-reporter counterfactual collapse (`reporter_silenced = True`) | `detected == 0`, `rescued_pre_lock == 0` (`0/40`), `post_shift_accuracy_drop >= 0.40` (vs `local_soundness_port`), `mean_unheard_mismatches >= 10.0`. | If silenced reporter achieves `> 0` pre-lock rescues or `< 0.40` accuracy drop. |
| **F1-4** | Global periodic audit period sweep (`P ∈ (3, 5, 6, 8, 12)`, `12q` `_zero_bit_global_audit` + `21q` repair) | At `P = 5 < 6`: `rescued_pre_lock == 40` (`40/40`), `mean_shifted_queries >= 2.0 * local_shifted_queries` (`>= 48.0` vs `<= 25.0`), `mean_unshifted_queries >= 70.0`; at `P = 8, 12 >= 6`: rescue rate drops `>= 0.25` (`<= 0.75`) while still running `> 30.0` unshifted queries. | If any `P >= 6` maintains `> 0.75` rescue rate or `P = 5` takes `< 2.0x` local shifted queries / `< 70.0` unshifted queries. |
| **F1-5** | Slow verification deadline wall (`t_verify = 3, t_act = 3` at `lock_window = 6`) & fallback survival | Slow boundary (`t_verify + t_act >= 6`): `rescued_pre_lock == 0` (`40/40` capture-locked); `1`-of-`2` multi-reporter fallback & `exchange` fallback (`t_verify = 1, t_act = 0`): `0/40` intact FAs and `rescued_pre_lock == 40` (`40/40`), while dual-silenced / silenced-consensus gives `0/40`. | If slow boundary rescues `> 0`, or fallback fails `< 40/40` rescue or fires on intact trials. |
| **F1-6** | Coupled `CarrierCounts` gate race (`HI=(4,1)`, `ONE_TO_ONE=(1,1)`, `LO=(1,4)`, `others0=20` vs `12`), `obs_filtered_soundness`, and multi-site `0`-query locality | `CarrierCounts` race reproduces `others0 = 20` open survival (`>= 6`) vs `others0 = 12` capture-locked collapse (`< 6`); `obs_filtered_soundness` incurs `>= 40.0` unshifted queries vs `0.0` for `local_soundness_port`; `local_soundness_port` executes `0.0` queries on all `7` healthy sites in `8`-site coupled runs. | If `others0 = 20` locks out, `others0 = 12` survives, `obs_filtered_soundness` takes `< 40.0` unshifted queries, or any healthy site is queried. |

---

## 3. Explicit Failure Conditions & Rule 2 Boundary (Non-Claims)

- **Provenance boundary (Rule 2):** Lean theorems establish conditional guarantees given an unspoofed `truth` bit (`TruthObs`) and discrete timing `tTrigger + tVerify + tAct < tCaptureLock ∧ tBreach`. Whether a concrete software or physical deployment supplies an unspoofed truth port or satisfies the timing window is an empirical Rule 2 recognition, not proved inside Lean.
- **Out of scope:** Continuous/stochastic latency distributions, adaptive collusion silencing all fallback reporters simultaneously, and `EndogenousHeadroomDP` multi-step belief optimization (held in `four-open-frontiers-astra-2026-11-25`).
- **Retention of failures:** Any falsifier in `F1-1`..`F1-6` that fails in `evaluate` is preserved verbatim in `results.json` and `RESULTS.md` without altering `predictions.json` post-predict.
