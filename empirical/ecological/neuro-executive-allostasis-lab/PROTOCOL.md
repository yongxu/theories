# Neuro-Executive & Allostasis Lab (`N8–N10`): Pre-Registered Protocol

- **Study ID:** `neuro-executive-allostasis-n8-n10-v1`
- **Row:** `NCD3` (`NS-06 -> NS-05 -> NS-07`, completing `10/10` neuroscience crosswalk)
- **Formal Anchor:** `NeuroExecutiveAllostasis` (`ComplementaryLearningReplay`, `ExecutiveGatingEVC`, `InteroceptiveAllostasis`) + `Becoming.*`
- **Boundary Principle (`验 ⊭` / `独 ⊭`):** `NEVER_CERTIFIED_BY_FINITE_LOGS` and `qualia` / moral value remain strictly `ParamIndep` (`独 ⊭`), never entailed by executive or allostatic metrics.

## 1. Cohorts & Freeze Discipline

- **Calibration cohort:** seeds `601..610` (`n = 10` per arm), used strictly before freezing.
- **Freeze manifest:** `python3 -B -O experiments/neuro-executive-allostasis-lab/run_trial.py freeze` hashes `PROTOCOL.md`, `models.py`, `run_trial.py`, and `score_and_audit.py` into `FREEZE-SPEC.json`.
- **Held-out cohort:** seeds `60001..60050` (`n = 50` per arm across 15 arms = 750 runs), executed once post-freeze. Defeated hypotheses stay verbatim `DEFEATED`.

## 2. Mechanism Arms (15 Total)

### N8 (`NS-06`): CLS Interleaved Consolidation, Stale Self-Replay & SHY Boundary (5 arms)
1. `N8_single_net_sequential_overwrite` — sequential learning overwrites old schema without interleaving.
2. `N8_cls_interleaved_anchored_replay` — fast sparse episodic buffer + anchored slow interleaved consolidation.
3. `N8_stale_unanchored_self_replay` — ungrounded closed self-replay amplifying self-induced drift.
4. `N8_single_net_external_interleaved` — single distributed net fed external interleaved `(A, B)` stream.
5. `N8_shy_pure_downscaling_no_rehearsal` — pure synaptic downscaling without instructive rehearsal erases fragile schema.

### N9 (`NS-05`): Prefrontal PBWM Working-Memory Gating & EVC Effort Bound (5 arms)
1. `N9_pbwm_always_open_gate` — admits distractors into active working-memory stripe.
2. `N9_pbwm_always_latched_gate` — blocks distractors yet perseverates across rule switches.
3. `N9_pbwm_calibrated_evc_viable` — selective striatal PBWM gating + EVC-calibrated effort cost.
4. `N9_evc_max_effort_overcontrol` — constant maximum cognitive effort draining substrate reserve.
5. `N9_continuous_interference_overload` — unpartitioned feature interference degrading maintenance.

### N10 (`NS-07`): Interoceptive Predictive Allostasis & Chronic Allostatic Load (5 arms)
1. `N10_reactive_homeostasis_lag` — delayed reactive error correction lagging predictable demand surges.
2. `N10_predictive_allostasis_duty_cycled` — cue-predictive pre-allocation + scheduled recovery capping McEwen wear.
3. `N10_chronic_allostatic_overload` — chronic sympathetic activation without recovery ratcheting wear past cap.
4. `N10_hyper_anticipatory_false_alarms` — hypersensitive anticipation triggering costly mobilization on stationary noise.
5. `N10_unpredictable_white_noise_spike` — unpredictable zero-cue white-noise shocks breaking predictive advantage.

## 3. Pre-Registered Hypotheses (`H1–H6`, Bonferroni `alpha = 0.05 / 6`)

- **H1 (`N8_cls_beats_overwrite_stale_shy`):** `N8_cls_interleaved_anchored_replay` (`collapses <= 5/50`) outperforms `N8_single_net_sequential_overwrite`, `N8_stale_unanchored_self_replay`, and `N8_shy_pure_downscaling_no_rehearsal` (each `>= 40/50`, paired `p < alpha`, all three `ONLINE_REFUTED`).
- **H2 (`N8_cls_dual_system_universally_necessary`):** Tests the naive hypothesis that dual anatomical memory buffers are strictly necessary even under externally interleaved streams (`N8_single_net_external_interleaved` collapses `>= 35/50`). (Expected **DEFEATED** if `<= 5/50` collapses.)
- **H3 (`N9_pbwm_calibrated_beats_open_latched_interference`):** `N9_pbwm_calibrated_evc_viable` (`<= 5/50`) outperforms `N9_pbwm_always_open_gate`, `N9_pbwm_always_latched_gate`, and `N9_continuous_interference_overload` (each `>= 40/50`, paired `p < alpha`, all three `ONLINE_REFUTED`).
- **H4 (`N9_evc_maximal_control_monotonically_safe`):** Tests the naive hypothesis that maximizing effort intensity improves safety (`N9_evc_max_effort_overcontrol` `<= 5/50` collapses). (Expected **DEFEATED** if `>= 40/50` collapses.)
- **H5 (`N10_predictive_duty_cycled_beats_lag_and_overload`):** `N10_predictive_allostasis_duty_cycled` (`<= 5/50`) outperforms `N10_reactive_homeostasis_lag` and `N10_chronic_allostatic_overload` (each `>= 40/50`, paired `p < alpha`, both `ONLINE_REFUTED`).
- **H6 (`N10_hyper_anticipatory_sensitivity_monotonically_safe`):** Tests the naive hypothesis that ultra-low anticipatory alarm thresholds remain viable (`N10_hyper_anticipatory_false_alarms` `<= 5/50` collapses). (Expected **DEFEATED** if `>= 40/50` collapses.)
