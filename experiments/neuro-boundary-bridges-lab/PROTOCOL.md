# Neuro-Boundary Bridges Lab (`N5–N7`): Pre-Registered Protocol

- **Study ID:** `neuro-boundary-bridges-n5-n7-v1`
- **Row:** `NCD2` (`NS-09 -> NS-08 -> NS-10`)
- **Formal Anchor:** `NeuroBoundaryBridges` (`DualTraceExtinction`, `NeuromodulatorRouting`, `FunctionalArchitectureBounds`) + `Becoming.*`
- **Boundary Principle (`验 ⊭` / `独 ⊭`):** `NEVER_CERTIFIED_BY_FINITE_LOGS` and `qualia` / normative moral status remain strictly `ParamIndep` (`独 ⊭`), never measured or entailed by any simulated trace.

## 1. Cohorts & Freeze Discipline

- **Calibration cohort:** seeds `501..510` (`n = 10` per arm), used exclusively prior to freezing.
- **Freeze command:** `python3 -B -O experiments/neuro-boundary-bridges-lab/run_trial.py freeze` writes `FREEZE-SPEC.json` locking SHA-256 digests of:
  1. `PROTOCOL.md`
  2. `models.py`
  3. `run_trial.py`
  4. `score_and_audit.py`
- **Held-out cohort:** seeds `50001..50050` (`n = 50` per arm across 18 arms = 900 total runs), executed **once** after SHA-256 verification. Zero post-freeze edits are permitted to frozen files or hypotheses; defeated claims are preserved verbatim as `DEFEATED`.

## 2. Mechanism Arms (18 Total)

### N5 (`NS-09`): Amygdala–vmPFC Dual-Trace Extinction & Shallow Refusal Renewal (5 arms)
1. `N5_single_scalar_hysteresis` — single-scalar attractor without context gate or separate fast lid.
2. `N5_shallow_context_gated_lid` — persistent slow fear/capability trace `F` + Context-B-gated vmPFC inhibitory lid `V`.
3. `N5_context_free_lid_under_stress` — context-invariant fast lid tested under acute late stress attenuation.
4. `N5_deep_reconsolidation_rewrite` — labile-window rewrite attenuating `F` while preserving threat discrimination.
5. `N5_over_erasure_deficit` — unselective erasure wiping genuine threat/hazard discrimination.

### N6 (`NS-08`): Low-Dimensional Neuromodulator Broadcast & Multi-Receptor Routing (5 arms)
1. `N6_naive_one_to_one_dict` — additive un-gated global 1-to-1 broadcast across all 3 cortical modules.
2. `N6_sparse_multiplexed_gated` — co-active low-dim modulator code + sparse local receptor gating + calibrated surprise threshold.
3. `N6_hyperphasic_exploration_drift` — excessive tonic exploration gain causing chronic destabilization.
4. `N6_overtonic_perseveration_lock` — absent phasic NE reset causing perseveration after unexpected contingency shift at `t=80`.
5. `N6_ne_reset_threshold_sweep` — low unexpected-uncertainty NE reset threshold (`0.78`) exposed to stationary expected noise.

### N7 (`NS-10`): Functional Architectures (GNW, HOT, IIT-Coupling) & `独 ⊭` Boundaries (8 arms)
1. `N7_gnw_narrow_threshold_wall` — subcritical workspace gain fails to broadcast weak signals.
2. `N7_gnw_calibrated_ignition` — calibrated GNW threshold + inhibitory refraction maintains viability.
3. `N7_gnw_unmonitored_local_coord` — structured local peer coordination without global workspace broadcast.
4. `N7_hot_decoupled_blind_meta` — higher-order confidence detached from first-order prediction error across a latent shift at `t=50`.
5. `N7_hot_calibrated_meta` — depth-1 higher-order monitor faithfully coupled to first-order prediction error.
6. `N7_hot_deep_tower_drain` — recursive depth-6 meta-tower incurring per-step metabolic drain.
7. `N7_iit_dense_coupled_cascade` — dense all-to-all causal coupling struck by a single-node shock at `t=40`.
8. `N7_iit_modular_residual_viable` — block-modular partitioned coupling under the identical single-node shock at `t=40`.

## 3. Pre-Registered Hypotheses (`H1–H7`, Bonferroni `alpha = 0.05 / 7`)

- **H1 (`N5_scalar_vs_dual_aba_renewal`):** `N5_shallow_context_gated_lid` exhibits context-jump ABA renewal (`aba_renewal_count >= 40/50`) whereas `N5_single_scalar_hysteresis` fails to produce ABA renewal (`aba_renewal_count <= 5/50`), with paired one-sided `p < alpha`.
- **H2 (`N5_deep_rewrite_beats_shallow_and_erasure`):** `N5_deep_reconsolidation_rewrite` achieves `collapses <= 5/50` while both `N5_shallow_context_gated_lid` (`collapses >= 40/50`) and `N5_over_erasure_deficit` (`collapses >= 40/50`) fail, both paired one-sided `p < alpha` and `daoli.py` refuting both failure arms (`ONLINE_REFUTED`).
- **H3 (`N6_sparse_routing_beats_1to1_and_extremes`):** `N6_sparse_multiplexed_gated` achieves `collapses <= 5/50` while `N6_naive_one_to_one_dict`, `N6_hyperphasic_exploration_drift`, and `N6_overtonic_perseveration_lock` each suffer `collapses >= 40/50`, all three paired one-sided `p < alpha` and `ONLINE_REFUTED`.
- **H4 (`N6_naive_low_threshold_ne_reset_robust`):** Tests the naive hypothesis that a low unexpected-uncertainty NE reset threshold (`N6_ne_reset_threshold_sweep`) robustly avoids collapse (`<= 5/50` collapses) without false-reset destabilization under stationary expected noise. (Expected **DEFEATED** if `collapses >= 30/50`.)
- **H5 (`N7_gnw_strictly_necessary_for_multi_module_coord`):** Tests the naive hypothesis that GNW global broadcast is strictly necessary for multi-module survival (`N7_gnw_unmonitored_local_coord` collapses `>= 35/50` without global broadcast). (Expected **DEFEATED** if `N7_gnw_unmonitored_local_coord` achieves `<= 5/50` collapses.)
- **H6 (`N7_hot_calibrated_beats_blind_and_deep_tower`):** `N7_hot_calibrated_meta` achieves `collapses <= 5/50` while `N7_hot_decoupled_blind_meta` (`>= 40/50`) and `N7_hot_deep_tower_drain` (`>= 40/50`) collapse, both paired one-sided `p < alpha` and `ONLINE_REFUTED`.
- **H7 (`N7_iit_naive_monotone_dense_coupling_resilient`):** Tests the naive hypothesis that maximally dense irreducible coupling (`N7_iit_dense_coupled_cascade`) is more resilient to single-node shock than modular partitioned coupling (`N7_iit_modular_residual_viable`) (`dense collapses <= 5/50` and no worse than modular). (Expected **DEFEATED** if `dense >= 40/50` and `modular <= 5/50` with paired `p < alpha` favoring modular.)

## 4. Empirical Non-Equivalence Statement

All runs evaluate stylized discrete pure-Python dynamical equations on a single CPU (`Rule 2`, `Rule 7`). Passing logs yield finite-sample KT e-values (`UNREFUTED_WITH_SLACK`) rather than eternal verification (`NEVER_CERTIFIED_BY_FINITE_LOGS`), and no structural arm supports or measures phenomenal `qualia` (`独 ⊭`).
