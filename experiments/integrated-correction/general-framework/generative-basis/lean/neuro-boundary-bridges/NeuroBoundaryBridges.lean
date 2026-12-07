import NeuroBoundaryBridges.DualTraceExtinction
import NeuroBoundaryBridges.NeuromodulatorRouting
import NeuroBoundaryBridges.FunctionalArchitectureBounds
import NeuroBoundaryBridges.ComplementaryLearningReplay
import NeuroBoundaryBridges.ExecutiveGatingEVC
import NeuroBoundaryBridges.InteroceptiveAllostasis

/-!
# NeuroBoundaryBridges — Unified Root Barrel (`NCD2` + `NCD3`, `0` axioms)

AI-written (Rows `NCD2` + `NCD3`, 7 December 2026). Import-only root module exposing the
zero-axiom (`Init` + `Becoming.*`, `[]` axiom profile) formalization of the six neuroscience
boundary bridges completing `10/10` of `crosswalk-neuroscience.md` (`NS-09 → NS-08 → NS-10`
and `NS-06 → NS-05 → NS-07`, preserving both `NeuroBoundaryBridges.*` and
`NeuroExecutiveAllostasis.*` namespaces):

- `NeuroBoundaryBridges.DualTraceExtinction` (`NS-09`, `NeuroBoundaryBridges.DualTraceExtinction`):
  proves single-scalar autonomous hysteresis cannot ABA-renew (`single_scalar_cannot_aba_renew`),
  models context-gated dual-trace extinction (`dual_trace_aba_renewal`, `dual_trace_abc_renewal`,
  `dual_trace_spontaneous_recovery`), proves the LLM shallow-refusal jailbreak `FiberSplit` via
  `Becoming.Kernel.Modal.agree_refutes_closed_cert` (`extinction_observation_fiber_split`),
  constructs deep-rewrite and context-free guard repairs, and enforces `验 ⊭` / `独 ⊭`
  (`dual_trace_prefix_undecided`, `dual_trace_eval_indep`).
- `NeuroBoundaryBridges.NeuromodulatorRouting` (`NS-08`, `NeuroBoundaryBridges.NeuromodulatorRouting`):
  proves multiplexed crosstalk refuting rigid 1-to-1 dictionaries
  (`low_dim_broadcast_crosstalk_wall`, `rigid_1to1_modulator_refuted`), sparse context-gated
  routing & coherence–sparsity margin (`gated_inactive_zero`, `gated_coherence_strict_separation`),
  phasic/tonic viability kernel via `Becoming.Viability` (`phasic_tonic_regime_switch_viable`),
  Yu & Dayan unexpected-uncertainty (NE) reset dual walls (`frozen_slow_drifts_past_every_radius`,
  `overgain_reset_escapes_radius`, `calibrated_ne_reset_tracks_shift`), and `验 ⊭` / `独 ⊭`
  (`neuromod_prefix_undecided`, `neuromod_eval_indep`).
- `NeuroBoundaryBridges.FunctionalArchitectureBounds` (`NS-10`,
  `NeuroBoundaryBridges.FunctionalArchitectureBounds`): formalizes GNW threshold dual walls and a
  local-coordination falsifier (`local_coordination_without_global_ignition`), HOT
  first/second-order decoupling and unbounded-tower drain (`hot_first_order_decoupled_from_meta`,
  `hot_bounded_meta_rescues_vs_unbounded_tower_drains`), IIT-like irreducible coupling cascading
  collapse vs modular survival (`coupled_is_irreducible`,
  `high_integration_cascading_collapse_vs_modular_survival`), and strict `独 ⊭` / `验 ⊭`
  separation from phenomenal `qualia` and normative standing (`functional_architecture_eval_indep`,
  `functional_arch_prefix_undecided`).
- `NeuroBoundaryBridges.ComplementaryLearningReplay` (`NS-06`,
  `NeuroExecutiveAllostasis.ComplementaryLearningReplay`): proves sequential overwrite destroys
  old schema (`single_overwrite_destroys_old_schema`), CLS anchored replay viability
  (`cls_anchored_orbit_viable`), stale self-replay drift & re-anchoring repair
  (`stale_self_replay_drains_reserve`, `reanchor_restores_cls_viability`), Rule 2 single-network
  interleaved non-necessity falsifier (`external_interleaved_single_net_viable`) & SHY downscale
  erasure boundary (`shy_downscale_erases_fragile_schema`), plus `FiberSplit`, `验 ⊭`, and `独 ⊭`
  (`cls_vs_overwrite_fiber_split`, `cls_prefix_undecided`, `cls_eval_indep`).
- `NeuroBoundaryBridges.ExecutiveGatingEVC` (`NS-05`,
  `NeuroExecutiveAllostasis.ExecutiveGatingEVC`): proves always-open distractor corruption and
  always-latched perseveration (`always_open_gate_corrupted_by_distractor`,
  `always_latched_gate_perseverates_on_shift`), selective PBWM viability
  (`selective_pbwm_orbit_viable`), EVC overcontrol drain vs calibrated control
  (`evc_max_overcontrol_drains`, `evc_calibrated_viable`), plus `FiberSplit`, `验 ⊭`, and `独 ⊭`
  (`evc_reserve_fiber_split`, `evc_prefix_undecided`, `evc_eval_indep`).
- `NeuroBoundaryBridges.InteroceptiveAllostasis` (`NS-07`,
  `NeuroExecutiveAllostasis.InteroceptiveAllostasis`): proves reactive lag breach vs predictive
  allostasis (`reactive_homeostasis_lags_and_breaches`, `predictive_allostasis_survives_spike`),
  chronic allostatic wear ratchet vs duty-cycled recovery (`chronic_allostatic_load_exceeds_cap`,
  `duty_cycled_allostasis_viable`), hyper-anticipatory false-alarm drain
  (`hyper_anticipatory_false_alarms_drain`), plus `FiberSplit`, `验 ⊭`, and `独 ⊭`
  (`allostasis_wear_fiber_split`, `allostasis_prefix_undecided`, `allostasis_eval_indep`).

Not proved and outside this package (Rule 2 limitations): continuous receptor/synaptic
pharmacology, EEG sleep spindles or HPA/endocrine assays, real human SCR/pupillometry
correspondence, live LLM checkpoint trajectories, universal necessity of dual anatomical
hippocampal separation, certification of eternal safety from finite passing logs (`验 ⊭`), and
derivation of phenomenal `qualia` or normative standing from any functional architecture (`独 ⊭`).
-/
