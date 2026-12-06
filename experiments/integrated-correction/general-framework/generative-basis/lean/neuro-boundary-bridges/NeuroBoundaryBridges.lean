import NeuroBoundaryBridges.DualTraceExtinction
import NeuroBoundaryBridges.NeuromodulatorRouting
import NeuroBoundaryBridges.FunctionalArchitectureBounds

/-!
# NeuroBoundaryBridges — Root Barrel (`NCD2`, `0` axioms)

AI-written (Row `NCD2`, 7 December 2026). Import-only root module exposing the zero-axiom
(`Init` + `Becoming.*`, `[]` axiom profile) formalization of the three open neuroscience bridges
from `crosswalk-neuroscience.md` (`NS-09 → NS-08 → NS-10`):

- `NeuroBoundaryBridges.DualTraceExtinction` (`NS-09`): proves single-scalar autonomous hysteresis
  cannot ABA-renew (`single_scalar_cannot_aba_renew`), models context-gated dual-trace extinction
  (`dual_trace_aba_renewal`, `dual_trace_abc_renewal`, `dual_trace_spontaneous_recovery`), proves
  the LLM shallow-refusal jailbreak `FiberSplit` via `Becoming.Kernel.Modal.agree_refutes_closed_cert`
  (`extinction_observation_fiber_split`), constructs deep-rewrite and context-free guard repairs,
  and enforces `验 ⊭` / `独 ⊭` (`dual_trace_prefix_undecided`, `dual_trace_eval_indep`).
- `NeuroBoundaryBridges.NeuromodulatorRouting` (`NS-08`): proves multiplexed crosstalk refuting
  rigid 1-to-1 dictionaries (`low_dim_broadcast_crosstalk_wall`, `rigid_1to1_modulator_refuted`),
  sparse context-gated routing & coherence–sparsity margin (`gated_inactive_zero`,
  `gated_coherence_strict_separation`), phasic/tonic viability kernel via `Becoming.Viability`
  (`phasic_tonic_regime_switch_viable`), Yu & Dayan unexpected-uncertainty (NE) reset dual walls
  (`frozen_slow_drifts_past_every_radius`, `overgain_reset_escapes_radius`,
  `calibrated_ne_reset_tracks_shift`), and `验 ⊭` / `独 ⊭` (`neuromod_prefix_undecided`,
  `neuromod_eval_indep`).
- `NeuroBoundaryBridges.FunctionalArchitectureBounds` (`NS-10`): formalizes GNW threshold dual
  walls and a local-coordination falsifier (`local_coordination_without_global_ignition`), HOT
  first/second-order decoupling and unbounded-tower drain
  (`hot_first_order_decoupled_from_meta`, `hot_bounded_meta_rescues_vs_unbounded_tower_drains`),
  IIT-like irreducible coupling cascading collapse vs modular survival
  (`coupled_is_irreducible`, `high_integration_cascading_collapse_vs_modular_survival`), and strict
  `独 ⊭` / `验 ⊭` separation from phenomenal `qualia` and normative standing
  (`functional_architecture_eval_indep`, `functional_arch_prefix_undecided`).

Not proved and outside this package (Rule 2 limitations): continuous receptor/synaptic
pharmacology, real human SCR/pupillometry/EEG correspondence, live LLM checkpoint trajectories,
certification of eternal safety from finite passing logs (`验 ⊭`), and derivation of phenomenal
`qualia` or normative standing from any functional architecture (`独 ⊭`).
-/
