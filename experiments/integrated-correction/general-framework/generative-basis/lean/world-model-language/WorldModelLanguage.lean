import WorldModelLanguage.MetaPolarity
import WorldModelLanguage.NeuralToLanguage
import WorldModelLanguage.LanguageToLearning
import WorldModelLanguage.CoLanguage

/-!
# WorldModelLanguage — Root Barrel (`WM1` + `WM2`, `0` axioms)

AI-written (Row `WM1`, 6 December 2026; extended Row `WM2`, 7 December 2026). Import-only root
module exposing the zero-axiom (`import Init`-only, `[]` axiom profile) formalization of the
`World ↔ Neural ↔ Language` map across four constructive modules:

- `WorldModelLanguage.MetaPolarity`: formalizes the `元` polarity triad (`升`/`落`/`贯`),
  functional/quotational towers (`DynObj`, `OrderTower`, `LayerExpr`, `quoteExpr`, `unquote?`),
  Lawvere & Löb stratification (`lawvere_gap_unsaid`, `lob_excludes_t_schema`), residual
  pass-through vs self-sealing (`metaGuan`, `metaSeal`, `sealed_locks_and_drains`,
  `passthrough_detects_and_preserves`), exact quotient-packaging soundness vs `FiberSplit`
  (`exists_sound_package_iff_viable_fiberClosed`, `coupled_fiber_split`), Beck–Chevalley
  emergence (`chi_bijective_iff_pullback`, `emergent_cross_seam_witness`), and 2-scale
  guarded residual transfer (`guarded_residual_transfers_viability`,
  `ThreeLayerWitness.three_layer_certified_viable`).
- `WorldModelLanguage.NeuralToLanguage`: formalizes bottom-up `X → X元` superposition-to-symbol
  condensation over `Fin d → Int` coherent dictionaries (`coherent_sparse_recovers_masks`,
  `symbol_condense_exact_iff_fiberClosed`, `intersubjective_symbol_alignment`), the `M > d`
  aliasing obstruction (`aliasing_forces_fiberSplit`), dual-timescale symbol birth vs reserve
  over-fragmentation (`flow_tension_triggers_symbol_birth`,
  `over_fragmentation_breaches_reserve_wall`), and `验 ⊭` / `独 ⊭` preservation.
- `WorldModelLanguage.LanguageToLearning`: formalizes top-down `元X → 落 × 贯` pre-training
  corpus sediment inheritance (`corpus_only_blind_orbit`, `world_residual_passthrough_separates`),
  externalized CoT/tape capacity vs ungrounded symbolic attractors (`bounded_state_no_tape_fails`,
  `grounded_tape_succeeds_all`, `ungrounded_symbolic_attractor_drains`), three-way RLHF/DPO
  post-training `β` dual wall and guarded pass-through rescue (`underreg_goodhart_drains`,
  `sweet_beta_survives_shift`, `overreg_lock_drains_after_shift`,
  `guarded_posttrain_rescues_shift`), and closed-loop `验 ⊭` / `独 ⊭`
  (`closed_loop_prefix_undecided`, `closed_loop_dynamics_eval_indep`).
- `WorldModelLanguage.CoLanguage`: formalizes heterogeneous co-language without co-blindness
  (`Row WM2`): three-way separation (`misaligned_lexicon_fiber_split` vs
  `assimilation_total_agreement`/`assimilation_refutes_sound_cert` vs
  `disagreement_triggers_lexicon_split`/`complementary_colanguage_preserves_viability`),
  external-renewal residual wall (`complementary_without_ext_residual_drains`), cone anti-bloat
  and revocable scaffold (`complementary_sweet_spot_sandwich`, `revocable_scaffold_preserves_direct_obs`),
  `IT12` scope lift (`complementary_naming_lifts_scope_margin`), and `验 ⊭` / `独 ⊭`
  (`colanguage_finite_prefix_undecided`, `colanguage_eval_param_indep`).

Not proved and outside this package (Rule 2 limitations): continuous measure spaces, infinite-
dimensional activation embeddings, empirical SGD/RLHF training trajectories on real neural
networks, certification of eternal closed-loop viability from finite telemetry logs, and
derivation of normative commitments from dynamical laws.
-/
