# CompressionSpillover (`Row CS1`, L1 `0`-Axiom `Init`-Only)

Pure `0`-axiom (`[]`), `Init`-only L1 Lean 4 formalization of **Compression Spillover, Four-Phase Scope Genesis, Architectural Internalization, & the Scaling De-Generalization Wall** under `leanprover/lean4:v4.30.0-rc2` (`-DwarningAsError=true`, `LEAN_NUM_THREADS=2`), with zero `Mathlib`, zero `UniversalKernel`, zero `sorry`, zero `private`/`lemma`, zero `propext`/`Classical.choice`/`Quot.sound`, and zero Gate 2/3a/3b/3c/4 violations.

## Modules & Exported Theorems

1. **[`CompressionSpillover/PrefixAndCapacityObstruction.lean`](CompressionSpillover/PrefixAndCapacityObstruction.lean)**
   - `finite_prefix_refutes_exact_oneWay_separator` (`Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`)
   - `prefix_factored_separator_impossible`
   - `sound_exclusion_rule_drops_latent_feeder` (`Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad`, `prefix_factored_closed`)
   - `bounded_capacity_forces_regime_fiberSplit` (`Becoming.Kernel.FiniteCounting.no_injective_into_shorter_list`, `Becoming.revisits_within`)
   - `exact_feeder_tracking_capacity_lower_bound` (`InfoTheoryClosure.ContextSideInfo.single_polymorphic_op_one_vs_k`)
   - `asymmetry_of_finite_refutation_vs_certification` (`验 ⊭`: active extraction within `T` is finitely refutable on `prefixOf T`, whereas permanent irrelevance is uncertifiable on every `prefixOf T`)
   - `natTrace_finite_refutation_vs_certification_witness`

2. **[`CompressionSpillover/FiberSpilloverGenesis.lean`](CompressionSpillover/FiberSpilloverGenesis.lean)**
   - `viable_compressed_policy_carries_oneWay_bearer` & `viable_compressed_formation_policy_carries_oneWay_bearer` (`Becoming.Kernel.Modal.merged_reads_alike`)
   - `spillover_strictly_widens_beyond_endogenous_scope` (`ScopeOrderFormation.WideningAndFirewall.one_way_bearer_never_in_endogenous_scope`, `Becoming.EvaluativeIndependence.ScopeLt`)
   - `carrying_margin_necessary_and_sufficient_for_spillover`, `carrying_margin_threshold_of_floored`, & `carrying_margin_nonvacuity_witness` (sharp two-way threshold: `spilloverCost ≤ netSurplus` vs `netSurplus < spilloverCost` with concrete non-vacuity witness `marginFormation`)
   - `shared_latent_induces_standpoint_invariant_care` (`Becoming.Boundaries.{StandpointInvariant, BoundaryInvariant, unrestricted_iff_presupposed_along}`)
   - `dual_truncation_vs_spillover` (downward collapse = scope truncation; upward collapse = fiber spillover on a single `FiberSplit` pair)

3. **[`CompressionSpillover/FourPhaseRegimes.lean`](CompressionSpillover/FourPhaseRegimes.lean)**
   - Constructive 6-role finite ecosystem `PhaseWorld` (`Role`: `self`, `inGroupFeeder`, `crossTagLatentFeeder`, `benignOneWay`, `activeParasite`, `stealthParasite`; `SurfaceTag`: `inGroup`, `crossGroup`; `ScopeOrderFormation.EndogenousOrder.ReserveFormation Role`) and five canonical policies (`selfOnlyPolicy`, `tribeTagPolicy`, `exactFeederPolicy`, `blindAllCarePolicy`, `defendedSymmetricPolicy`).
   - `niche_isolation_selects_tribeTag_over_selfOnly_and_outperforms_symmetric` (Phase 1)
   - `cross_tag_mixing_kills_tribeTag_and_selfOnly` (Phase 2)
   - `active_parasite_kills_blindAllCare` (Phase 3)
   - `mixed_bounded_regime_uniquely_selects_defendedSymmetric` (Phase 4 — `MixedBoundedSelectionWitness`)
   - `scarcity_wall_refutes_defendedSymmetric` (Failure Wall 1)
   - `stealth_parasite_wall_breaks_defendedSymmetric` (Failure Wall 2)
   - `scaling_reversal_restores_exactFeeder_and_drops_oneWay` (Failure Wall 3 — AI Capability-Scaling De-Generalization)

4. **[`CompressionSpillover/EvaluativeBoundaryAndSynthesis.lean`](CompressionSpillover/EvaluativeBoundaryAndSynthesis.lean)**
   - `compression_spillover_admits_evaluative_paramIndep` (`独 ⊭`: `Becoming.Kernel.Modal.ParamIndep.cannot_entail` over `SpilloverSystem`)
   - `re_gating_breaks_shared_latent_standpoint_invariance` & `role_surface_re_gating_breaks_standpoint_invariance`
   - `CompressionSpilloverSynthesis` & `compressionSpilloverSynthesisWitness`

5. **[`CompressionSpillover.lean`](CompressionSpillover.lean)**: Root barrel re-exporting all four modules.

## Verification

```bash
LEAN_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1 python3 -B -O \
  experiments/integrated-correction/general-framework/generative-basis/lean/compression-spillover/check_compression_spillover.py

PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest \
  tools/research/tests/test_anti_drift_gates.py -v
```

## Limitations & Failure Walls (Rule 2)

1. **Empirical correspondence (Rule 2 wall):** Whether deployed neural networks, multi-agent systems, or biological lineages instantiate `PhaseWorld`, `ReserveFormation`, or bounded compression `q` is not proved here and must be tested empirically.
2. **Finite-prefix non-certification (`验 ⊭`):** Finite passing prefixes up to any horizon `T` never certify permanent irrelevance or eternal safety (`asymmetry_of_finite_refutation_vs_certification`, `stealth_parasite_wall_breaks_defendedSymmetric`).
3. **Normative non-entailment (`独 ⊭`):** Dynamical persistence, bounded spillover, and scaling reversals never entail ethical stances (`ParamIndep.cannot_entail` in `compression_spillover_admits_evaluative_paramIndep`).
4. **Quantitative & scaling failure walls:** Spillover care collapses under carrying-margin deficit (`scarcity_wall_refutes_defendedSymmetric`), post-prefix stealth extraction (`stealth_parasite_wall_breaks_defendedSymmetric`), and capability/observability scaling (`scaling_reversal_restores_exactFeeder_and_drops_oneWay`).
