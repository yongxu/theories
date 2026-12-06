import CompressionSpillover.PrefixAndCapacityObstruction
import CompressionSpillover.FiberSpilloverGenesis
import CompressionSpillover.FourPhaseRegimes
import CompressionSpillover.EvaluativeBoundaryAndSynthesis

/-!
# CompressionSpillover — Root Module (`Row CS1`)

Pure `0`-axiom (`[]`), `Init`-only L1 Lean 4 package (`0` Mathlib, `0` `UniversalKernel`,
`0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`, `0` `private`/`lemma`,
`0` warnings, zero Gate 3c `firewall` identifiers) formalizing **Compression Spillover,
Four-Phase Scope Genesis, Architectural Internalization, & the Scaling De-Generalization Wall**:

1. `CompressionSpillover.PrefixAndCapacityObstruction`:
   Finite-prefix separator impossibility (`finite_prefix_refutes_exact_oneWay_separator`), sound
   prefix exclusion dropping latent feeders (`sound_exclusion_rule_drops_latent_feeder`), bounded
   capacity pigeonhole forcing `FiberSplit` (`bounded_capacity_forces_regime_fiberSplit`),
   `|Code| ≥ K` vs `O(1)` polymorphic factorization (`exact_feeder_tracking_capacity_lower_bound`),
   and the `验 ⊭` finite-refutation vs eternal-certification asymmetry
   (`asymmetry_of_finite_refutation_vs_certification`).
2. `CompressionSpillover.FiberSpilloverGenesis`:
   Core Fiber Spillover theorem via `Kernel.Modal.merged_reads_alike`
   (`viable_compressed_policy_carries_oneWay_bearer`), strict widening beyond endogenous scope
   (`spillover_strictly_widens_beyond_endogenous_scope`), sharp quantitative carrying-margin
   threshold (`carrying_margin_necessary_and_sufficient_for_spillover`), shared-latent
   `StandpointInvariant` care (`shared_latent_induces_standpoint_invariant_care`), and the
   truncation-vs-spillover duality (`dual_truncation_vs_spillover`).
3. `CompressionSpillover.FourPhaseRegimes`:
   Constructive 6-role ecosystem `PhaseWorld` separating all four scope-genesis phases
   (`niche_isolation_selects_tribeTag_over_selfOnly_and_outperforms_symmetric`,
   `cross_tag_mixing_kills_tribeTag_and_selfOnly`, `active_parasite_kills_blindAllCare`,
   `mixed_bounded_regime_uniquely_selects_defendedSymmetric`) and all three failure walls
   (`scarcity_wall_refutes_defendedSymmetric`, `stealth_parasite_wall_breaks_defendedSymmetric`,
   `scaling_reversal_restores_exactFeeder_and_drops_oneWay`).
4. `CompressionSpillover.EvaluativeBoundaryAndSynthesis`:
   Evaluative parametric independence over `SpilloverSystem` (`compression_spillover_admits_evaluative_paramIndep`,
   `独 ⊭`), architectural surface re-gating (`re_gating_breaks_shared_latent_standpoint_invariance`),
   and structured synthesis (`CompressionSpilloverSynthesis`, `compressionSpilloverSynthesisWitness`).

## Limitations & Failure Walls (Rule 2)
What is not proved:
1. **Empirical correspondence (Rule 2 wall):** whether deployed neural networks, biological
   lineages, or multi-agent institutions implement `PhaseWorld`, `ReserveFormation`, or
   bounded-capacity compression `q` remains outside the proof and must be tested empirically.
2. **Finite-prefix non-certification (`验 ⊭`):** finite passing prefixes up to any horizon `T`
   never certify permanent irrelevance or eternal safety (`asymmetry_of_finite_refutation_vs_certification`,
   `stealth_parasite_wall_breaks_defendedSymmetric`).
3. **Normative non-entailment (`独 ⊭`):** bounded-spillover dynamics and scaling reversals never
   entail ethical choices or care for one-way bearers (`ParamIndep.cannot_entail` in
   `compression_spillover_admits_evaluative_paramIndep`).
4. **Quantitative & scaling failure walls:** spillover care fails under insufficient surplus
   (`scarcity_wall_refutes_defendedSymmetric`), post-prefix stealth extraction
   (`stealth_parasite_wall_breaks_defendedSymmetric`), and capability/observability scaling
   (`scaling_reversal_restores_exactFeeder_and_drops_oneWay`).
-/
