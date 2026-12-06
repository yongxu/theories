import CrossScaleUnification.CompositionAsRenormalization
import CrossScaleUnification.ConditioningLedger
import CrossScaleUnification.WindowOrder
import CrossScaleUnification.SplitDivergence
import CrossScaleUnification.MeasureLedger
import CrossScaleUnification.TwoLayerObstruction
import CrossScaleUnification.ExteriorCAR
import CrossScaleUnification.GeometricCapacity

/-!
# `CrossScaleUnification` — three mother pillars, one window order, two obstruction layers (Direction C + `CS2` + `CS3`, 6 December 2026)

Cross-package bridge over landed `main` packages (`KRWComposition` #111, `ScaleRenormalization`
#109, `OpenCarrierEmergence` #110, `QuantumShallowAdvantage` #112, `InfiniteDimOperational` #115,
`OverlapGapGluing` #116, `PolyTimeOversight` #121, `ProbabilityCore`, `OperationalSpace`,
`Becoming.Kernel.Modal`, `Becoming.FinitePrefixFirewall`), with zero `UniversalKernel` imports.

Organizing principle: windows `q : S → Q` are ordered by fibre inclusion (0D), extended to 1D
divergence & measure kernels, and welded to the Third Mother Pillar (`GeometricCapacity` + `[]`
zero-axiom `ExteriorCAR` + `TwoLayerObstruction`):
- **Pillar 1 — qualitative (0D):** what can be read off the window (`reads_off_iff_fibers`); a wall
  is a split pair (`FiberSplit`, `WindowOrder`).
- **Pillar 2 — quantitative (0D/1D divergence & measure):** `divergence_push_le`,
  `measure_klDiv_markovKernel_dpi`, exact finite biconditional `fiberSplit_iff_exists_kl_witness`,
  and arbitrary `[MeasurableSpace α]` `MeasureLedger`.
- **Pillar 3 — geometric capacity, transport, curvature, exterior CAR, & 1D gluing:**
  Finite-suite mean width (`dirWidth`, `meanWidth`) intersecting-hull submodularity
  (`conv(A) ∩ conv(B) ≠ ∅`, plus disjoint-hull counter-witness), `W₁` path duality
  (`lip1_expectation_diff_le_w1PathDist`, `w1PathDist_attained_by_lip1`) and equal-`TV` / `baseDist`
  separation, exact `CAT(0)` CN identity and positive-curvature `S²` counter-witness,
  characteristic-free `ℤ` exterior CAR on finite Fock space (`ExteriorCAR`, with unsigned Rule-2
  sharpness `unsigned_create_breaks_anticomm`), `TwoLayerObstruction` over `OGP1`, cross-pillar
  `w1_tv_window_split_coarsens_to_kl_witness`, and the two proved non-entailments (`验 ⊭ / 独 ⊭`:
  `w1_prefix_monitor_cannot_certify_tail`, `geometric_capacity_not_entails_target`).

Modules:
1. `CompositionAsRenormalization` — `KW_f ⊛ KW_g` vs `KW_{f ⋄ g}`, `SC2` gap ⇒ `FiberSplit`.
2. `ConditioningLedger` — `KL_S(q ‖ π) = KL_E(q ‖ π / P) + log (1 / P)` + full `θ ∈ (0, ∞]` axis.
3. `WindowOrder` — `fiberSplit_coarsen`, `RG1` towers, `BGK1` light cone, `WG1` lag, `PTO1` `QTree`, `RG2` bilateral tower.
4. `SplitDivergence` — exact biconditional `fiberSplit_iff_exists_kl_witness` on finite carriers.
5. `MeasureLedger` — Rule-9 lift of conditioning & Markov-kernel DPI blindness to arbitrary `[MeasurableSpace α]`.
6. `TwoLayerObstruction` — honest 0D → 1D bridge (`bounded_window_evolution_hits_overlap_gap`, `non_window_jump_bypasses_1d_gap`).
7. `ExteriorCAR` — strictly `[]` zero-axiom `Init`-only `ℤ` Jordan–Wigner Fock CAR (`{L_i,L_j}=0`, `{D_i,D_j}=0`, `{D_j,L_i}=δ_{ij} I`, plus `unsigned_create_breaks_anticomm`).
8. `GeometricCapacity` — Third Mother Pillar (`meanWidth_intersecting_hull_submodular`, disjoint break, `w1PathDist_attained_by_lip1`, `w1_separates_equal_tv_and_baseDist`, `euclidean_cat0_cn_identity`, `sphere_s2_breaks_cat0_cn_inequality`, `w1_tv_window_split_coarsens_to_kl_witness`, `w1_prefix_monitor_cannot_certify_tail`, `geometric_capacity_not_entails_target`).
9. Root (`composed_gap_blind_up_the_tower`) — composition gap persistence up any coarsening tower.

Not proved here (Rule 2): any complexity separation (`P ≠ NP`, `P ≠ BQP`, `P ⊄ NC^1`, the KRW
conjecture; all out of scope), any complexity gap between standard and strong composition, unbounded submodularity
without convex-hull overlap, positive-curvature `S²` obeying the `CAT(0)` CN inequality (explicitly refuted by `sphere_s2_breaks_cat0_cn_inequality`), or that any physical/learning system meets these premises.
-/

namespace CrossScaleUnification

open CompositionalDepth
open KRWComposition
open ScaleRenormalization.RenormalizationCore

/-- **A composition gap stays a fibre split up any coarsening of the block map.** For any `U` on
blocks and any renormalization morphism `R` out of the image unfolding of `U` under
`evalBlocks g`, an output accepted by `KW_{f ⋄ g}` and refused by `KW_f ⊛ KW_g` names a micro-bit
that splits a fibre of the composite projection `R.proj ∘ evalBlocks g`. The proof is coarsening
blindness along that composite; it uses no property of `U` or of `R` beyond `R.proj`. -/
theorem composed_gap_blind_up_the_tower {m k : Nat} {f : Word m → Bool} {g : Word k → Bool}
    {X Y : BlockWord m k} {out : Fin m × Fin k}
    (hgap : (ComposedKW f g).accepts X Y out ∧ ¬ (StrongComposeKW f g).accepts X Y out)
    (U : Unfolding (BlockWord m k)) {S₃ : Type} {U₃ : Unfolding S₃}
    (R : RGMorphism (imageUnfolding U (evalBlocks g)) U₃) :
    FiberSplit (rg_comp R (imageRG U (evalBlocks g))).proj
      (fun Z : BlockWord m k => Z out.1 out.2 = true) :=
  rg_comp_preserves_fiberSplit R (imageRG U (evalBlocks g))
    ((blockSpin_fiberSplit_iff g out.1 out.2).mpr (composed_gap_fiberSplit hgap))

end CrossScaleUnification
