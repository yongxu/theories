import CrossScaleUnification.CompositionAsRenormalization
import CrossScaleUnification.ConditioningLedger
import CrossScaleUnification.WindowOrder
import CrossScaleUnification.SplitDivergence
import CrossScaleUnification.MeasureLedger
import CrossScaleUnification.TwoLayerObstruction

/-!
# `CrossScaleUnification` — one window order, two invariants, two obstruction layers (Direction C + `CS2`, 6 December 2026)

Cross-package bridge over landed `main` packages (`KRWComposition` #111, `ScaleRenormalization`
#109, `OpenCarrierEmergence` #110, `QuantumShallowAdvantage` #112, `InfiniteDimOperational` #115,
`OverlapGapGluing` #116, `PolyTimeOversight` #121, `ProbabilityCore`, `Becoming.Kernel.Modal`),
with zero `UniversalKernel` imports.

Organizing principle: windows `q : S → Q` are ordered by fibre inclusion (0D), extended to 1D
path connectivity (`HasOverlapGap`) and gluing holonomy (`ParitySystem.Contradicts`):
- **qualitative (0D):** what can be read off the window (`reads_off_iff_fibers`); a wall is a split
  pair (`FiberSplit`);
- **quantitative (0D):** relative entropy of push-forwards (`divergence_push_le`,
  `measure_klDiv_markovKernel_dpi`); on finite carriers `FiberSplit` is **iff** a zero-coarse-KL
  positive-property-KL witness (`fiberSplit_iff_exists_kl_witness`);
- **1D connectivity & gluing:** bounded-window solvers are step-stable and trapped by overlap gaps
  (`bounded_window_evolution_hits_overlap_gap`), while global jump solvers escape (`gaussianJumpSolver`).

Modules:
1. `CompositionAsRenormalization` — `KW_f ⊛ KW_g` vs `KW_{f ⋄ g}`, `SC2` gap ⇒ `FiberSplit`.
2. `ConditioningLedger` — `KL_S(q ‖ π) = KL_E(q ‖ π / P) + log (1 / P)` + full `θ ∈ (0, ∞]`
   axis (`tendsto_dv_conditioning_atTop`, `conditioning_axis_full_bridge`, `min_entropy_bound_via_conditioning`).
3. `WindowOrder` — `fiberSplit_coarsen`, `RG1` towers, `BGK1` light cone, `WG1` lag window,
   `PTO1` `QTree` path window, and `RG2` bilateral `ℤ`-tower sampling windows.
4. `SplitDivergence` — exact biconditional `fiberSplit_iff_exists_kl_witness` on finite carriers.
5. `MeasureLedger` — Rule-9 lift of conditioning & Markov-kernel DPI blindness to arbitrary
   `[MeasurableSpace α]` (zero `StandardBorelSpace`) via `WH1`, recovering finite `ConditioningLedger`.
6. `TwoLayerObstruction` — honest 0D → 1D bridge (`bounded_window_evolution_hits_overlap_gap`,
   `non_window_jump_bypasses_1d_gap`, `two_layer_obstruction_synthesis`) over `OGP1`.
7. Root (`composed_gap_blind_up_the_tower`) — composition gap persistence up any coarsening tower.

Not proved here (Rule 2): any complexity separation (`P ≠ NP`, `P ≠ BQP`, `P ⊄ NC^1`, the KRW
conjecture), any complexity gap between standard and strong composition, or that any physical,
learning, or social system meets these premises.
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
