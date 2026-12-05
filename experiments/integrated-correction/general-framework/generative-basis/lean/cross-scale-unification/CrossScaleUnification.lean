import CrossScaleUnification.CompositionAsRenormalization
import CrossScaleUnification.ConditioningLedger
import CrossScaleUnification.WindowOrder
import CrossScaleUnification.SplitDivergence

/-!
# `CrossScaleUnification` — one window order, two invariants (Direction C, 6 December 2026)

Cross-package bridge over landed `main` packages (`KRWComposition` #111, `ScaleRenormalization`
#109, `OpenCarrierEmergence` #110, `QuantumShallowAdvantage` #112, `ProbabilityCore`,
`Becoming.Kernel.Modal`), with zero `UniversalKernel` imports and no duplicated mathematics.

Organizing principle: windows `q : S → Q` are ordered by fibre inclusion. Along this order two
quantities are monotone:
- **qualitative:** what can be read off the window (`reads_off_iff_fibers`); a wall is a split
  pair (`FiberSplit`);
- **quantitative:** relative entropy of push-forwards (`divergence_push_le`); a wall is a zero of
  coarse divergence that a property still sees (`fiber_split_kl_witness`).

Modules:
1. `CompositionAsRenormalization` — `KW_f ⊛ KW_g` is `KW_{f ⋄ g}` strengthened by `KW_f` pulled
   back along the block map `evalBlocks g`; the `SC2` gap is a fibre split of `g`, and feeds
   `RG1`'s fibre wall through the image renormalization morphism.
2. `ConditioningLedger` — `KL_S(q ‖ π) = KL_E(q ‖ π / P) + log (1 / P)`; `KRW1`'s `SC5` density
   lemma (uniform prior), the Dirac identity (singleton `E`), the vanishing-mass wall, and the
   exact conditioning gap on the Donsker–Varadhan `θ`-axis are its cases.
3. `WindowOrder` — split pairs persist under coarsening and up `RG1` towers; `BGK1`'s light cone
   and `WG1`'s lag window are windows, and their walls are the kernel theorem
   `agree_refutes_closed_cert` at those windows.
4. `SplitDivergence` — a fibre split yields, for every full-support prior, a full-support
   distribution invisible to the window and visible to the property.
5. Root (`composed_gap_blind_up_the_tower`) — a composition gap stays invisible at every scale
   above the block map.

Not proved here (Rule 2): any complexity separation (`P ≠ NP`, `P ≠ BQP`, `P ⊄ NC^1`, the KRW
conjecture), any complexity gap between standard and strong composition, or that any physical,
learning, or social system meets these premises.
-/

namespace CrossScaleUnification

open CompositionalDepth
open KRWComposition
open ScaleRenormalization.RenormalizationCore

/-- **A composition gap is invisible at every scale above the block map.** For any micro
dynamics `U` on blocks and any renormalization morphism `R` out of the image of `U` under the
block map `evalBlocks g`, an output accepted by `KW_{f ⋄ g}` and refused by `KW_f ⊛ KW_g`
names a micro-bit that splits a fibre of the composite projection. -/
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
