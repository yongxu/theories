import CrossScaleUnification.CompositionAsRenormalization
import CrossScaleUnification.ConditioningLedger
import CrossScaleUnification.WindowOrder
import CrossScaleUnification.SplitDivergence

/-!
# `CrossScaleUnification` — one window order, two invariants (Direction C, 6 December 2026)

Cross-package bridge over landed `main` packages (`KRWComposition` #111, `ScaleRenormalization`
#109, `OpenCarrierEmergence` #110, `QuantumShallowAdvantage` #112, `ProbabilityCore`,
`Becoming.Kernel.Modal`), with zero `UniversalKernel` imports. It reuses the landed definitions
and adds short bridge lemmas; some of these (for example `fiberSplit_coarsen`) are a few lines
that restate a pattern already used inside the landed packages rather than calling a landed
theorem.

Organizing principle: windows `q : S → Q` are ordered by fibre inclusion. Along this order two
quantities are monotone:
- **qualitative:** what can be read off the window (`reads_off_iff_fibers`); a wall is a split
  pair (`FiberSplit`);
- **quantitative:** relative entropy of push-forwards (`divergence_push_le`); every wall yields
  a zero of coarse divergence that a property still sees (`fiber_split_kl_witness`, one
  direction).

Modules:
1. `CompositionAsRenormalization` — `KW_f ⊛ KW_g` is, by `rfl`, `KW_{f ⋄ g}` strengthened by
   `KW_f` pulled back along the block map `evalBlocks g`; strong acceptance is standard
   acceptance off `FiberRel g` (`↔`); the `SC2` gap yields a fibre split of `g` (one
   direction), which feeds `RG1`'s fibre wall through `imageRG`, whose projection is `g`
   itself.
2. `ConditioningLedger` — `KL_S(q ‖ π) = KL_E(q ‖ π / P) + log (1 / P)`; `KRW1`'s `SC5` density
   lemma (uniform prior), the Dirac identity (singleton `E`), the vanishing-mass wall, and the
   exact conditioning gap on the Donsker–Varadhan `θ`-axis are its cases.
3. `WindowOrder` — split pairs persist under coarsening and up `RG1` towers; `BGK1`'s light cone
   and `WG1`'s lag window are windows, and their walls are the kernel theorem
   `agree_refutes_closed_cert` at those windows.
4. `SplitDivergence` — a fibre split yields, for every full-support prior, a full-support
   distribution invisible to the window and visible to the property.
5. Root (`composed_gap_blind_up_the_tower`) — a composition gap stays a fibre split of every
   composite `rg_comp R (imageRG U (evalBlocks g))`. Since the projection of that composite is
   `R.proj ∘ evalBlocks g`, this is coarsening blindness (`fiberSplit_coarsen`) along function
   composition; the micro dynamics `U` and the macro dynamics of `R` play no role in the proof.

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
