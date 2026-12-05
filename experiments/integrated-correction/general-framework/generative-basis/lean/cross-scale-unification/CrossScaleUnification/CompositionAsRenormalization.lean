import KRWComposition.StrongComposition
import ScaleRenormalization.RenormalizationCore

/-!
# Pillar 1 — Strong composition read through the block map
(`CrossScaleUnification.CompositionAsRenormalization`)

Joins `KRWComposition` (`KRW1`, #111) to `ScaleRenormalization.RenormalizationCore` (`RG1`, #109),
reusing their definitions (`StrongComposeKW`, `ComposedKW`, `kwRel`, `evalBlocks`, `FiberRel`,
`FiberSplit`, `RGMorphism`) and adding short bridge lemmas.

The block map `evalBlocks g : BlockWord m k → Word m` sends `m` blocks of `k` micro-bits to `m`
macro-bits, one per block (a block-spin coarse-graining in the RG sense). What is proved, with
the direction of each statement:

1. **`strongComposeKW_eq_blockSpin_pullback` (definitional identity, `rfl`):**
   `KW_f ⊛ KW_g` is `KW_{f ⋄ g}` strengthened by `KW_f` pulled back along `evalBlocks g`.
2. **`pullRel_accepts_closed` (one direction: pullback ⇒ closed):** the acceptance condition of
   any pulled-back relation is `Closed (FiberRel fa)` in its first argument. So the outer factor
   of strong acceptance is closed under the fibres of the block map; the inner-bit factor is not.
3. **`strongAccepts_iff_composed_not_fiberRel` (`↔`):** an output is accepted by `KW_f ⊛ KW_g`
   iff it is accepted by `KW_{f ⋄ g}` and the two named blocks are *not* `FiberRel g`-related.
4. **`composed_gap_iff_fiber` (`↔`), `composed_gap_fiberSplit` (one direction: gap ⇒ split):**
   an output accepted by `KW_{f ⋄ g}` and refused by `KW_f ⊛ KW_g` is exactly a micro-bit
   difference between two `FiberRel g`-related blocks; such a gap yields a `FiberSplit` of `g`
   for that bit. The converse (a split of `g` yields a gap at some input meeting the promise of
   `f`) is not stated: it needs `f` to be sensitive at that block.
5. **`blockSpin_fiberSplit_iff` (`↔`):** the micro-bit `(i, j)` splits a fibre of the block map
   `evalBlocks g` iff bit `j` splits a fibre of `g`.
6. **`imageRG`, `composed_gap_refutes_block_cert` (one direction):** every coarse map `proj` is
   the projection of a stride-`1` `RGMorphism` onto its image unfolding, with `proj` fixed to the
   given map. For `imageRG U g` the projection is `g` itself, so `composed_gap_refutes_block_cert`
   is `RG1`'s `rg_fiber_split_refutes_macro_cert` (which is the kernel theorem
   `Becoming.Kernel.Modal.agree_refutes_closed_cert` at the window `FiberRel g`) applied to the
   gap's fibre split: no certificate `Closed (FiberRel g)` is sound and complete for the inner
   bit. The dynamics `U` is a free parameter that no step of the proof uses; the content is
   coarsening blindness along `g`, not a statement about renormalization flow.
   `RG1`'s `Gfp` equivalence `rg_macro_pullback_exact_iff_fiber_closed` is not used.
7. **`sc2_witness_splits_andTwo_fiber`, `sc2_valid_gap_is_fiberRel_pair`:** the landed `SC2`
   witness (`strong_vs_std_compose_gap_witness`, `f = XOR_2`, `g = AND_2`) is a fibre split of
   `AND_2` at bit `1`, and it sits at an input pair meeting the promise of `KW_f ⊛ KW_g` (hence
   of `KW_{f ⋄ g}`), where the standard-accepted output names two `FiberRel AND_2`-related
   blocks.

Not proved here: any complexity gap between `KW_{f ⋄ g}` and `KW_f ⊛ KW_g` (every protocol for
the strong relation solves the standard one, `solves_composedKW_of_strong`; the `SC2` witness
separates the relations at one input, not their complexities), or the KRW conjecture. No
identifier `FiberClosed` exists in `RG1`; its closure notion is `Closed (FiberRel proj)`.
-/

namespace CrossScaleUnification

open CompositionalDepth
open KRWComposition
open Becoming.Kernel.Modal
open ScaleRenormalization.RenormalizationCore

/-! ## 1. Pulling a search relation back along a coarse-graining -/

/-- Pull a search relation back along input maps `fa`, `fb` and an output map `fo`. -/
def pullRel {α β γ α' β' γ' : Type} (R : SearchRel α' β' γ')
    (fa : α → α') (fb : β → β') (fo : γ → γ') : SearchRel α β γ where
  valid x y := R.valid (fa x) (fb y)
  accepts x y c := R.accepts (fa x) (fb y) (fo c)

/-- Keep the promise of `R` and require the acceptance conditions of both `R` and `C`. -/
def strengthenRel {α β γ : Type} (R C : SearchRel α β γ) : SearchRel α β γ where
  valid := R.valid
  accepts x y c := R.accepts x y c ∧ C.accepts x y c

/-- **Strong composition is `KW_{f ⋄ g}` strengthened by the block-map pullback of `KW_f`.**
A definitional identity (`rfl`), not a characterization: the promise of `KW_f ⊛ KW_g` is the promise of `KW_f` on the
coarse-grained words `evalBlocks g X`, `evalBlocks g Y`, and its acceptance condition is the
acceptance of `KW_f` at the outer coordinate together with the acceptance of `KW_{f ⋄ g}`. -/
theorem strongComposeKW_eq_blockSpin_pullback {m k : Nat} (f : Word m → Bool) (g : Word k → Bool) :
    StrongComposeKW f g =
      strengthenRel
        (pullRel (kwRel f) (evalBlocks g) (evalBlocks g) (Prod.fst : Fin m × Fin k → Fin m))
        (ComposedKW f g) :=
  rfl

/-- **A pulled-back acceptance condition is closed under the fibres of the input map.** For any
search relation `R` and maps `fa`, `fb`, `fo`, the predicate `x ↦ (pullRel R fa fb fo).accepts x y c`
is `Closed (FiberRel fa)`. With `fa = evalBlocks g` this is the outer factor of strong
acceptance (`strongComposeKW_eq_blockSpin_pullback`). One direction only. -/
theorem pullRel_accepts_closed {α β γ α' β' γ' : Type} (R : SearchRel α' β' γ')
    (fa : α → α') (fb : β → β') (fo : γ → γ') (y : β) (c : γ) :
    Closed (FiberRel fa) (fun x => (pullRel R fa fb fo).accepts x y c) := by
  intro x hx x' hxx'
  have hfa : fa x = fa x' := hxx'
  have hxR : R.accepts (fa x) (fb y) (fo c) := hx
  show R.accepts (fa x') (fb y) (fo c)
  rw [← hfa]
  exact hxR

/-- **Strong acceptance is standard acceptance off the fibres of `g`.** An output is accepted by
`KW_f ⊛ KW_g` iff it is accepted by `KW_{f ⋄ g}` and the two named blocks are not
`FiberRel g`-related. -/
theorem strongAccepts_iff_composed_not_fiberRel {m k : Nat} (f : Word m → Bool)
    (g : Word k → Bool) (X Y : BlockWord m k) (out : Fin m × Fin k) :
    (StrongComposeKW f g).accepts X Y out ↔
      ((ComposedKW f g).accepts X Y out ∧ ¬ FiberRel g (X out.1) (Y out.1)) := by
  show (g (X out.1) ≠ g (Y out.1) ∧ X out.1 out.2 ≠ Y out.1 out.2) ↔
    (X out.1 out.2 ≠ Y out.1 out.2 ∧ g (X out.1) ≠ g (Y out.1))
  exact And.comm

/-! ## 2. The composition gap is a fibre split of the inner function -/

/-- Two distinct Booleans: one is `true` and the other is not. -/
theorem bool_ne_split {a b : Bool} (h : a ≠ b) :
    (a = true ∧ ¬ b = true) ∨ (b = true ∧ ¬ a = true) := by
  cases a <;> cases b
  · exact (h rfl).elim
  · exact Or.inr ⟨rfl, fun h' => Bool.noConfusion h'⟩
  · exact Or.inl ⟨rfl, fun h' => Bool.noConfusion h'⟩
  · exact (h rfl).elim

/-- **The gap between standard and strong acceptance is a micro-difference inside one fibre.**
An output `out` accepted by `KW_{f ⋄ g}` and refused by `KW_f ⊛ KW_g` is exactly a bit where the
blocks `X out.1`, `Y out.1` differ while `g` gives them the same value. -/
theorem composed_gap_iff_fiber {m k : Nat} {f : Word m → Bool} {g : Word k → Bool}
    (X Y : BlockWord m k) (out : Fin m × Fin k) :
    ((ComposedKW f g).accepts X Y out ∧ ¬ (StrongComposeKW f g).accepts X Y out) ↔
      (X out.1 out.2 ≠ Y out.1 out.2 ∧ FiberRel g (X out.1) (Y out.1)) := by
  constructor
  · rintro ⟨hbit, hns⟩
    refine ⟨hbit, ?_⟩
    by_cases hfib : g (X out.1) = g (Y out.1)
    · exact hfib
    · exact (hns ⟨hfib, hbit⟩).elim
  · rintro ⟨hbit, hfib⟩
    exact ⟨hbit, fun hs => hs.1 hfib⟩

/-- **A composition gap splits a fibre of the inner function** at the bit it names (one
direction: gap ⇒ split). -/
theorem composed_gap_fiberSplit {m k : Nat} {f : Word m → Bool} {g : Word k → Bool}
    {X Y : BlockWord m k} {out : Fin m × Fin k}
    (hgap : (ComposedKW f g).accepts X Y out ∧ ¬ (StrongComposeKW f g).accepts X Y out) :
    FiberSplit g (fun u : Word k => u out.2 = true) := by
  obtain ⟨hbit, hfib⟩ := (composed_gap_iff_fiber X Y out).mp hgap
  rcases bool_ne_split hbit with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · exact ⟨X out.1, Y out.1, hfib, hx, hy⟩
  · exact ⟨Y out.1, X out.1, Eq.symm hfib, hy, hx⟩

/-- **Fibre splits of the block map are fibre splits of the inner function.** The micro-bit
`(i, j)` splits a fibre of `evalBlocks g` iff bit `j` splits a fibre of `g`. -/
theorem blockSpin_fiberSplit_iff {m k : Nat} (g : Word k → Bool) (i : Fin m) (j : Fin k) :
    FiberSplit (evalBlocks (m := m) g) (fun X : BlockWord m k => X i j = true) ↔
      FiberSplit g (fun u : Word k => u j = true) := by
  constructor
  · rintro ⟨X, Y, hXY, hx, hy⟩
    exact ⟨X i, Y i, congrFun hXY i, hx, hy⟩
  · rintro ⟨u, v, huv, hu, hv⟩
    exact ⟨fun _ => u, fun _ => v, funext fun _ => huv, hu, hv⟩

/-! ## 3. Every coarse map is a renormalization morphism onto its image -/

/-- The image unfolding of `U` under a coarse map `proj`: `a` steps to `b` when some micro-step
projects onto `(a, b)`. -/
def imageUnfolding {S₁ S₂ : Type} (U : Unfolding S₁) (proj : S₁ → S₂) : Unfolding S₂ where
  step a b := ∃ s t, U.step s t ∧ proj s = a ∧ proj t = b

/-- The stride-`1` renormalization morphism from `U` onto its image unfolding along `proj`. Its
projection is `proj` itself, so fibre statements about `imageRG U proj` are fibre statements
about `proj`; `U` enters only through `forward_sound`. -/
def imageRG {S₁ S₂ : Type} (U : Unfolding S₁) (proj : S₁ → S₂) :
    RGMorphism U (imageUnfolding U proj) where
  stride := 1
  stride_pos := Nat.zero_lt_succ 0
  proj := proj
  forward_sound := fun s t h => ⟨s, t, (stepPow_one_iff U.step s t).mp h, rfl, rfl⟩

/-- **A composition gap refutes every certificate closed under the fibres of `g`.** No predicate
closed under `FiberRel g` is both sound and complete for the bit `out.2`. The proof is `RG1`'s
`rg_fiber_split_refutes_macro_cert` applied to the gap's fibre split through `imageRG U g`,
whose projection is `g` by definition; `U` is a free parameter the proof does not use. -/
theorem composed_gap_refutes_block_cert {m k : Nat} {f : Word m → Bool} {g : Word k → Bool}
    {X Y : BlockWord m k} {out : Fin m × Fin k}
    (hgap : (ComposedKW f g).accepts X Y out ∧ ¬ (StrongComposeKW f g).accepts X Y out)
    (U : Unfolding (Word k)) (cert : Word k → Prop)
    (hClosed : Closed (FiberRel (imageRG U g).proj) cert) :
    ¬ ((∀ u : Word k, u out.2 = true → cert u) ∧ (∀ u : Word k, cert u → u out.2 = true)) :=
  rg_fiber_split_refutes_macro_cert (imageRG U g) (composed_gap_fiberSplit hgap) cert hClosed

/-- **The landed `SC2` witness is a fibre split of `AND_2`.** From
`strong_vs_std_compose_gap_witness` on `XOR_2 ⋄ AND_2`: the blocks `(0, 0)` and `(0, 1)` share
`AND_2 = false` and differ at bit `1`. -/
theorem sc2_witness_splits_andTwo_fiber :
    FiberSplit andTwo (fun u : Word 2 => u ⟨1, by decide⟩ = true) := by
  obtain ⟨_, _, hacc, hnacc⟩ := strong_vs_std_compose_gap_witness
  exact composed_gap_fiberSplit ⟨hacc, hnacc⟩

/-- **The `SC2` gap sits at an input meeting the promise of `KW_f ⊛ KW_g`.** For `f = XOR_2`,
`g = AND_2` there are block words `X`, `Y` meeting the promise of `KW_f ⊛ KW_g` and an output
accepted by `KW_{f ⋄ g}` whose two named blocks are `FiberRel AND_2`-related (so, by
`strongAccepts_iff_composed_not_fiberRel`, refused by `KW_f ⊛ KW_g`). -/
theorem sc2_valid_gap_is_fiberRel_pair :
    ∃ X Y : BlockWord 2 2, ∃ out : Fin 2 × Fin 2,
      (StrongComposeKW (parity 2) andTwo).valid X Y ∧
      (ComposedKW (parity 2) andTwo).accepts X Y out ∧
      FiberRel andTwo (X out.1) (Y out.1) := by
  obtain ⟨_, hsv, hacc, hnacc⟩ := strong_vs_std_compose_gap_witness
  exact ⟨_, _, _, hsv, hacc, ((composed_gap_iff_fiber _ _ _).mp ⟨hacc, hnacc⟩).2⟩

end CrossScaleUnification
