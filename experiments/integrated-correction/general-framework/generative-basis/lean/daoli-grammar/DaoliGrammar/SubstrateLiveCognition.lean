import DaoliGrammar.Substrate
import DaoliGrammar.PhaseSplits
import DaoliGrammar.UniversalCombinators

/-!
# CognitiveSubstrate.LiveCognition

Objective #2 Breakthrough (`0` axioms, `Init`-only): Formalizes live cognitive
context evolution (`Γ ──e──▶ Γ'`) on top of `ValueBase` & `UniversalCombinators`:
1. `surprise_witnesses_blindness`: A surprise split on a merged fiber refutes any
   static summary-only classifier.
2. `refine_splits_blind_fiber`: Refining a coarse summary with a discriminating bit
   eliminates the blind spot (`proj' s₁ ≠ proj' s₂`) and restores classification.
3. `revocable_expansion_preserves_pullback`: Revocable ontology expansions (`RevExp`)
   preserve exact predicate pullbacks and `VClosed` invariants.
4. `sweet_spot_dominates_extremes` & `sweet_spot_witness`: Proves that burden-bounded
   (`blindnessBurden + reprBurden ≤ budget`) sweet-spot partitions beat both over-coarse
   blind partitions and over-fine budget-exhausting partitions.
5. `frozen_ontology_drains_vs_live_revision_gfp`: Separates a frozen stale regime
   (draining reserve `3 → 1 → 0`) from live surprise-triggered `VStorage` revision
   certifying eternal `VGfp` viability.
-/

set_option genInjectivity false

namespace CognitiveSubstrate

universe u v w

structure CogCtx (S : Type u) (Q : Type v) where
  proj : S → Q
  guard : S → Prop
  cap : Nat

structure RevExp (Q : Type u) (Q' : Type v) where
  embed : Q → Q'
  retract : Q' → Q
  retract_embed : ∀ q : Q, retract (embed q) = q

structure PartitionBurden where
  blindnessBurden : Nat
  reprBurden : Nat

def PartitionBurden.totalBurden (c : PartitionBurden) : Nat :=
  c.blindnessBurden + c.reprBurden

/-- 1. Surprise split on a quotient fiber refutes any static summary classifier,
derived directly from `Becoming.Kernel.Modal.merged_refutes_judge`. -/
theorem surprise_witnesses_blindness {S : Type u} {Q : Type v}
    (ctx : CogCtx S Q) {s₁ s₂ : S}
    (hMerge : ctx.proj s₁ = ctx.proj s₂)
    (hG₁ : ctx.guard s₁) (hNG₂ : ¬ ctx.guard s₂) (C : Q → Prop) :
    ¬ (∀ s : S, C (ctx.proj s) ↔ ctx.guard s) :=
  fun hClf =>
    Becoming.Kernel.Modal.merged_refutes_judge
      (reads := fun (a b : PLift Prop) => a.down ↔ b.down)
      (same := fun (a b : PLift Prop) => a.down ↔ b.down)
      (fun _ _ _ ha hb => ha.symm.trans hb)
      (D := fun _ => True) (q := ctx.proj) (f := fun s => PLift.up (ctx.guard s))
      (s := s₁) (t := s₂) trivial trivial hMerge
      (fun hIff => hNG₂ (hIff.mp hG₁))
      ⟨fun q => PLift.up (C q), fun u _ => hClf u⟩

/-- 2. Surprise-driven refinement splits the blind fiber and separates `s₁` from `s₂`. -/
theorem refine_splits_blind_fiber {S : Type u} {Q : Type v}
    (proj : S → Q) (d : S → Bool) {s₁ s₂ : S}
    (hd₁ : d s₁ = true) (hd₂ : d s₂ = false) :
    (fun s => (proj s, d s)) s₁ ≠ (fun s => (proj s, d s)) s₂ ∧
      ∃ C' : (Q × Bool) → Prop,
        C' (proj s₁, d s₁) ∧ ¬ C' (proj s₂, d s₂) := by
  refine ⟨fun h => ?_, ?_⟩
  · have hSnd : d s₁ = d s₂ := congrArg Prod.snd h
    rw [hd₁, hd₂] at hSnd
    exact Bool.noConfusion hSnd
  · refine ⟨fun p => p.2 = true, hd₁, ?_⟩
    intro h
    rw [hd₂] at h
    exact Bool.noConfusion h

/-- 3. Revocable ontology expansion preserves exact pullback predicates and `VClosed`. -/
theorem revocable_expansion_preserves_pullback {Q : Type u} {Q' : Type v}
    (E : RevExp Q Q') (P : Q → Prop) :
    (∀ q : Q, P (E.retract (E.embed q)) ↔ P q) ∧
      ∀ (stepQ : Q → Q → Prop),
        VClosed stepQ P →
        VClosed (fun a b => stepQ (E.retract a) (E.retract b)) (fun a => P (E.retract a)) := by
  refine ⟨fun q => by rw [E.retract_embed q], ?_⟩
  intro stepQ hClosed a hPa b hStep
  exact hClosed (E.retract a) hPa (E.retract b) hStep

/-- 4. Burden-bounded sweet-spot partition outperforms both over-coarse and over-fine extremes. -/
theorem sweet_spot_dominates_extremes (budget : Nat)
    (coarse mid fine : PartitionBurden)
    (hCoarse : budget + 1 ≤ coarse.blindnessBurden)
    (hFine : budget + 1 ≤ fine.reprBurden)
    (hMid : mid.totalBurden ≤ budget) :
    mid.totalBurden ≤ budget ∧
      budget + 1 ≤ coarse.totalBurden ∧
      budget + 1 ≤ fine.totalBurden := by
  refine ⟨hMid, ?_, ?_⟩
  · exact Nat.le_trans hCoarse (Nat.le_add_right coarse.blindnessBurden coarse.reprBurden)
  · exact Nat.le_trans hFine (Nat.le_add_left fine.reprBurden fine.blindnessBurden)

theorem sweet_spot_witness :
    let budget := 10
    let coarse : PartitionBurden := ⟨15, 1⟩
    let mid : PartitionBurden := ⟨4, 5⟩
    let fine : PartitionBurden := ⟨0, 15⟩
    mid.totalBurden ≤ budget ∧
      budget + 1 ≤ coarse.totalBurden ∧
      budget + 1 ≤ fine.totalBurden := by
  refine ⟨?_, ?_, ?_⟩
  · exact Nat.le_trans (Nat.le_refl 9) (Nat.le_succ 9)
  · exact Nat.le_trans (Nat.le_refl 11) (Nat.le_succ 11 |> fun h => Nat.le_trans h (Nat.le_succ _ |> fun h2 => Nat.le_trans h2 (Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)))))
  · exact Nat.le_trans (Nat.le_refl 11) (Nat.le_trans (Nat.le_succ 11) (Nat.le_trans (Nat.le_succ 12) (Nat.le_trans (Nat.le_succ 13) (Nat.le_succ 14))))

/-- 5. Frozen stale ontology drains reserve `3 → 1 → 0`, whereas live revocable
revision via `VStorage natAddBase` certifies eternal `VGfp` viability. -/
def staleDrainStep : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => n

def staleDrainOrbit : Nat → Nat → Nat
  | 0, r => r
  | t + 1, r => staleDrainOrbit t (staleDrainStep r)

def liveStorageModel : VStorage natAddBase Nat Bool where
  step r _ r' := r' = r
  allowed _ _ := true
  storage r := r
  draw u := if u then 1 else 2
  supply u := if u then 1 else 2
  paired_le r u r' h := by
    rw [h]
    exact Nat.le_refl (r + (if u then 1 else 2))

theorem frozen_ontology_drains_vs_live_revision_gfp :
    staleDrainOrbit 2 3 = 0 ∧
      VGfp (VGuardOp liveStorageModel.allowedStep (liveStorageModel.sublevel 3)) 3 := by
  refine ⟨rfl, ?_⟩
  refine vstorage_neutral_gfp liveStorageModel natAddBase_rightCancellative ?_ 3 (Nat.le_refl 3)
  intro _ u _
  cases u <;> exact Nat.le_refl _

end CognitiveSubstrate
