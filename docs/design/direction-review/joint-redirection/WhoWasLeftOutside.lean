import OneAbleActor
import CrossingAgain

/-! The old coordinates and the outside sites are put back. Even a
single permitted objection across a disjoint cut is enough to rule out
a guarantee. This uses the common field, including all external writes. -/
set_option autoImplicit false
namespace InTime.SharedDecision
open Division Division.Return.CommonField JointDecision.Field.Cut
open AtTheReceiver Composite

variable {I K : Type} [Fintype I] [Fintype K] {r : Situation I K}
    {b : I → Bool} {τ : I → ℕ} {n : ℕ} {a : I}
    {G : Type*} [Group G] [DecidableEq G] {d : Two G} {h : Past}
    {allowed : (I → Prop) → Prop}

theorem samePart (off : Divides r.rows b 0) (τ : I → ℕ) {v w : I → Bool}
    (same : ∀ j, b j = b a → v j = w j) (n : ℕ) :
    localView r τ n v a = localView r τ n w a := by
  have sep (k : ℕ) (i : I) (ia : b i = b a) :
      Division.Return.CommonField.run r.rows r.data τ (notes v) k i =
      Division.Return.CommonField.run r.rows r.data τ (notes w) k i := by
    induction k generalizing i with
    | zero => simp [Division.Return.CommonField.run,entry,notes,same i ia]
    | succ k ih =>
      simp only [Division.Return.CommonField.run,Division.Return.CommonField.sampled,
        entry,notes,same i ia]
      rw [ih i ia]
      congr 2
      apply Finset.sum_congr rfl
      intro j _
      by_cases ja : b j = b a
      · rw [ih j ja]
      have e : gain (r.rows j) (r.rows i) = 0 :=
        zero_dvd_iff.mp (off.amount (fun eq => ja (eq.trans ia)))
      simp [e]
  apply Prod.ext
  · simp [localView,same a rfl]
  funext k
  exact sep k.val a rfl

theorem across (off : Divides r.rows b 0) (two : ∀ i, ∃ j, b j ≠ b i)
    (canHappen : ∃ l, allowed l) :
    ¬Missing.independent (localView r τ n) allowed (valid d h) := by
  classical
  have none : shutOut (localView r τ n) (fun _ => False) := by
    intro i _
    obtain ⟨j,ji⟩ := two i
    refine ⟨only j,⟨j,by simp [only]⟩,samePart off τ ?_ _⟩
    intro a ai
    have aj : a ≠ j := by rintro rfl;contradiction
    simp [only,noneRaised,aj]
  intro ok
  obtain ⟨_,all⟩ := requiredGroup none ok
  obtain ⟨l,possible⟩ := canHappen
  obtain ⟨_,live,_⟩ := all _ ⟨l,possible,rfl⟩
  exact live (Or.inr id)

open JointDecision.Raw.Four
noncomputable section
abbrev Entire := Option (Option J)

def whole (way : Bool) (u : Shares) : Situation Entire (Option (Option H)) :=
  ⟨WhoActs.splitAt (WhoActs.splitAt (lastStock way) middle 1) none 1,u⟩

/-- All six sites may object and may be designated to act. Their
full local histories, even with any fixed background built into their
rules, cannot suffice. The family of final losses can be a singleton
containing just the case where everyone stays. -/
theorem fullScope (way : Bool) (u : Shares) (τ : Entire → ℕ) (n : ℕ)
    {losses : (Entire → Prop) → Prop} (possible : ∃ l, losses l) :
    ¬Missing.independent (localView (whole way u) τ n) losses (valid d h) := by
  have before : Divides (lastStock way) (alone middle) 0 := by
    intro i j off k
    by_cases im : i = middle
    · simp [im,goneAtD]
    by_cases jm : j = middle
    · simp [jm,goneAtD]
    simp [alone,im,jm] at off
  obtain ⟨left,right⟩ := formed (lastStock way) middle
  have both := (before.fork left (by simp)).fork right (by simp)
  apply across both _ possible
  intro i
  by_cases here : heirs (heirs (alone middle) middle) none i = true
  · exact ⟨some (some fromA),by rw [here];decide⟩
  exact ⟨none,by rw [Bool.eq_false_iff.mpr here];decide⟩

end
end InTime.SharedDecision
