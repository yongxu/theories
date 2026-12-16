import AskingAboutTheLaw
import Mathlib.Data.Finset.Prod

/-! Transferring a probe requires a restriction on the response law.
Allow dependence on other available producers and test it again. -/
set_option autoImplicit false
namespace Concern.Arrangements
open Composite Finset JointDecision.Attempts JointDecision.Attempts.Futures
open JointDecision.Attempts.Futures.Handoff Shared Four Four.Local
open JointDecision.Attempts.Futures.Handoff.Shared.Pending
set_option maxRecDepth 4096
variable {G : Type*} [Group G] [DecidableEq G]

theorem leftInvariant : invariant (involutiveLeft : Rule G) := by
  intro s t r x y
  have eq : r*x*r⁻¹*(r*x*r⁻¹) = r*(x*x)*r⁻¹ := by simp [mul_assoc]
  have iff : r*(x*x)*r⁻¹ = 1 ↔ x*x = 1 := by
    constructor
    · intro h
      apply mul_left_cancel (a := r)
      simpa [mul_assoc] using congrArg (fun k => k*r) h
    · intro h
      simp [h]
  simp [involutiveLeft, eq, iff]

/-- Multiplicity counts ordered available pairs, including the current one.
The cutoff is an exploratory witness after seeing the two counts. -/
def ways (s : State G) (z : G) :=
  ((s ×ˢ s).filter fun p => p.1*p.2 = z ∧ p.2*p.1 ≠ z).card

def scarce : Rule G := fun s p =>
  involutiveLeft s p && decide (ways s (p.1*p.2) ≤ 4)

theorem lessOften {F H : Rule G}
    (sub : ∀ s p, H s p = true → F s p = true)
    {s : State G} {l : Script G} (same : film F s l = film old s l) :
    film H s l = film old s l := by
  induction l generalizing s with
  | nil => rfl
  | cons p l ih =>
    have base : applyRule old s p = step s p.1 p.2 := by simp [applyRule,old]
    rw [film,film,base,List.cons.injEq] at same ⊢
    have eq : applyRule H s p = step s p.1 p.2 := by
      apply (sameStep _ _ _).mpr
      intro r
      cases h : H s p with
      | false => rfl
      | true => exact Bool.noConfusion ((sub _ _ h).symm.trans ((sameStep _ _ _).mp same.1 r))
    rw [eq]
    exact ⟨rfl,ih (same.1 ▸ same.2)⟩

theorem priorStillMatches (j : Bool) :
    film scarce source (before j) = film old source (before j) ∧
    film scarce source (before j ++ remaining j) = film old source (before j ++ remaining j) := by
  have sub : ∀ s p, scarce s p = true → (involutiveLeft : Rule M) s p = true :=
    fun _ _ h => (Bool.and_eq_true _ _ |>.mp h).1
  exact ⟨lessOften sub (matchesHistory j).1, lessOften sub (matchesHistory j).2⟩

/-- Test a different product on the same stock, no hidden edit of state.
Even the full three-step stock record agrees. The original criterion
for a common successful action at the real decision point changes. -/
theorem transferFails :
    let t := now false
    ways (insert (b*d) t) (b*d) = 8 ∧ ways (insert (b*g) t) (b*g) = 4 ∧
    film scarce t (trial b d (key 4)) = film old t (trial b d (key 4)) ∧
    ¬suggests scarce b d ∧ suggests scarce b g ∧
    (∃ ask, ∀ j, success scarce j ask) ∧
    ¬(∃ ask, ∀ j, success old j ask) := by
  have h := direct scarce (fun j => (priorStillMatches j).1)
  have p : suggests scarce b g := by
    unfold suggests
    rw [trialReads _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
    decide
  refine ⟨by decide, by decide, by decide, ?_, p, h.mp p, difference.1⟩
  unfold suggests
  rw [trialReads _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
  decide

/-- Knowing whether the last attempt is spent suffices under *every*
consistent law, even when identifying the law is impossible. -/
theorem robustDecision (law : Rule M) (j : Bool)
    (same : film law source (before j) = film old source (before j)) :
    success law j j := (result law j j same).mpr (.inl rfl)

end Concern.Arrangements
