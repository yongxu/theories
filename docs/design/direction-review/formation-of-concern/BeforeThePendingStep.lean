import AfterTheSameHistory

/-! Remove the two-action menu. Whatever the preparation, if the two
worlds have the same materials just before the remainder, what can
they both keep? No limit on preparation time or allowed calls here. -/
set_option autoImplicit false
namespace Concern.Arrangements
open Composite Finset JointDecision.Attempts JointDecision.Attempts.Futures
open JointDecision.Attempts.Futures.Handoff Shared Four Four.Local
open JointDecision.Attempts.Futures.Handoff.Shared.Pending
set_option maxRecDepth 4096

def keepsTarget (law : Rule M) (t : State M) :=
  ∀ spent, u ∈ follow (applyRule law) t (remaining spent)

theorem withOrWithoutInputs (law : Rule M) (t : State M) :
    keepsTarget law t ↔ u ∈ t ∧ (b ∉ t ∨ g ∉ t ∨ law t (b,g) = true) := by
  have prod : b*g = u := by decide
  have noncomm : u ≠ g*b := by decide
  rw [keepsTarget, Bool.forall_bool, order.2.2.1, order.2.2.2.1, follow, follow, follow]
  by_cases hu : u ∈ t
  · by_cases hb : b ∈ t <;> by_cases hg : g ∈ t <;>
      cases h : law t (b,g) <;> simp [applyRule,step,enabled,noncomm,prod,hb,hg,hu,h,Composite.flip]
  · simp [hu]

def keepAll (t : State M) := b ∈ t ∧ g ∈ t ∧ u ∈ t

theorem atAnyCut (law : Rule M) (t : State M) :
    (∀ j, keepAll (follow (applyRule law) t (remaining j))) ↔
      keepAll t ∧ law t (b,g) = true := by
  constructor
  · intro ok
    have h := ok true
    rw [order.2.2.2.1,follow] at h
    have goal : keepsTarget law t := fun j => (ok j).2.2
    exact ⟨h, (((withOrWithoutInputs _ _).mp goal).2.resolve_left
      (fun no => no h.1)).resolve_left (fun no => no h.2.1)⟩
  · rintro ⟨h,keep⟩ j
    have same : applyRule law t (b,g) = t := by
      rw [applyRule, if_pos]
      exact ⟨⟨h.1,h.2.1,by decide⟩, show b*g ∈ t by rw [show b*g=u by decide];exact h.2.2, keep⟩
    cases j
    · rw [order.2.2.1, follow, same, follow]
      exact h
    · rw [order.2.2.2.1, follow]
      exact h

/-- Even granting an arbitrary common pre-remainder stock does not
save the original law. In the rival, one actual contact suffices. -/
theorem noMenuNeeded :
    (¬∃ t, ∀ j, keepAll (follow (applyRule old) t (remaining j))) ∧
    (let t := applyRule involutiveLeft (now false) (b,g)
     ∀ j, keepAll (follow (applyRule involutiveLeft) t (remaining j))) := by
  constructor
  · rintro ⟨t, ok⟩
    exact Bool.noConfusion ((atAnyCut old t).mp ok).2
  · apply (atAnyCut _ _).mpr
    unfold keepAll
    decide

/-- If the desired material is specified exactly, no free extra stock
can be used as a control signal. This does not require a fixed menu. -/
theorem exactTarget (law : Rule M) :
    (∃ t, ∀ j, follow (applyRule law) t (remaining j) = insert u (now false)) ↔
      law (insert u (now false)) (b,g) = true := by
  have here : keepAll (insert u (now false)) := by unfold keepAll; decide
  constructor
  · rintro ⟨t,ok⟩
    have eq := ok true
    rw [order.2.2.2.1,follow] at eq
    subst t
    exact ((atAnyCut _ _).mp (fun j => (ok j).symm ▸ here)).2
  · intro h
    refine ⟨insert u (now false), ?_⟩
    intro j
    cases j
    · rw [order.2.2.1,follow,follow,applyRule,if_pos]
      exact ⟨by decide,by decide,h⟩
    · rw [order.2.2.2.1,follow]

end Concern.Arrangements
