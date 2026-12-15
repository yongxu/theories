import AnActionAndItsRemainder

/-! Arbitrary preparation, including adaptive plans, before an uncertain last attempt. What would it take for the effect to persist? -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared

/-- Before learning whether an unchanged call is still due,
keeping its product in both cases is precisely disabling that call
in a state where the product is already present. -/
theorem bothEndings (t : State G) (noncommuting : x*y ≠ y*x) :
    (x*y ∈ t ∧ x*y ∈ step t x y) ↔ x*y ∈ t ∧ (x ∉ t ∨ y ∉ t) := by
  by_cases on : enabled t x y
  · exact iff_of_false (fun h => Concern.Pending.conflict noncommuting t ⟨on.1,on.2.1,h⟩)
      (fun h => h.2.elim (fun a => a on.1) (fun b => b on.2.1))
  have missing : x ∉ t ∨ y ∉ t := by
    by_cases h : x ∈ t
    · exact .inr (fun b => on ⟨h,b,noncommuting⟩)
    exact .inl h
  simp [step,on,missing]

set_option maxRecDepth 4096
namespace Pending
open Several Four Four.Local

def both (t : State M) := ∀ j, u ∈ run t (remaining j)

theorem mustPrevent (t : State M) :
    both t ↔ u ∈ t ∧ (b ∉ t ∨ g ∉ t) := by
  have bg : b*g = u := by decide
  have h := bothEndings t (by decide : b*g ≠ g*b)
  rw [bg] at h
  constructor
  · intro pass
    apply h.mp
    have yes := pass true
    have no := pass false
    rw [order.2.2.2.1] at yes
    rw [order.2.2.1] at no
    exact ⟨yes,no⟩
  intro pass j
  obtain ⟨yes,no⟩ := h.mpr pass
  cases j
  · rw [order.2.2.1];exact no
  rw [order.2.2.2.1];exact yes

/-- Each way to neutralize the outstanding attempt can be realized.
Exactly one old partner is gone, and every other old item stays. -/
theorem twoCosts :
    let t := now false
    let a := step t b g
    a = insert u t ∧
    step a f (key 4) = (insert u t).erase b ∧ both (step a f (key 4)) ∧
    step a c (key 4) = (insert u t).erase g ∧ both (step a c (key 4)) := by
  simp only [mustPrevent]
  decide

end Pending
end Handoff.Shared

end JointDecision.Attempts.Futures
