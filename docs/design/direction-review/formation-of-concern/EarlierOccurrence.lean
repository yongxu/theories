import WhenTheProbeMisleads

/-! Testing the same pair earlier in the very same preparation.
Even matching the number of available producers need not suffice. -/
set_option autoImplicit false
namespace Concern.Arrangements.Early
open Composite Finset JointDecision.Attempts JointDecision.Attempts.Futures
open JointDecision.Attempts.Futures.Handoff Shared Four Four.Local
open JointDecision.Attempts.Futures.Handoff.Shared.Pending
set_option maxRecDepth 4096

def two : Script M := [(b,g),(b,g)]

theorem sizes :
    (insert u stock).card = 9 ∧ (insert u (now false)).card = 11 ∧
    ways (insert u stock) u = 4 ∧ ways (insert u (now false)) u = 4 := by decide

theorem earlier (law : Rule M) (made : film law source making = film old source making) :
    u ∈ follow (applyRule law) source (making ++ two) ↔ law (insert u stock) (b,g) = true := by
  have yes : enabled stock b g := by decide
  have yes' : enabled (insert u stock) b g := by decide
  have absent : u ∉ stock := by decide
  have product : b*g = u := by decide
  have add : applyRule law stock (b,g) = insert u stock := by
    simp [applyRule,step,yes,product,absent,Composite.flip]
  rw [follow_append,sameEnd _ made,encountered.2.1,two,follow,add,follow,follow]
  cases bit : law (insert u stock) (b,g) <;>
    simp [applyRule,step,yes',product,bit,Composite.flip]

theorem transfers (law : Rule M)
    (byCount : ∀ s t : State M, ways s u = ways t u → law s (b,g) = law t (b,g))
    (made : film law source making = film old source making)
    (prior : ∀ j, film law source (before j) = film old source (before j)) :
    u ∈ follow (applyRule law) source (making ++ two) ↔
      ∃ ask, ∀ j, success law j ask := by
  rw [earlier _ made,commonChoice _ prior,byCount _ _ (sizes.2.2.1.trans sizes.2.2.2.symm)]

/-- Exploratory counterexample, using the previously observed stock sizes.
It uses more information than any of the first five classes. -/
def late : Rule M := fun s p => involutiveLeft s p && decide (10 ≤ s.card)

theorem cannotTransfer :
    (∀ j, film late source (before j) = film old source (before j) ∧
          film late source (before j ++ remaining j) = film old source (before j ++ remaining j)) ∧
    film late source (making ++ two) = film old source (making ++ two) ∧
    (∃ ask, ∀ j, success late j ask) ∧ ¬∃ ask, ∀ j, success old j ask := by
  have sub : ∀ s p, late s p = true → involutiveLeft s p = true :=
    fun _ _ h => (Bool.and_eq_true _ _ |>.mp h).1
  have same := fun j => lessOften sub (matchesHistory j).1
  refine ⟨fun j => ⟨same j,lessOften sub (matchesHistory j).2⟩, by decide,
    (commonChoice late same).mpr ?_, difference.1⟩
  unfold late
  rw [sizes.2.1]
  decide

end Concern.Arrangements.Early
