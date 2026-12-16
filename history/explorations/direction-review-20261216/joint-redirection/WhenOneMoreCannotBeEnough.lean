import FromPossibilityToActualEffect

/-! Two preparations are necessary in a sparse stock even though an invitation can eventually be used. With only the right participant it can never act. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Standing

open Pending

def third := a*b*a

theorem twoRequired (μ : Field M) :
    affects {a,b} μ third a 2 ∧ ¬affects {a,b} μ third a 1 := by
  have right : a ∈ ({a,b} : State M) := by decide
  rw [whenItCanMatter right,whenItCanMatter right]
  refine ⟨⟨[(a,b),(a*b,a)],le_rfl,by decide⟩,?_⟩
  have out : third ∉ ({a,b} : State M) := by decide
  rintro ⟨L,size,on⟩
  cases L with
  | nil => exact out on.1
  | cons p K =>
    obtain rfl : K = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at size; omega)
    obtain ⟨i,j⟩ := p
    have goal : third ∈ step {a,b} i j := on.1
    by_cases go : enabled {a,b} i j
    · obtain ⟨left,right,_⟩ := go
      simp only [mem_insert,mem_singleton] at left right
      rcases left with rfl|rfl <;> rcases right with rfl|rfl <;> revert goal <;> decide
    rw [step,if_neg go] at goal
    exact out goal

theorem permanentlyAlone (μ : Field M) :
    third*a ≠ a*third ∧ ¬∃ n, affects {a} μ third a n := by
  rw [whatHasToBeBorn (mem_singleton_self a)]
  refine ⟨by decide,fun possible => ?_⟩
  have same := possible.1 (fun z => z = a) (fun _ h => mem_singleton.mp h)
    (fun i j p q nc => (nc (by rw [p,q])).elim)
  exact possible.2 (by rw [same])

end Standing

end JointDecision.Attempts.Futures.Handoff.Shared
