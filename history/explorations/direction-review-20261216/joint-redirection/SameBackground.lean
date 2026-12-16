import OutOfReach
import LeftUnheard

/-!
Acting on different first contacts in exactly the same field.
One tie leaves two sites able to start; the other leaves none.
-/
set_option autoImplicit false
namespace Division.Return.GroupOfFour
open JointDecision.Field Amount
open Finset

def weights (i : Sites) : ℤ :=
  if i = center then 1 else if i = second then -1 else if i = first then 2 else -2

theorem source :
    Distributed initial weights ∧ ∃ w, datum initial w = weights := by
  have good : JointDecision.Field.balanced weights := by
    simp [JointDecision.Field.balanced,Fintype.sum_option,weights,first,center,second,Demo.a,Demo.m,Demo.b]
  exact ⟨origin.mpr ⟨formed.1.formed,good⟩,(formed.2.1.range _).mpr good⟩

def order (i : ℕ) := if i = 0 then second else last

theorem early : firstTie center second weights order 0 := by
  have d : center ≠ second := by decide
  rw [firstTie,seen,sum_insert (by simp [d]),sum_singleton]
  exact ⟨by decide,fun k lt => (Nat.not_lt_zero k lt).elim⟩

theorem late : firstTie center first weights order 2 := by
  have z : ∑ i ∈ seen center first order 0, weights i = 3 := by
    rw [seen,sum_insert (by simp [show center ≠ first by decide]),sum_singleton]
    decide
  have o : ∑ i ∈ seen center first order 1, weights i = 2 := by
    rw [seen,sum_insert (by simp [seen,order,show second ≠ center by decide,
      show second ≠ first by decide]),z]
    decide
  constructor
  · rw [seen,sum_insert (by simp [seen,order,last,center,second,first]),o]
    decide
  intro k lt
  have cases : k = 0 ∨ k = 1 := by omega
  rcases cases with a|a
  · rw [a,z];decide
  · rw [a,o];decide

def ended (b : Sites) (n : ℕ) := Amount.run (starts initial center b weights) order n

theorem who :
    (∀ i, (∃ j, accepts (ended second 0).stock (ended second 0).data i j) ↔
      i = first ∨ i = last) ∧
    (∀ i j, ¬ accepts (ended first 2).stock (ended first 2).data i j) := by
  have nz : weights center ≠ 0 := by decide
  constructor
  · intro i
    rw [ended,canBegin formed.2.2 (by decide) nz early i]
    rw [seen]
    rcases i with _|(_|(_|⟨⟨⟩⟩)) <;> decide
  · intro i j hit
    have missing := ((canBegin formed.2.2 (by decide) nz late i).mp ⟨j,hit⟩).1
    exact missing (by rw [seen,seen,seen];rcases i with _|(_|(_|⟨⟨⟩⟩)) <;> decide)

end Division.Return.GroupOfFour
