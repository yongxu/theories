import Earliest

/-! The initial four-item obstruction has a nonzero, sharp margin.
Errors are in real matrix entries, not probabilities. -/
namespace Release.Example
open Matrix Finset Equiv
noncomputable section

def error (s : Net I V) (y : I → ℝ) (x z : V) :=
  |send s y x z - if carrier x = z then 1 else 0|

theorem exact_after (x z : V) : error openRow (table openRow *ᵥ drive) x z = 0 := by
  rw [error,emission x z,sub_self,abs_zero]

theorem lower (n : Nat) (u : V → ℝ) {δ : ℝ}
    (bound : ∀ x z, error seed (Return.update^[n] (table seed) *ᵥ u) x z ≤ δ) :
    1/4 ≤ δ := by
  obtain ⟨v,h⟩ := original_only (table seed) n _ ⟨u,rfl⟩
  rw [← h] at bound
  have distinct : ∀ i j, op seed j (seed i).1 = (seed i).2 ↔ j = i := by decide
  have test : ∀ i, carrier (seed i).1 = (seed i).2 ↔ i = 4 := by decide
  have q (i : I) :
      |v (seed i).1 + v (seed i).2 - (if i = 4 then 1 else 0)| ≤ δ := by
    have e := bound (seed i).1 (seed i).2
    simp only [error,send,distinct,test,sum_ite_eq',mem_univ,if_true,read _ valid] at e
    exact e
  have a : v 0 + v 1 ≤ δ := by simpa [seed,show (0:I) ≠ 4 by decide] using (abs_le.mp (q 0)).2
  have b : v 2 + v 3 ≤ δ := by simpa [seed,show (2:I) ≠ 4 by decide] using (abs_le.mp (q 2)).2
  have c : -δ ≤ v 0 + v 2 - 1 := by simpa [seed] using (abs_le.mp (q 4)).1
  have d : -δ ≤ v 1 + v 3 := by simpa [seed,show (5:I) ≠ 4 by decide] using (abs_le.mp (q 5)).1
  linarith

def nearest (x : V) : ℝ := if x = 0 ∨ x = 2 then 3/8 else -1/8

private theorem weights (i : I) :
    (table seed *ᵥ nearest) i =
      if i = 4 then 3/4 else if i = 5 then -1/4 else 1/4 := by
  rw [read _ valid]
  fin_cases i <;> norm_num (config := { decide := true }) [nearest]

private theorem six_terms (f : I → ℝ) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) := by
  have e : (univ : Finset I) = {0,1,2,3,4,5} := by decide
  rw [e,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
      sum_insert (by decide),sum_insert (by decide),sum_singleton]

set_option maxHeartbeats 800000 in
theorem sharp (x z : V) : error seed (table seed *ᵥ nearest) x z = 1/4 := by
  simp only [error,send,six_terms,weights]
  fin_cases x <;> fin_cases z <;>
    norm_num (config := { decide := true })

end
end Release.Example
