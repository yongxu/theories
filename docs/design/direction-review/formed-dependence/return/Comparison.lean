import Quartet

/-! A static correction and a self-updating one can give identical *entire*
unperturbed histories. Test them after their common first round. -/
namespace Return
noncomputable section
open Finset Matrix
variable {I J : Type*} [Fintype I] [Fintype J]

def held (H B : Matrix I J ℝ) :=
  (3/2 : ℝ) • B - (1/2 : ℝ) • (response H * B)

theorem gap (H B : Matrix I J ℝ) (i : I) (j : J) :
    update B i j - held H B i j =
      (∑ t, (response H i t - response B i t) * B t j) / 2 := by
  simp only [update,held,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.mul_apply,sub_mul,sum_sub_distrib]
  ring

theorem held_delete [DecidableEq I] (H B : Matrix I J ℝ) {i k : I}
    (ne : i ≠ k) (j : J) :
    held H (erase B k) i j - held H B i j = response H i k * B k j / 2 := by
  have part : (response H * B) i j =
      response H i k * B k j + (response H * erase B k) i j := by
    rw [Matrix.mul_apply,Matrix.mul_apply,← add_sum_erase _ _ (mem_univ k),
      ← add_sum_erase _ (fun l => response H i l * erase B k l j) (mem_univ k)]
    have z : erase B k k j = 0 := by simp [erase]
    rw [z,mul_zero,zero_add]
    congr 1
    exact sum_congr rfl fun l hl => by simp [erase,(mem_erase.mp hl).1]
  simp only [held,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,part,
    show erase B k i j = B i j by simp [erase,ne]]
  ring

namespace Pairs
variable {α : Type*} [DecidableEq α] [Fintype α] (four : Fintype.card α = 4)
include four

theorem also_fixed : held (initial α) (contrast α) = contrast α := by
  ext s j
  have eq (t : Cell α) : response (initial α) s t - response (contrast α) s t = 1/2 := by
    rw [start,signed four]; ring
  have e := gap (initial α) (contrast α) s j
  simp only [eq,← mul_sum,(centered four).cols,mul_zero,zero_div,fixed four] at e
  exact (sub_eq_zero.mp e).symm

/-- Equality at all times and in every entry. -/
theorem same_record (n : Nat) :
    (held (initial α))^[n] (initial α) = update^[n] (initial α) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    cases n with
    | zero => rfl
    | succ n => rw [after four,also_fixed four,fixed four]

/-- A common edit, a single readout. For an entry in the deleted pair
the two predictions differ by exactly -1/8, regardless of the test row. -/
theorem separate {s t : Cell α} (ne : s ≠ t) {j : α} (m : j ∈ t.val) :
    update (erase (contrast α) t) s j -
      held (initial α) (erase (contrast α) t) s j = -(1/8) := by
  have u := deletion (contrast α) ne j
  have v := held_delete (initial α) (contrast α) ne j
  have val : contrast α t j = 1/2 := by norm_num [contrast,mix,initial,m]
  rw [fixed four,signed four,val] at u
  rw [also_fixed four,start,val] at v
  linarith

/-- Predictions when the two pairs have no member in common. -/
theorem opposite_predictions {s t : Cell α} (ne : s ≠ t)
    (apart : (s.val ∩ t.val).card = 0) {j : α} (m : j ∈ t.val) :
    update (erase (contrast α) t) s j = -(5/8) ∧
    held (initial α) (erase (contrast α) t) s j = -(1/2) := by
  have off : j ∉ s.val := fun g => notMem_empty j
    (card_eq_zero.mp apart ▸ (mem_inter.mpr ⟨g,m⟩ : j ∈ s.val ∩ t.val))
  have base : contrast α s j = -(1/2) := by norm_num [contrast,mix,initial,off]
  have h := held_delete (initial α) (contrast α) ne j
  rw [start,apart,also_fixed four,base] at h
  norm_num at h
  have e := separate four ne m
  constructor <;> linarith

end Pairs
end
end Return
