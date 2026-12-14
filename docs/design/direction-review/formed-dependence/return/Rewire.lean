import Incidence
namespace Return.Pairs
noncomputable section
open Finset Matrix
variable {α : Type*} [DecidableEq α] [Fintype α]

theorem dot (j l : α) :
    ∑ s, initial α s j * initial α s l =
      (if j = l then (Fintype.card α : ℝ) - 2 else 0) + 1 := by
  by_cases h : j = l
  · subst l
    have sq (s : Cell α) : initial α s j * initial α s j = initial α s j := by
      simp only [initial,of_apply]; split <;> simp
    have pos : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨j⟩
    simp only [sq,degree,if_true,Nat.cast_sub pos,Nat.cast_one]
    ring
  · rw [common h,if_neg h,zero_add]

/-- The universal first round is affine in the old incidence. In particular
every formerly zero entry becomes -1/2, regardless of the population size. -/
theorem write (s : Cell α) (j : α) :
    update (initial α) s j = (8 - Fintype.card α) / 4 * initial α s j - 1/2 := by
  have e : (initial α * ((initial α)ᵀ * initial α)) s j =
      initial α s j * ((Fintype.card α : ℝ) - 2) + 2 := by
    have z (l : α) : ((initial α)ᵀ * initial α) l j =
        (if l = j then (Fintype.card α : ℝ) - 2 else 0) + 1 := by
      rw [Matrix.mul_apply]; exact dot l j
    rw [Matrix.mul_apply]
    simp only [z,mul_add,mul_one,sum_add_distrib,row,mul_ite,mul_zero,
      sum_ite_eq',mem_univ,if_true]
  rw [raw,Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,e]
  simp only [smul_eq_mul]
  ring

theorem linear (s t : Cell α) (a b : ℝ) :
    response (mix (initial α) a b) s t =
      a^2 * ((s.val ∩ t.val).card : ℝ)/2 + 2*a*b + Fintype.card α*b^2/2 := by
  have z (j : α) : mix (initial α) a b s j * mix (initial α) a b t j =
      a^2 * (initial α s j * initial α t j) +
        (a*b)*initial α s j + (a*b)*initial α t j + b^2 := by
    simp only [mix,of_apply]; ring
  rw [entry]
  simp only [z,sum_add_distrib,← mul_sum,row,overlap,sum_const,card_univ,nsmul_eq_mul]
  ring

theorem read (s t : Cell α) :
    response (update (initial α)) s t =
      (8 - Fintype.card α)^2 * ((s.val ∩ t.val).card : ℝ) / 32 +
        (3 * Fintype.card α - 16)/8 := by
  have arr : update (initial α) =
      mix (initial α) ((8 - Fintype.card α) / 4) (-(1/2)) :=
    Matrix.ext fun i j => (write i j).trans (sub_eq_add_neg _ _)
  rw [arr,linear]
  ring

theorem new_effect {s t : Cell α} (ne : s ≠ t) (apart : (s.val ∩ t.val).card = 0) :
    ¬Acts (initial α) t s ∧ Acts (update (initial α)) t s := by
  rw [acts_iff _ ne,acts_iff _ ne,start,read,apart]
  simp only [Nat.cast_zero,mul_zero,zero_div,zero_add,ne_eq,not_not]
  refine ⟨trivial,fun e => ?_⟩
  have n : 3 * (Fintype.card α : ℝ) = 16 := by linarith
  have : 3 * Fintype.card α = 16 := by exact_mod_cast n
  omega

theorem old_effect {s t : Cell α} (ne : s ≠ t) (touch : (s.val ∩ t.val).card = 1) :
    Acts (initial α) t s ∧ (¬Acts (update (initial α)) t s ↔ Fintype.card α = 4) := by
  have size : 2 ≤ Fintype.card α := s.property ▸ card_le_univ s.val
  rw [acts_iff _ ne,acts_iff _ ne,start,read,touch,Nat.cast_one,ne_eq,not_not]
  constructor
  · norm_num
  · have eq : (8 - (Fintype.card α : ℝ))^2 * 1/32 + (3*Fintype.card α-16)/8 =
        (Fintype.card α : ℝ) * (Fintype.card α-4)/32 := by ring
    have pos : (0:ℝ) < Fintype.card α := by exact_mod_cast (show 0 < Fintype.card α by omega)
    rw [eq,div_eq_zero_iff,mul_eq_zero,or_iff_right pos.ne',or_iff_left (by norm_num),sub_eq_zero]
    norm_cast

end
end Return.Pairs
