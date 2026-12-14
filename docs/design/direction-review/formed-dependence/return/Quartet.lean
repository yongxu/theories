import Rewire
namespace Return.Pairs
noncomputable section
open Finset Matrix
variable {α : Type*} [DecidableEq α] [Fintype α] (four : Fintype.card α = 4)

def contrast (α : Type*) [DecidableEq α] : Matrix (Cell α) α ℝ :=
  mix (initial α) 1 (-(1/2))

include four

omit [DecidableEq α] in
theorem six : Fintype.card (Cell α) = 6 := by
  exact (Fintype.card_finset_len (α := α) 2).trans (by rw [four]; decide)

theorem centered : Balanced (contrast α) 2 (1/2) := by
  have c (s : Cell α) (j : α) : contrast α s j = initial α s j - 1/2 := by
    simp [contrast,mix,sub_eq_add_neg]
  constructor
  · intro i
    simp only [c,sum_sub_distrib,row,sum_const,card_univ,nsmul_eq_mul,four]
    norm_num
  · intro j
    simp only [c,sum_sub_distrib,degree,sum_const,card_univ,nsmul_eq_mul,four,six four]
    norm_num
  · intro i j
    have p (s : Cell α) : contrast α s i * contrast α s j =
        initial α s i * initial α s j - (1/2)*(initial α s i + initial α s j) + 1/4 := by
      rw [c,c]; ring
    simp only [p,sum_add_distrib,sum_sub_distrib,← mul_sum,dot,degree,sum_const,card_univ,
      nsmul_eq_mul,four,six four]
    split <;> norm_num

theorem actual : update (initial α) = contrast α := by
  ext s i
  rw [write,four]
  simp only [contrast,mix,of_apply]
  norm_num; ring

theorem fixed : update (contrast α) = contrast α := by
  have m : mix (contrast α) 1 0 = contrast α := by ext; simp [mix]
  have e := (centered four).step 1 0 (by rw [four]; norm_num)
  norm_num [iterateGain,turn] at e
  rwa [m] at e

theorem after (n : Nat) : update^[n+1] (initial α) = contrast α := by
  induction n with
  | zero => exact actual four
  | succ n ih => rw [Function.iterate_succ_apply',ih,fixed four]

theorem signed (s t : Cell α) :
    response (contrast α) s t = ((s.val ∩ t.val).card : ℝ)/2 - 1/2 := by
  rw [← actual four,read,four]
  push_cast; ring

omit four [Fintype α] in
theorem remains (s : Cell α) (j : α) : contrast α s j ≠ 0 := by
  simp only [contrast,mix,initial,of_apply]
  split <;> norm_num

theorem pair {s t : Cell α} (ne : s ≠ t) :
    Acts (contrast α) t s ↔ t.val = s.valᶜ := by
  have sizes := card_le_card (show s.val ∩ t.val ⊆ s.val from inter_subset_left)
  rw [s.property] at sizes
  have lt : (s.val ∩ t.val).card < 2 := by
    apply Nat.lt_of_le_of_ne sizes
    intro eq
    have l := eq_of_subset_of_card_le (show s.val ∩ t.val ⊆ s.val from inter_subset_left)
      (eq.symm ▸ s.property.le : s.val.card ≤ (s.val ∩ t.val).card)
    have r := eq_of_subset_of_card_le (show s.val ∩ t.val ⊆ t.val from inter_subset_right)
      (t.property.le.trans eq.ge)
    exact ne (Subtype.ext (l.symm.trans r))
  rw [acts_iff _ ne,signed four]
  constructor
  · intro on
    have z : (s.val ∩ t.val).card = 0 := by
      by_contra off
      have one : (s.val ∩ t.val).card = 1 := by omega
      exact on (by rw [one]; norm_num)
    refine eq_of_subset_of_card_le ?_ ?_
    · intro a ha
      exact mem_compl.mpr (fun h => notMem_empty a
        (card_eq_zero.mp z ▸ (mem_inter.mpr ⟨h,ha⟩ : a ∈ s.val ∩ t.val)))
    · rw [card_compl,four,s.property,t.property]
  · intro e
    rw [e,inter_compl]
    norm_num

omit four [Fintype α] in
theorem scaled (a : ℝ) :
    a • initial α = mix (contrast α) a (a/2) := by
  ext i j
  simp only [mix,contrast,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem strengths (a : ℝ) (s t : Cell α) (n : Nat) :
    response (update^[n] (a • initial α)) s t =
      gain^[n] (a^2) * (((s.val ∩ t.val).card : ℝ) / 2 - 1/2) +
      gain^[n] (3*a^2) / 6 := by
  rw [scaled,(centered four).orbit _ _ (by rw [four]; norm_num),
    (centered four).left,signed four,four]
  have q : bulk (Cell α) α = 12 := by rw [bulk,six four,four]; norm_num
  have x := energy 1 a n
  rw [one_mul,one_mul] at x
  have y := energy 12 (a/2) n
  rw [show (12:ℝ)*(a/2)^2=3*a^2 by ring] at y
  rw [q, show (2:ℝ)/2 = 1 by norm_num,x,← y]
  push_cast; ring

end
end Return.Pairs
