import Padding

/-! Removing a single row and the quadratic contraction estimate also
pass to the full state space. Only the active part contributes. -/
namespace Pulse.Padding
noncomputable section
open Matrix Return Finset

variable {I J A B : Type*} {r : I → A} {c : J → B}
  {X : Matrix I J ℝ} {Y : Matrix A B ℝ} [DecidableEq I] [DecidableEq A]

theorem scale_map (p : Padding r c X Y) (k : I) (s : ℝ) :
    Padding r c (scale X k s) (scale Y (r k) s) :=
  ⟨p.row,p.col, fun i j => by simp [scale,factor,p.row.eq_iff,p.matched],
    fun a z b => by simp [scale,p.off_row a z],
    fun b z a => by simp [scale,p.off_col b z]⟩

variable [Fintype I] [Fintype J] [Fintype A] [Fintype B]

theorem bound (p : Padding r c X Y) (h : Contractive X) : Contractive Y := by
  intro x
  let v (i : I) := x (r i)
  have le : mass v ≤ mass x := by
    have eq : mass v = ∑ i ∈ univ.image r, x i * x i :=
      (sum_image (f := fun i => x i * x i) p.row.injOn).symm
    rw [eq]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => mul_self_nonneg _)
  have q := p.response_map
  have eq : form (response X) v = form (response Y) x := by
    simp only [form,dotProduct,mulVec]
    refine Fintype.sum_of_injective r q.row _ _ ?_ ?_
    · intro a k
      simp [q.off_row a k]
    · intro i
      refine congrArg (fun w => x (r i) * w) ?_
      exact Fintype.sum_of_injective r q.col _ _ (fun a k => by simp [q.off_col a k])
        (fun j => by simp [v,q.matched])
  have d := h v
  rw [split_form] at d ⊢
  linarith

end
end Pulse.Padding
