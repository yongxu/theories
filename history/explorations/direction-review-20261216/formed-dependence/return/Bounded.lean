import Blind

/-! An elementary bound independent of diagonalization. Small uniform
scales leave first-contact distances intact and avoid amplitude blow-up. -/
namespace Return
open Matrix Finset
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

def Under (K : Matrix I I ℝ) (r : ℝ) :=
  ∀ (X : Matrix I I ℝ) (j : I), (Xᵀ * (K * X)) j j ≤ r * (Xᵀ * X) j j

omit [DecidableEq I] in
theorem entry_bound (X : Matrix I I ℝ) (i j : I) :
    X i j * X i j ≤ (Xᵀ * X) j j := by
  rw [Matrix.mul_apply]
  exact single_le_sum (f := fun k => X k j * X k j)
    (fun k _ => mul_self_nonneg _) (mem_univ i)

omit [DecidableEq I] in
theorem norm_nonneg (X : Matrix I I ℝ) (j : I) : 0 ≤ (Xᵀ * X) j j :=
  (mul_self_nonneg _).trans (entry_bound X j j)

omit [DecidableEq I] in
theorem small {G : Matrix I I ℝ} (pos : ∀ i k, 0 ≤ G i k)
    (low : ∑ i, ∑ k, G i k ≤ 4) : Under G 4 := by
  intro X j
  have term (i k : I) : X i j * (G i k * X k j) ≤ G i k * (Xᵀ * X) j j := by
    have b : X i j * X k j ≤ (Xᵀ * X) j j := by
      nlinarith [entry_bound X i j,entry_bound X k j,sq_nonneg (X i j - X k j)]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left b (pos i k)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right low (norm_nonneg X j))
  rw [Matrix.mul_apply,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [transpose_apply,Matrix.mul_apply,mul_sum,sum_mul]
  exact sum_le_sum fun k _ => term i k

theorem step_bound (B : Matrix I J ℝ) (h : Under (response B) 4) :
    Under (response (update B)) 1 := by
  intro X j
  let G := response B
  have sym : Gᵀ = G := Matrix.ext fun i k => reciprocal B k i
  have bound := h (X - G * X) j
  change ((X - G * X)ᵀ * (G * (X - G * X))) j j ≤ _ at bound
  rw [closes]
  simp only [correct, show response B = G from rfl,transpose_sub,transpose_mul,sym,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
    Matrix.mul_one,Matrix.mul_assoc,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at bound ⊢
  linarith

theorem always_bounded {B : Matrix I J ℝ} (h : Under (response B) 4) (n : Nat) :
    Under (response (update^[n+1] B)) 1 := by
  induction n with
  | zero => exact step_bound B h
  | succ n ih =>
    rw [Function.iterate_succ_apply' update (n+1)]
    apply step_bound
    intro X j
    exact (ih X j).trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg X j))

theorem bounded_entries {B : Matrix I J ℝ} (h : Under (response B) 4)
    (n : Nat) (i : I) (j : J) : (update^[n+1] B i j)^2 ≤ 2 := by
  let C := update^[n+1] B
  have b := always_bounded h n (1 : Matrix I I ℝ) i
  simp only [transpose_one,Matrix.mul_one,Matrix.one_apply_eq,one_mul] at b
  rw [entry] at b
  have t : C i j * C i j ≤ ∑ k, C i k * C i k :=
    single_le_sum (f := fun k => C i k * C i k) (fun k _ => mul_self_nonneg _) (mem_univ j)
  change (∑ k, C i k * C i k) / 2 ≤ 1 at b
  change C i j ^ 2 ≤ 2
  linarith

omit [DecidableEq I] in
theorem normalize {B : Matrix I J ℝ} (pos : ∀ i k, 0 ≤ response B i k) :
    ∃ a : ℝ, 0 < a ∧ Under (response (a • B)) 4 := by
  let m := ∑ i, ∑ j, response B i j
  have p : 0 ≤ m := sum_nonneg fun i _ => sum_nonneg fun j _ => pos i j
  have l : 0 < 1 + m := by linarith
  refine ⟨(1+m)⁻¹,inv_pos.mpr l,?_⟩
  rw [rescale]
  apply small
  · intro i k
    exact mul_nonneg (sq_nonneg _) (pos i k)
  · simp only [Matrix.smul_apply,smul_eq_mul,← mul_sum]
    change (1+m)⁻¹^2 * m ≤ 4
    rw [inv_pow,inv_mul_le_iff₀ (sq_pos_of_pos l)]
    nlinarith [sq_nonneg m]

end
end Return
