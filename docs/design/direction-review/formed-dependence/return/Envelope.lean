import Bounded

/-! The centered cubic T ↦ T³ - 3T preserves the interval [-2I,2I].
These are rescaled Chebyshev polynomials, used only in the proof. -/
namespace Return
open Matrix Finset
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

def triple (T : Matrix I I ℝ) := T * (T * T) - (3:ℝ) • T
def centered (B : Matrix I J ℝ) := response B - (2:ℝ) • (1 : Matrix I I ℝ)

structure Between (T : Matrix I I ℝ) : Prop where
  sym : Tᵀ = T
  hi : Under T 2
  lo : Under (-T) 2

variable {T : Matrix I I ℝ}
omit [DecidableEq I] in
theorem Between.step (b : Between T) : Between (triple T) := by
  constructor
  · simp only [triple,transpose_sub,transpose_smul,transpose_mul,b.sym,Matrix.mul_assoc]
  · intro X j
    have h := b.hi (X + T * X) j
    simp only [triple,transpose_add,transpose_mul,b.sym,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,
      Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at h ⊢
    linarith
  · intro X j
    have h := b.lo (X - T * X) j
    simp only [triple,transpose_sub,transpose_mul,b.sym,neg_mul,mul_neg,
      Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,
      Matrix.neg_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at h ⊢
    linarith

theorem Between.entry (b : Between T) (i j : I) : |T i j| ≤ 2 := by
  let P : Matrix I I ℝ := .of fun k _ => if k = i then 1 else 0
  have t : (Pᵀ * T) j j = T i j := by simp [P,Matrix.mul_apply]
  have u : (T * P) j j = T i j := by
    have e : T j i = T i j := congrFun (congrFun b.sym i) j
    simp [P,Matrix.mul_apply,e]
  have p : (Pᵀ * P) j j = 1 := by simp [P,Matrix.mul_apply]
  have h := b.hi (1 + P) j
  have l := b.lo (1 - P) j
  have h' := b.hi (1 - P) j
  have l' := b.lo (1 + P) j
  simp only [transpose_add,transpose_sub,transpose_one,neg_mul,mul_neg,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,Matrix.mul_one,Matrix.one_mul,
    Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,Matrix.one_apply_eq,t,u,p] at h l h' l'
  rw [abs_le]
  constructor <;> linarith

theorem envelope {B : Matrix I J ℝ} (h : Under (response B) 4) (n : Nat) :
    Between (triple^[n] (centered B)) := by
  induction n with
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.step
  | zero =>
    change Between (centered B)
    constructor
    · simp only [centered,transpose_sub,transpose_smul,transpose_one,
        show (response B)ᵀ = response B from Matrix.ext fun i k => reciprocal B k i]
    · intro X j
      simp only [centered,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
        Matrix.one_mul,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
      linarith [h X j]
    · intro X j
      have p : 0 ≤ (Xᵀ * (response B * X)) j j := by
        let Y := Bᵀ * X
        have g : Xᵀ * (response B * X) = (1/2:ℝ) • (Yᵀ * Y) := by
          simp only [Y,response,transpose_mul,transpose_transpose,Matrix.smul_mul,Matrix.mul_smul,
            Matrix.mul_assoc]
        rw [g,Matrix.smul_apply,smul_eq_mul]
        exact mul_nonneg (by norm_num)
          (by rw [Matrix.mul_apply]; exact sum_nonneg fun k _ => mul_self_nonneg _)
      simp only [centered,neg_mul,mul_neg,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,
        Matrix.mul_smul,Matrix.one_mul,Matrix.neg_apply,Matrix.sub_apply,Matrix.smul_apply,
        smul_eq_mul]
      linarith

end
end Return
