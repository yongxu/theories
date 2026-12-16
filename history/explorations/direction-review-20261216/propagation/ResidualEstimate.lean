import Residual
import ResponsePolynomial

namespace Pulse
noncomputable section
open Matrix Return
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

def operator (B : Matrix I J ℝ) (n : ℕ) :=
  Polynomial.aeval (response B) (iterPoly law n)

theorem channels (B : Matrix I J ℝ) (n : ℕ) :
    update^[n] B = operator B n * B := by
  rw [← law_update]
  exact iterate law B n

theorem operator_next (B : Matrix I J ℝ) (n : ℕ) :
    operator B (n+1) = operator B n * correct (update^[n] B) := by
  have eq : operator B (n+1) = correct (update^[n] B) * operator B n := by
    have u := channels B n
    change _ = run (iterPoly law n) B at u
    rw [u,correct,response_run]
    unfold operator
    rw [iterPoly,map_mul,Polynomial.aeval_comp]
    simp only [law,map_sub,map_mul,Polynomial.aeval_C,Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one,Matrix.smul_mul,Matrix.one_mul]
  have h := congrArg Matrix.transpose eq
  rw [transpose_mul,sym_correct] at h
  simpa only [operator,symmEval] using h

theorem estimate {B : Matrix I J ℝ} (h : Contractive B) (n : ℕ) (x : I → ℝ) :
    (9/4 : ℝ)^n * form (defect (update^[n] B)) x ≤ mass (operator B n *ᵥ x) := by
  induction n generalizing x with
  | zero =>
    simp only [Function.iterate_zero_apply,operator,iterPoly,map_one,one_mulVec,pow_zero,one_mul,
      split_form]
    exact sub_le_self _ (form_pos _ _)
  | succ n ih =>
    rw [pow_succ,mul_assoc,Function.iterate_succ_apply',operator_next,← mulVec_mulVec]
    exact (mul_le_mul_of_nonneg_left (compare_step (contract_all h n) x)
      (pow_nonneg (by norm_num) _)).trans (ih _)

/-- A direction created with input u has lost at most this much
squared strength compared with a perfect response. Uniform in size. -/
theorem attainable {B : Matrix I J ℝ} (h : Contractive B) (n : ℕ) (u : J → ℝ) :
    (9/4 : ℝ)^n * form (defect (update^[n] B)) (B *ᵥ u) ≤ 2 * mass u := by
  have b := estimate h n (B *ᵥ u)
  rw [mulVec_mulVec,← channels] at b
  exact b.trans (output_bound (contract_all h n) u)

theorem zero_stays {B : Matrix I J ℝ} {z : I → ℝ} (hz : Bᵀ *ᵥ z = 0) (n : ℕ) :
    (update^[n] B)ᵀ *ᵥ z = 0 := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [Function.iterate_succ_apply',rewrite_step,transpose_mul,sym_correct,← mulVec_mulVec]
    simp only [correct,response,sub_mulVec,smul_mulVec,one_mulVec,← mulVec_mulVec,ih,
      mulVec_zero,smul_zero,sub_zero,mulVec_smul]

theorem orthogonal {B : Matrix I J ℝ} {z : I → ℝ} (hz : Bᵀ *ᵥ z = 0)
    (u : J → ℝ) (n : ℕ) :
    form (defect (update^[n] B)) (B *ᵥ u + z) =
    form (defect (update^[n] B)) (B *ᵥ u) + mass z := by
  have eq : z ⬝ᵥ B *ᵥ u = 0 := by
    rw [dotProduct_mulVec,← mulVec_transpose,hz,zero_dotProduct]
  simp only [split_form,form_response,mulVec_add,zero_stays hz,add_zero,mass,
    add_dotProduct,dotProduct_add,eq,dotProduct_comm (B *ᵥ u) z]
  ring

/-- z is an actual linear dependence, not a supplied value of a limit. -/
theorem bracket {B : Matrix I J ℝ} {x z : I → ℝ} {u : J → ℝ}
    (h : Contractive B) (repr : x = B *ᵥ u + z) (hz : Bᵀ *ᵥ z = 0) (n : ℕ) :
    mass z ≤ form (defect (update^[n] B)) x ∧
    (9/4:ℝ)^n * (form (defect (update^[n] B)) x - mass z) ≤ 2 * mass u := by
  rw [repr,orthogonal hz,add_sub_cancel_right]
  exact ⟨le_add_of_nonneg_left (contract_all h n _),attainable h n u⟩

theorem combine {B : Matrix I J ℝ} (h : Contractive B) (x y : I → ℝ) :
    form (defect B) x ≤ 17/16 * mass (x-y) + 17 * form (defect B) y := by
  have le : form (defect B) (x-y) ≤ mass (x-y) := by
    rw [split_form]
    exact sub_le_self _ (form_pos _ _)
  have p := h (x - (17:ℝ) • y)
  simp only [form,mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,smul_dotProduct,
    dotProduct_smul,smul_eq_mul] at p le ⊢
  linarith

theorem hit {B : Matrix I J ℝ} (h : Contractive B) (n : ℕ) (x : I → ℝ) (u : J → ℝ)
    {ε : ℝ} (small : 2 * mass u ≤ (9/4:ℝ)^n * ε) :
    form (defect (update^[n] B)) x ≤ 17/16 * mass (x - B *ᵥ u) + 17 * ε := by
  have g := (attainable h n u).trans small
  have v := le_of_mul_le_mul_left g (pow_pos (by norm_num : (0:ℝ)<9/4) n)
  exact (combine (contract_all h n) x (B *ᵥ u)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left v (by norm_num)))

end
end Pulse
