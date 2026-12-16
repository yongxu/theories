import Loop

/-! A quadratic-form estimate for the very same update. No diagonalization,
invertibility, gap at zero, or convergence hypothesis is required. -/
namespace Pulse
noncomputable section
open Return Matrix Finset
variable {I J : Type*} [Fintype I] [Fintype J]

def mass (x : I → ℝ) := x ⬝ᵥ x
def form (A : Matrix I I ℝ) (x : I → ℝ) := x ⬝ᵥ A *ᵥ x

theorem mass_pos (x : I → ℝ) : 0 ≤ mass x :=
  sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem form_response (B : Matrix I J ℝ) (x : I → ℝ) :
    form (response B) x = mass (Bᵀ *ᵥ x) / 2 := by
  rw [form,response,smul_mulVec,← mulVec_mulVec,dotProduct_smul,smul_eq_mul,
    dotProduct_mulVec,← mulVec_transpose]
  unfold mass
  ring

theorem form_pos (B : Matrix I J ℝ) (x : I → ℝ) : 0 ≤ form (response B) x := by
  rw [form_response]
  exact div_nonneg (mass_pos _) (by norm_num)

theorem trans_form {A : Matrix I I ℝ} (h : Aᵀ = A) (C : Matrix I I ℝ) (x : I → ℝ) :
    form (A * C * A) x = form C (A *ᵥ x) := by
  rw [form,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,h]
  rfl

variable [DecidableEq I]

def defect (B : Matrix I J ℝ) := (1 : Matrix I I ℝ) - response B
def Contractive (B : Matrix I J ℝ) := ∀ x, 0 ≤ form (defect B) x

theorem split_form (B : Matrix I J ℝ) (x : I → ℝ) :
    form (defect B) x = mass x - form (response B) x := by
  rw [form,defect,sub_mulVec,one_mulVec,dotProduct_sub]
  rfl

theorem output_bound {B : Matrix I J ℝ} (h : Contractive B) (u : J → ℝ) :
    mass (B *ᵥ u) ≤ 2 * mass u := by
  let x := B *ᵥ u
  let y := Bᵀ *ᵥ x
  have eq : y ⬝ᵥ u = mass x := by
    unfold y
    rw [mulVec_transpose,← dotProduct_mulVec]
    rfl
  have e := h x
  rw [split_form,form_response] at e
  change 0 ≤ mass x - mass y / 2 at e
  have b := mass_pos (u - (1/2:ℝ) • y)
  rw [mass,sub_dotProduct,dotProduct_sub,dotProduct_smul,smul_dotProduct,
    dotProduct_sub,dotProduct_smul,dotProduct_comm u y,eq] at b
  simp only [smul_eq_mul] at b
  change mass x ≤ 2 * mass u
  unfold mass at *
  linarith

omit [Fintype I] [DecidableEq I] in
theorem sym_response (B : Matrix I J ℝ) : (response B)ᵀ = response B :=
  Matrix.ext fun i j => reciprocal B j i

omit [Fintype I] in
theorem sym_defect (B : Matrix I J ℝ) : (defect B)ᵀ = defect B := by
  rw [defect,transpose_sub,transpose_one,sym_response]

omit [Fintype I] in
theorem sym_correct (B : Matrix I J ℝ) : (correct B)ᵀ = correct B := by
  rw [correct,transpose_sub,transpose_smul,transpose_smul,transpose_one,sym_response]

theorem defect_identity (B : Matrix I J ℝ) :
    (4:ℝ) • defect (update B) = defect B * ((3:ℝ) • (1 : Matrix I I ℝ) + defect B) *
      defect B := by
  simp only [defect,closes,correct,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,
    Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,
    Matrix.mul_assoc]
  ext i j
  simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul]
  ring

theorem next_contractive {B : Matrix I J ℝ} (h : Contractive B) :
    Contractive (update B) := by
  intro x
  have e := congrArg (fun A => form A x) (defect_identity B)
  dsimp only at e
  rw [trans_form (sym_defect B)] at e
  let y := defect B *ᵥ x
  have a := h y
  have b := mass_pos y
  simp only [form,smul_mulVec,dotProduct_smul,smul_eq_mul,add_mulVec,dotProduct_add,
    one_mulVec] at e
  unfold mass at b
  unfold form at a ⊢
  dsimp only [y] at a b
  linarith

theorem contract_all {B : Matrix I J ℝ} (h : Contractive B) (n : ℕ) :
    Contractive (update^[n] B) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact next_contractive ih

/-- Sum of two positive forms. This avoids taking square roots of matrices. -/
theorem compare_identity (B : Matrix I J ℝ) :
    (16:ℝ) • (correct B * defect B * correct B - (9/4:ℝ) • defect (update B)) =
    (16:ℝ) • (response B * defect B * response B) +
      (21:ℝ) • (defect B * response B * defect B) := by
  simp only [defect,closes,correct,Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc]
  ext i j
  simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul]
  ring

theorem compare_step {B : Matrix I J ℝ} (h : Contractive B) (x : I → ℝ) :
    (9/4) * form (defect (update B)) x ≤ form (defect B) (correct B *ᵥ x) := by
  have e := congrArg (fun A => form A x) (compare_identity B)
  dsimp only at e
  have add (A C : Matrix I I ℝ) : form (A+C) x = form A x + form C x := by
    simp only [form,add_mulVec,dotProduct_add]
  have sub (A C : Matrix I I ℝ) : form (A-C) x = form A x - form C x := by
    simp only [form,sub_mulVec,dotProduct_sub]
  have sm (a : ℝ) (A : Matrix I I ℝ) : form (a • A) x = a * form A x := by
    simp only [form,smul_mulVec,dotProduct_smul,smul_eq_mul]
  rw [sm,sub,sm,add,sm,sm,trans_form (sym_correct B),
    trans_form (sym_response B),trans_form (sym_defect B)] at e
  linarith [h x,h (response B *ᵥ x),form_pos B (defect B *ᵥ x)]

end
end Pulse
