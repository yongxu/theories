import EndTest
import Mathlib.Data.Real.Archimedean

/-! A dual test for persistent loss of response. It is important to
allow approximate, rather than only exact, linear dependences. -/
namespace Pulse
noncomputable section
open Matrix Return
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

theorem self_le {B : Matrix I J ℝ} (h : Contractive B) (x : I → ℝ) :
    mass (defect B *ᵥ x) ≤ form (defect B) x := by
  have g := h (x - defect B *ᵥ x)
  have u := form_pos B (defect B *ᵥ x)
  have k := split_form B (defect B *ᵥ x)
  have e : x ⬝ᵥ (defect B *ᵥ (defect B *ᵥ x)) = mass (defect B *ᵥ x) := by
    rw [dotProduct_mulVec,← mulVec_transpose,sym_defect]
    rfl
  rw [form,mulVec_sub,sub_dotProduct,dotProduct_sub,e,dotProduct_sub] at g
  unfold form mass at *
  linarith

theorem amplify_step {B : Matrix I J ℝ} (h : Contractive B) (x : I → ℝ) :
    form (response (update B)) x ≤ (9/4) * form (response B) x := by
  have a : (9:ℝ) • response B - (4:ℝ) • response (update B) =
      (5:ℝ) • (response B * response B) + response B * defect B * response B := by
    simp only [defect,closes,correct,Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc]
    ext i j
    simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul]
    ring
  have p : form (response B * response B) x = mass (response B *ᵥ x) := by
    rw [form,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,sym_response]
    rfl
  have eq := congrArg (fun A => form A x) a
  dsimp only at eq
  have tr := trans_form (sym_response B) (defect B) x
  have good := h (response B *ᵥ x)
  have b := mass_pos (response B *ᵥ x)
  simp only [form,sub_mulVec,add_mulVec,smul_mulVec,dotProduct_sub,dotProduct_add,
    dotProduct_smul,smul_eq_mul] at eq p tr good ⊢
  linarith

theorem amplify {B : Matrix I J ℝ} (h : Contractive B) (n : ℕ) (x : I → ℝ) :
    form (response (update^[n] B)) x ≤ (9/4:ℝ)^n * form (response B) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (amplify_step (contract_all h n) x).trans
      (mul_le_mul_of_nonneg_left ih (by norm_num))

/-- The dual estimate is valid for all vectors and all finite tables. -/
theorem weak {B : Matrix I J ℝ} (h : Contractive B) (n : ℕ) (x : I → ℝ) :
    (9/4:ℝ)^n * mass (Bᵀ *ᵥ (defect (update^[n] B) *ᵥ x)) ≤
      2 * form (defect (update^[n] B)) x := by
  let A := defect (update^[n] B)
  let u := Bᵀ *ᵥ (A *ᵥ x)
  let t := (9/4:ℝ)^n
  have g := contract_all h n (x - (t/2) • (B *ᵥ u))
  have b := attainable h n u
  have eq : (B *ᵥ u) ⬝ᵥ (A *ᵥ x) = mass u := by
    rw [dotProduct_comm,dotProduct_mulVec,← mulVec_transpose]
    rfl
  have e : x ⬝ᵥ (A *ᵥ (B *ᵥ u)) = mass u := by
    rw [dotProduct_mulVec,← mulVec_transpose]
    have sym : Aᵀ = A := sym_defect _
    rw [sym,dotProduct_comm]
    exact eq
  change 0 ≤ form A (x - (t/2) • (B *ᵥ u)) at g
  change t * form A (B *ᵥ u) ≤ 2 * mass u at b
  change t * mass u ≤ 2 * form A x
  simp only [form,mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,eq,e] at g
  have pos : 0 ≤ t := pow_nonneg (by norm_num) _
  have z := mul_le_mul_of_nonneg_left b pos
  unfold form at *
  linarith

def score (i : I) (v : I → ℝ) := 2*v i - mass v

theorem necessary {B : Matrix I J ℝ} (h : Contractive B) (n : ℕ) (i : I) :
    ∃ v, 1 - response (update^[n] B) i i ≤ score i v ∧
      (9/4:ℝ)^n * mass (Bᵀ *ᵥ v) ≤ 2 := by
  let X := update^[n] B
  let v := defect X *ᵥ point i
  have e : form (defect X) (point i) = v i := by
    change point i ⬝ᵥ v = _
    rw [point,single_dotProduct,one_mul]
  have b := self_le (contract_all h n) (point i)
  have z := weak h n (point i)
  have p := form_pos X (point i)
  rw [at_point] at p
  change mass v ≤ form (defect X) (point i) at b
  change _ ≤ 2 * form (defect X) (point i) at z
  refine ⟨v,?_,?_⟩
  · rw [← residual_at,score,← e]
    exact le_sub_iff_add_le.mpr (by linarith)
  · rw [residual_at] at z
    exact z.trans (by linarith)

end
end Pulse
