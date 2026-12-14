import EndTest
import DepthFromGrowth

/-! A necessary condition for a signal to be visible after two histories
were indistinguishable for a long time. -/
namespace Pulse
noncomputable section
open Matrix Return
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

theorem growth_identity (B : Matrix I J ℝ) :
    (4:ℝ) • (response (update B) - response B) =
    (4:ℝ) • (response B * defect B * response B) +
      (5:ℝ) • (defect B * response B * defect B) := by
  simp only [defect,closes,correct,Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc]
  ext i j
  simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul]
  ring

theorem growth {B : Matrix I J ℝ} (h : Contractive B) (x : I → ℝ) :
    form (response B) x ≤ form (response (update B)) x := by
  have e := congrArg (fun A => form A x) (growth_identity B)
  dsimp only at e
  have add (A C : Matrix I I ℝ) : form (A+C) x = form A x + form C x := by
    simp only [form,add_mulVec,dotProduct_add]
  have sub (A C : Matrix I I ℝ) : form (A-C) x = form A x - form C x := by
    simp only [form,sub_mulVec,dotProduct_sub]
  have sm (a : ℝ) (A : Matrix I I ℝ) : form (a • A) x = a * form A x := by
    simp only [form,smul_mulVec,dotProduct_smul,smul_eq_mul]
  rw [sm,sub,add,sm,sm,trans_form (sym_response B),trans_form (sym_defect B)] at e
  linarith [h (response B *ᵥ x),form_pos B (defect B *ᵥ x)]

theorem increasing {B : Matrix I J ℝ} (h : Contractive B) (x : I → ℝ) :
    Monotone fun n : ℕ => form (response (update^[n] B)) x := by
  apply monotone_nat_of_le_succ
  intro n
  rw [Function.iterate_succ_apply']
  exact growth (contract_all h n) x

/-- If an observable agrees at m, any positive gap later forces a large
input for generating the attainable part in the stronger history. -/
theorem cost {B X : Matrix I J ℝ} (hB : Contractive B) (hX : Contractive X)
    {x z : I → ℝ} {u : J → ℝ} (repr : x = X *ᵥ u + z) (hz : Xᵀ *ᵥ z = 0)
    {m n : ℕ} (le : m ≤ n)
    (same : form (response (update^[m] B)) x = form (response (update^[m] X)) x) :
    (9/4:ℝ)^m * (form (response (update^[n] X)) x - form (response (update^[n] B)) x)
      ≤ 2 * mass u := by
  have low := (bracket hX repr hz n).1
  have up := (bracket hX repr hz m).2
  rw [split_form] at low up
  apply le_trans _ up
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by norm_num) _)
  have inc := increasing hB x le
  dsimp only at inc
  linarith

theorem from_distance {B : Matrix I J ℝ} {k i : I} {s : ℝ} (hB : Contractive B)
    (hX : Contractive (scale B k s)) {z : I → ℝ} {u : J → ℝ}
    (repr : point i = scale B k s *ᵥ u + z) (hz : (scale B k s)ᵀ *ᵥ z = 0)
    {m n : ℕ} (off : Beyond B (count 1 m + 1) i k) (le : m ≤ n) :
    (9/4:ℝ)^m * (response (update^[n] (scale B k s)) i i - response (update^[n] B) i i)
      ≤ 2 * mass u := by
  have eq (j : J) : update^[m] B i j = update^[m] (scale B k s) i j := by
    rw [iteration,iteration]
    rw [← degree_iter] at off
    exact outer_eq _ off s j
  have same : form (response (update^[m] B)) (point i) =
      form (response (update^[m] (scale B k s))) (point i) := by
    simp only [at_point,entry,eq]
  simpa only [at_point] using cost hB hX repr hz le same

end
end Pulse
