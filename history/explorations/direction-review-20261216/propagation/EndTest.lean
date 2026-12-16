import ResidualEstimate
import InitialPulse

/-! The upper test uses a preserved constraint. The lower test uses a
single constructible two-end output. Neither needs an eigenbasis. -/
namespace Pulse
noncomputable section
open Matrix Return Finset
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

def point (i : I) : I → ℝ := Pi.single i 1

theorem at_point (A : Matrix I I ℝ) (i : I) : form A (point i) = A i i := by
  rw [form,point,mulVec_single_one,single_dotProduct,one_mul]
  rfl

omit [Fintype I] in
theorem point_self (i : I) : point i i = 1 := Pi.single_eq_same _ _

theorem mass_point (i : I) : mass (point i) = 1 := by
  rw [mass,point,single_dotProduct,Pi.single_eq_same,one_mul]

theorem residual_at (B : Matrix I J ℝ) (i : I) :
    form (defect B) (point i) = 1 - response B i i := by
  rw [split_form,mass_point,at_point]

theorem constraint_at {B : Matrix I J ℝ} (h : Contractive B) (n : ℕ)
    {v : I → ℝ} {i : I} (zero : Bᵀ *ᵥ v = 0) (unit : v i = 1) (t : ℝ) :
    response (update^[n] B) i i ≤ 1 - 2*t + t^2 * mass v := by
  have g := contract_all h n (point i - t • v)
  have b : mass (point i - t • v) = 1 - 2*t + t^2 * mass v := by
    simp only [mass,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,point,single_dotProduct,dotProduct_single,Pi.sub_apply,Pi.smul_apply,
      Pi.single_eq_same,unit]
    ring
  rw [split_form,b,form_response,mulVec_sub,mulVec_smul,zero_stays zero,smul_zero,sub_zero,
    ← form_response,at_point] at g
  exact sub_nonneg.mp g

theorem constraint {B : Matrix I J ℝ} (h : Contractive B) (n : ℕ)
    {v : I → ℝ} {i : I} (zero : Bᵀ *ᵥ v = 0) (unit : v i = 1) (total : mass v ≤ 7/2) :
    response (update^[n] B) i i ≤ 5/7 := by
  linarith [constraint_at h n zero unit (2/7)]

/-- A total cost bound for exciting the two ends at once.
No claim that the observer can prepare this input. It is a proof witness. -/
theorem endpoint {X : Matrix I J ℝ} (hx : Contractive X)
    {i k : I} (ne : i ≠ k) {z : ℝ} (sq : z^2 = 1) {w : J → ℝ}
    (signal : X *ᵥ w = point i - (z/2) • point k) (n : ℕ)
    (cost : 2 * mass w ≤ (9/4:ℝ)^n * (1/4096)) :
    25/32 < response (update^[n] X) i i := by
  have low : 0 ≤ mass w := mass_pos _
  have c : 2 * mass ((4/5:ℝ) • w) ≤ (9/4:ℝ)^n * (1/4096) := by
    simp only [mass,smul_dotProduct,dotProduct_smul,smul_eq_mul] at low cost ⊢
    linarith
  have g := hit hx n (point i) _ c
  have b : mass (point i - X *ᵥ ((4/5:ℝ) • w)) = 1/5 := by
    rw [mulVec_smul,signal]
    simp only [mass,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,point,single_dotProduct,Pi.single_apply,ite_true,if_neg ne,if_neg ne.symm]
    nlinarith
  rw [b,residual_at] at g
  linarith

/-- Local probe. A reserve column stays empty. At the chosen round write
one new entry and read *the same* entry after one unmodified update. -/
def inject (X : Matrix I J ℝ) (i : I) (j : J) [DecidableEq J] : Matrix I J ℝ :=
  Matrix.of fun l a => X l a + point i l * point j a

theorem probe [DecidableEq J] (X : Matrix I J ℝ) (i : I) (j : J) (empty : ∀ l, X l j = 0) :
    update (inject X i j) i j = 5/4 - response X i i / 2 := by
  let Y := inject X i j
  have atJ (l : I) : Y l j = point i l := by simp [Y,inject,empty,point_self]
  have sq : response Y i i = response X i i + 1/2 := by
    rw [entry,entry]
    have e : ∑ a, Y i a * Y i a = (∑ a, X i a * X i a) + 1 := by
      rw [← sum_erase_add _ _ (mem_univ j),← sum_erase_add _ (fun a => X i a * X i a)
        (mem_univ j),atJ,point_self,empty]
      have same : ∑ a ∈ univ.erase j, Y i a * Y i a = ∑ a ∈ univ.erase j, X i a * X i a :=
        sum_congr rfl fun a ha => by simp [Y,inject,point,Pi.single_apply,(mem_erase.mp ha).1]
      rw [same]
      ring
    rw [e]
    ring
  have mul : (response Y * Y) i j = response Y i i := by
    simp only [Matrix.mul_apply,atJ,point,Pi.single_apply, mul_ite,mul_one,mul_zero]
    simp
  change update Y i j = _
  rw [update,Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,
    atJ,point_self,mul,sq]
  ring

end
end Pulse
