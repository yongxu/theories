import DefectWitness

/-! At family level a positive residual persists at arbitrarily late
rounds exactly when uniformly visible approximate constraints exist.
The table may depend on the requested round. -/
namespace Pulse
noncomputable section
open Matrix Return
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

theorem sufficient {B : Matrix I J ℝ} (h : Contractive B) (n : ℕ)
    (i : I) (v : I → ℝ) {r : ℝ} (pos : 0 < r)
    (small : (9/4:ℝ)^n * mass (Bᵀ *ᵥ v) ≤ 2*r^2) :
    score i v - 2*r ≤ 1 - response (update^[n] B) i i := by
  let X := update^[n] B
  have up : form (response X) v ≤ r^2 := by
    have a := amplify h n v
    rw [form_response B] at a
    exact a.trans (by linarith)
  have lo : 0 ≤ form (defect X) (point i - v) := contract_all h n _
  have test := form_pos X (v - r • point i)
  have b : form (response X) (point i) ≤ 1 := by
    have a := contract_all h n (point i)
    rw [split_form,mass_point] at a
    exact sub_nonneg.mp a
  have cm : mass (point i - v) = 1 - score i v := by
    simp only [mass,score,sub_dotProduct,dotProduct_sub,point,
      single_dotProduct,dotProduct_single,Pi.sub_apply,Pi.single_eq_same]
    ring
  rw [split_form,cm] at lo
  change score i v - 2*r ≤ 1 - response X i i
  rw [← at_point (response X) i]
  have p := mul_le_mul_of_nonneg_left b (sq_nonneg r)
  have z := form_pos X v
  simp only [form,mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,smul_dotProduct,
    dotProduct_smul,smul_eq_mul] at lo test up z p ⊢
  apply le_of_mul_le_mul_left _ pos
  linarith [mul_le_mul_of_nonneg_left lo pos.le,mul_nonneg pos.le z]

/-- One finite experiment with a specified site. The size need not be the
same across experiments. -/
structure Test where
  Row : Type
  Col : Type
  [fi : Fintype Row]
  [fj : Fintype Col]
  [dec : DecidableEq Row]
  table : Matrix Row Col ℝ
  site : Row
  bound : Contractive table

attribute [instance] Test.fi Test.fj Test.dec

def Test.loss (T : Test) (n : ℕ) :=
  1 - response (update^[n] T.table) T.site T.site

def Persists (P : Test → Prop) := ∃ δ : ℝ, 0 < δ ∧
  ∀ n, ∃ T : Test, P T ∧ δ ≤ T.loss n

def Approximate (P : Test → Prop) := ∃ δ : ℝ, 0 < δ ∧
  ∀ ε : ℝ, 0 < ε → ∃ T : Test, P T ∧ ∃ v,
    δ ≤ score T.site v ∧ mass (T.tableᵀ *ᵥ v) ≤ ε

theorem enough_exponent {a b : ℝ} (pos : 0 < b) :
    ∃ n : ℕ, a ≤ (9/4:ℝ)^n * b := by
  obtain ⟨n,hn⟩ := exists_nat_gt (a/b)
  have e : (n:ℝ) ≤ (9/4:ℝ)^n := by
    have q : n ≤ 2^n := (Nat.lt_two_pow_self).le
    have t : (n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast q
    exact t.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
  exact ⟨n,(div_le_iff₀ pos).mp (hn.le.trans e)⟩

theorem persists_iff (P : Test → Prop) : Persists P ↔ Approximate P := by
  constructor
  · rintro ⟨d,p,h⟩
    refine ⟨d,p,fun e he => ?_⟩
    obtain ⟨n,ne⟩ := enough_exponent (a := 2) he
    obtain ⟨T,g,b⟩ := h n
    obtain ⟨v,gap,m⟩ := necessary T.bound n T.site
    exact ⟨T,g,v,b.trans gap,le_of_mul_le_mul_left (m.trans ne) (by positivity)⟩
  · rintro ⟨d,p,h⟩
    refine ⟨d/2,by positivity,fun n => ?_⟩
    obtain ⟨T,g,v,gap,m⟩ := h (2*(d/4)^2/(9/4:ℝ)^n) (by positivity)
    have b := sufficient T.bound n T.site v (show 0 < d/4 by positivity)
      ((le_div_iff₀' (by positivity)).mp m)
    exact ⟨T,g,le_trans (by linarith) b⟩

end
end Pulse
