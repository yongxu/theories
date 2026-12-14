import UniformLimit
import PairTable

/-! In particular, arbitrary graphs encoded by ordinary two-ended
columns have a vanishing all-time tail at this receiver. Reversing
rows and columns may invalidate this property. -/
namespace Pulse
noncomputable section
open Matrix Return Finset
variable {I J : Type*} [Fintype I] [Fintype J] {B : Matrix I J ℝ}

def Thin (B : Matrix I J ℝ) :=
  (∀ a j, B a j ≠ 0 → B a j = 1/4) ∧
  (∀ j a b, a ≠ b → B a j ≠ 0 → B b j ≠ 0 →
    ∀ c, B c j ≠ 0 → c = a ∨ c = b)

theorem thin_spreads (h : Thin B) : Spreads B 16 := by
  classical
  apply binary_columns
  intro a b ne nz
  have some_col : ∃ j, B a j ≠ 0 ∧ B b j ≠ 0 := by
    by_contra! no
    apply nz
    rw [entry]
    have z : (∑ j, B a j * B b j) = 0 := by
      apply sum_eq_zero
      intro j _
      by_cases e : B a j = 0
      · rw [e,zero_mul]
      · rw [no j e,mul_zero]
    rw [z,zero_div]
  obtain ⟨j,p,q⟩ := some_col
  refine ⟨j,fun x => ?_⟩
  rw [mulVec,dotProduct]
  have small : ∑ i, Bᵀ j i * x i = ∑ i ∈ ({a,b} : Finset I), Bᵀ j i * x i := by
    symm
    apply sum_subset (subset_univ _)
    intro c _ off
    have z : B c j = 0 := by
      by_contra u
      exact off (by simpa using h.2 j a b ne p q c u)
    rw [transpose_apply,z,zero_mul]
  rw [small,sum_pair ne,transpose_apply,transpose_apply,h.1 _ _ p,h.1 _ _ q]
  ring

theorem thin_limit {ε : ℝ} (pe : 0 < ε) :
    ∃ R : ℕ, ∀ {U F : Type} [Fintype U] [Fintype F] [DecidableEq U] [DecidableEq F]
      (A : Matrix U F ℝ) (a b : U) (j : F) (s : ℝ),
      Thin A → Contractive A → s^2 ≤ 1 →
      (∀ l, A l j = 0) → Beyond A R a b →
      ∀ t, |echo A a j t - echo (scale A b s) a j t| < ε := by
  obtain ⟨R,h⟩ := uniform_limit (by norm_num : (0:ℝ) < 16) pe
  exact ⟨R,fun A a b j s thin ha small empty far =>
    h A a b j s (thin_spreads thin) ha (scale_contract ha b small) empty far⟩

end
end Pulse
