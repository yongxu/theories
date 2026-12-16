import TwoAmplitudes

/-! Positivity is exactly the future-cone condition.
The reverse implication uses a sum of two positive matrices,
so it also covers boundary rays and the zero input. -/
namespace Radar.Carrier.Spin
noncomputable section
open Matrix
open scoped ComplexOrder
variable {t z x y s u v w : ℝ}

theorem characteristic (t z x y : ℝ) :
    matrix t z x y * matrix t z x y + ((t^2-(z^2+x^2+y^2))/4 : ℝ) • (1 : Op)
      = t • matrix t z x y := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [matrix,Complex.mul_re,Complex.mul_im,Complex.real_smul,pow_two]
  all_goals ring

theorem positive :
    (matrix t z x y).PosSemidef ↔ 0 ≤ t ∧ z^2+x^2+y^2 ≤ t^2 := by
  constructor
  · intro h
    have p := h.trace_nonneg
    have q := h.det_nonneg
    rw [total,Complex.zero_le_real] at p
    rw [area,Complex.zero_le_real] at q
    exact ⟨p,by linarith⟩
  rintro ⟨p,q⟩
  rcases p.eq_or_lt with rfl|h
  · have a : z = 0 := by nlinarith [sq_nonneg x,sq_nonneg y]
    have b : x = 0 := by nlinarith [sq_nonneg z,sq_nonneg y]
    have c : y = 0 := by nlinarith [sq_nonneg z,sq_nonneg x]
    have e : matrix 0 z x y = 0 := by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [matrix,a,b,c]
    rw [e]
    exact .zero
  have e := posSemidef_conjTranspose_mul_self (matrix t z x y)
  rw [show (matrix t z x y)ᴴ = matrix t z x y from hermitian _ _ _ _] at e
  have j := e.add (Matrix.PosSemidef.one.smul (show 0 ≤ (t^2-(z^2+x^2+y^2))/4 by linarith))
  rw [characteristic] at j
  simpa only [smul_smul,inv_mul_cancel₀ h.ne',one_smul] using j.smul (inv_pos.mpr h).le

end
end Radar.Carrier.Spin
