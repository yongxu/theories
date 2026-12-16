import TwoAmplitudes

/-! Every Hermitian matrix is reached. No extra directions
or correlations are assigned by the change of coordinates. -/
namespace Radar.Carrier.Spin
noncomputable section
open Matrix
open scoped ComplexOrder
variable {t z x y s u v w : ℝ}

variable {A : Op}

theorem onto (a : A.IsHermitian) :
    ∃ t z x y : ℝ, matrix t z x y = A := by
  have h (i j : Fin 2) : star (A j i) = A i j := by
    simpa only [conjTranspose_apply] using congrArg (fun X : Op => X i j) a.eq
  have diag (i : Fin 2) : (A i i).im = 0 := by
    have e := congrArg Complex.im (h i i)
    simp at e
    linarith
  have l : (A 1 0).re = (A 0 1).re := by simpa using congrArg Complex.re (h 0 1)
  have k : -(A 1 0).im = (A 0 1).im := by simpa using congrArg Complex.im (h 0 1)
  refine ⟨(A 0 0).re + (A 1 1).re,(A 0 0).re - (A 1 1).re,
    2*(A 1 0).re,2*(A 1 0).im,?_⟩
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [matrix,diag] <;> linarith

theorem add (t z x y s u v w : ℝ) :
    matrix (t+s) (z+u) (x+v) (y+w) = matrix t z x y + matrix s u v w := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [matrix] <;> ring

theorem scale (s t z x y : ℝ) :
    matrix (s*t) (s*z) (s*x) (s*y) = s • matrix t z x y := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [matrix,Complex.real_smul] <;> ring

end
end Radar.Carrier.Spin
