import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A coordinate system for the cone, introduced only after
the dimension test. The four real coordinates below parametrize
all Hermitian operators on two complex amplitudes. -/
namespace Radar.Carrier.Spin
noncomputable section
open Matrix
open scoped ComplexOrder
variable {t z x y s u v w : ℝ}

abbrev Op := Matrix (Fin 2) (Fin 2) ℂ

def matrix (t z x y : ℝ) : Op :=
  !![Complex.mk ((t+z)/2) 0, Complex.mk (x/2) (-(y/2));
     Complex.mk (x/2) (y/2), Complex.mk ((t-z)/2) 0]

theorem hermitian (t z x y : ℝ) : (matrix t z x y).IsHermitian := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [matrix,conjTranspose_apply]

theorem total (t z x y : ℝ) : (matrix t z x y).trace = (t : ℂ) := by
  apply Complex.ext <;> simp [Matrix.trace,Fin.sum_univ_two,matrix]
  ring

theorem area (t z x y : ℝ) :
    (matrix t z x y).det = (((t^2 - (z^2+x^2+y^2))/4 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  apply Complex.ext <;> simp only [Complex.ofReal_re,Complex.ofReal_im] <;>
    simp [matrix,Complex.mul_re,Complex.mul_im]
  all_goals ring

theorem pairing (t z x y s u v w : ℝ) :
    (matrix t z x y * matrix s u v w).trace = (((t*s+z*u+x*v+y*w)/2 : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [Matrix.trace,Fin.sum_univ_two,matrix,Complex.mul_re,Complex.mul_im] <;>
    ring

theorem faithful : matrix t z x y = matrix s u v w ↔ t = s ∧ z = u ∧ x = v ∧ y = w := by
  constructor
  · intro b
    have h := congrArg (fun a : Op => (a 0 0).re) b
    have i := congrArg (fun a : Op => (a 1 1).re) b
    have j := congrArg (fun a : Op => (a 1 0).re) b
    have k := congrArg (fun a : Op => (a 1 0).im) b
    simp [matrix] at h i j k
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  rintro ⟨rfl,rfl,rfl,rfl⟩
  rfl

end
end Radar.Carrier.Spin
