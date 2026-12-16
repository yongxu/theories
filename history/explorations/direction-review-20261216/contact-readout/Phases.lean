import QuantumOperatorLayer.QuantumOperatorBase

/-! A binary projective readout of an equatorial qubit. -/
namespace ContactEcho
open scoped Matrix
open QuantumOperatorLayer
noncomputable section

abbrev BitState := DensityState (Fin 2)
abbrev PairState := DensityState (Fin 2 × Fin 2)

structure Phase where
  x : ℝ
  y : ℝ
  circle : x*x + y*y = 1

def z (v : Phase) : ℂ := ⟨v.x, v.y⟩
def opp (v : Phase) : Phase := ⟨-v.x, -v.y, by simpa using v.circle⟩
def u : ℂ := (Real.sqrt 2 : ℂ)⁻¹
def vec (v : Phase) : Fin 2 → ℂ := ![u, z v * u]

private theorem sq : u * u = 1/2 := by
  unfold u
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

private theorem real_u : star u = u := by
  unfold u
  rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]

private theorem norm_z (v : Phase) : star (z v) * z v = 1 := by
  apply Complex.ext <;> simp [z, v.circle]; nlinarith [v.circle]

private theorem norm2 (v : Phase) : z v * u * star (z v * u) = 1/2 := by
  rw [star_mul, real_u]
  calc
    _ = (star (z v) * z v) * (u * u) := by ring
    _ = _ := by rw [norm_z, sq, one_mul]

theorem vec_unit (v : Phase) : star (vec v) ⬝ᵥ vec v = 1 := by
  simp only [dotProduct, Fin.sum_univ_two, vec, Pi.star_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, real_u, sq]
  rw [mul_comm (star _), norm2]
  norm_num

def source (v : Phase) := DensityState.pure (vec v) (vec_unit v)
def bath := DensityState.maxMixed (Fin 2)

theorem sourceMat (v : Phase) :
    (source v).mat = !![1/2, star (z v)/2; z v/2, 1/2] := by
  ext i j
  fin_cases i <;> fin_cases j
  · change u * star u = 1/2
    rw [real_u, sq]
  · change u * star (z v * u) = star (z v)/2
    rw [star_mul, real_u, ← mul_assoc, sq]; ring
  · change z v * u * star u = z v/2
    rw [real_u, mul_assoc, sq]; ring
  · exact norm2 v

/-- Both effects are positive, and together they exhaust the outcomes. -/
theorem projective (v : Phase) :
    (source v).mat + (source (opp v)).mat = 1 ∧
    (source v).mat * (source v).mat = (source v).mat := by
  constructor
  · rw [sourceMat, sourceMat, show z (opp v) = -z v from rfl]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num <;> ring
  · ext i j
    simp only [source, DensityState.pure, Matrix.vecMulVec_apply, Matrix.mul_apply]
    simp_rw [mul_assoc, ← Finset.mul_sum, ← mul_assoc, ← Finset.sum_mul]
    rw [← dotProduct, vec_unit, one_mul]

def born (a : Phase) (ρ : BitState) : ℝ := ((source a).mat * ρ.mat).trace.re

theorem readSource (a v : Phase) : born a (source v) = (1 + a.x*v.x + a.y*v.y) / 2 := by
  unfold born
  rw [sourceMat, sourceMat]
  norm_num [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, z,
    div_eq_mul_inv]
  ring

theorem readBath (a : Phase) : born a bath = 1/2 := by
  unfold born bath
  simp only [DensityState.maxMixed, Matrix.mul_smul, Matrix.trace_smul,
    DensityState.trace_one, smul_eq_mul, mul_one]
  norm_num
end
#print axioms projective
#print axioms vec_unit
#print axioms readSource
#print axioms readBath
end ContactEcho
