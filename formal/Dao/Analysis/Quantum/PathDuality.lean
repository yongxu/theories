import Dao.Core.Kernel.Observation
import Dao.Analysis.Quantum.CarrierReadout

/-!
# Two paths, one marker

The two arms apply `U` and `V` to the same independently prepared finite marker.
We use complex amplitudes and the Born trace rule. A screen point has amplitudes
`a, b` from the two arms. Scanning one relative phase at a balanced output port
gives exactly the contrast used in the path-guessing bound below.

This recovers the operational part of CFP3 (`WaveParticleComplementarity`).
Factoring both the initial state and the effect into Gram products lets us work
directly with a mixed marker. The measurement acts on the marker alone.
The XZ disk is an instance of the three-direction cone in `CarrierReadout`.

**Main theorem.** `duality`: bounds the distinguishability of the two paths by any binary effect
on the marker against the interference visibility measured by phase scanning.
-/

noncomputable section
namespace Dao.Analysis.Quantum.PathDuality

open Dao.Analysis.Quantum.QuantumRelativeEntropy
open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (ω : DensityState ι) (U V : Matrix ι ι ℂ)

/-- The off-diagonal coefficient after the marker is discarded. -/
def coherence : ℂ := (U * ω.mat * Vᴴ).trace

/-- The intensity at one screen point, with propagation included in `a,b`. -/
def intensity (a b : ℂ) : ℝ :=
  let S := a • U + b • V
  (S * ω.mat * Sᴴ).trace.re

theorem normalized (hU : Uᴴ * U = 1) : coherence ω U U = 1 := by
  unfold coherence
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, ω.traceOne]

/-- Which terms survive when the marker is ignored? -/
theorem interference (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (a b : ℂ) :
    intensity ω U V a b =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a * conj b * coherence ω U V).re := by
  have hconj : coherence ω V U = conj (coherence ω U V) := by
    unfold coherence
    rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
      ω.psd.isHermitian.eq, Matrix.mul_assoc]
  unfold intensity
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    Complex.star_def]
  change (conj a * (a * coherence ω U U + b * coherence ω V U) +
    conj b * (a * coherence ω U V + b * coherence ω V V)).re = _
  rw [normalized ω U hU, normalized ω V hV, hconj]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, mul_one]
  ring

/-- Each balanced splitter contributes a factor of `1/√2` to the amplitudes. -/
def port (z : ℂ) : ℝ := intensity ω U V z 1 / 4

theorem phaseScan (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) {z : ℂ} (hz : ‖z‖ = 1) :
    port ω U V z = (1 + (z * coherence ω U V).re) / 2 := by
  rw [port, interference ω U V hU hV, hz, norm_one, map_one, mul_one]
  ring

private theorem align (c : ℂ) : ∃ z : ℂ, ‖z‖ = 1 ∧ z * c = ↑‖c‖ := by
  by_cases hc : c = 0
  · exact ⟨1, norm_one, by simp [hc]⟩
  refine ⟨↑‖c‖ / c, ?_, div_mul_cancel₀ _ hc⟩
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.mpr hc)]

/-- The largest separation between two port probabilities is attained at
opposite phases. The two extrema sum to one on this balanced port. -/
theorem fringeContrast (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    IsGreatest {r : ℝ | ∃ z w : ℂ, ‖z‖ = 1 ∧ ‖w‖ = 1 ∧ r = port ω U V z - port ω U V w}
      ‖coherence ω U V‖ := by
  obtain ⟨z, hz, h⟩ := align (coherence ω U V)
  have hn : ‖-z‖ = 1 := by rwa [norm_neg]
  refine ⟨⟨z, -z, hz, hn, ?_⟩, ?_⟩
  · rw [phaseScan ω U V hU hV hz, phaseScan ω U V hU hV hn,
      neg_mul, h, Complex.neg_re, Complex.ofReal_re]
    ring
  · rintro r ⟨z, w, hz, hw, rfl⟩
    rw [phaseScan ω U V hU hV hz, phaseScan ω U V hU hV hw]
    have bound (u : ℂ) (hu : ‖u‖ = 1) : |(u * coherence ω U V).re| ≤ ‖coherence ω U V‖ := by
      simpa only [norm_mul, hu, one_mul] using Complex.abs_re_le_norm (u * coherence ω U V)
    linarith [(abs_le.mp (bound z hz)).2, (abs_le.mp (bound w hw)).1]

private def flatten (A : Matrix ι ι ℂ) : EuclideanSpace ℂ (ι × ι) :=
  WithLp.toLp 2 (fun ij => A ij.1 ij.2)

omit [DecidableEq ι] in
private theorem gram (X Y : Matrix ι ι ℂ) :
    (X * Yᴴ).trace = ⟪flatten Y, flatten X⟫_ℂ := by
  simp [flatten, PiLp.inner_apply, Matrix.trace, Matrix.mul_apply,
    Fintype.sum_prod_type, RCLike.inner_apply]

/-- The probability of the first answer on the indicated arm. -/
def read (M : Matrix ι ι ℂ) : ℝ := (M * (U * ω.mat * Uᴴ)).trace.re

private theorem branches (M : Matrix ι ι ℂ) (hM : M.PosSemidef) :
    ∃ x y : EuclideanSpace ℂ (ι × ι), read ω U M = ‖x‖ ^ 2 ∧ read ω V M = ‖y‖ ^ 2 ∧
      (M * (U * ω.mat * Vᴴ)).trace = ⟪y, x⟫_ℂ := by
  obtain ⟨A, hA⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp ω.psd.nonneg
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hM.nonneg
  rw [Matrix.star_eq_conjTranspose] at hA hB
  let f := fun X : Matrix ι ι ℂ => flatten (Bᴴ * X * A)
  have h (X Y : Matrix ι ι ℂ) :
      (M * (X * ω.mat * Yᴴ)).trace = ⟪f Y, f X⟫_ℂ := by
    unfold f
    rw [← gram, hA, hB, Matrix.mul_assoc B Bᴴ, Matrix.trace_mul_comm B]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  refine ⟨f U, f V, ?_, ?_, h U V⟩
  · rw [read, h U U]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (f U)
  · rw [read, h V V]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (f V)

private theorem split (M : Matrix ι ι ℂ) :
    (M * (U * ω.mat * Vᴴ)).trace + ((1 - M) * (U * ω.mat * Vᴴ)).trace =
    coherence ω U V := by
  rw [← Matrix.trace_add, ← Matrix.add_mul, add_sub_cancel, Matrix.one_mul, coherence]

private theorem readSplit (hU : Uᴴ * U = 1) (M : Matrix ι ι ℂ) :
    read ω U M + read ω U (1 - M) = 1 := by
  rw [read, read, ← Complex.add_re, split, normalized ω U hU, Complex.one_re]

/-- Englert's bound for every binary measurement on a possibly mixed marker.
With equal priors, the difference of the two probabilities is twice the
success advantage over a fair guess, up to relabelling the answers. -/
theorem duality (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (M : Matrix ι ι ℂ) (hM : M.PosSemidef) (hN : (1 - M).PosSemidef) :
    ‖coherence ω U V‖ ^ 2 + (read ω U M - read ω V M) ^ 2 ≤ 1 := by
  obtain ⟨x, y, hx, hy, hxy⟩ := branches ω U V M hM
  obtain ⟨s, t, hs, ht, hst⟩ := branches ω U V (1 - M) hN
  have hc : ‖coherence ω U V‖ ≤ ‖y‖ * ‖x‖ + ‖t‖ * ‖s‖ := by
    rw [← split ω U V M, hxy, hst]
    exact (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
  have hxs := readSplit ω U hU M
  have hyt := readSplit ω V hV M
  rw [hx, hs] at hxs
  rw [hy, ht] at hyt
  rw [hx, hy]
  refine (add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) hc 2) _).trans ?_
  have hpair : ‖s‖ ^ 2 * ‖t‖ ^ 2 = (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) := by
    rw [← eq_sub_of_add_eq' hxs, ← eq_sub_of_add_eq' hyt]
  have hxs' := congrArg (fun z => ‖x‖ ^ 2 * z) hxs
  have hyt' := congrArg (fun z => ‖y‖ ^ 2 * z) hyt
  nlinarith only [hpair, sq_nonneg (‖x‖ * ‖s‖ - ‖y‖ * ‖t‖), hxs', hyt']

open CarrierReadout

/-- No choice of a matrix effect for the count is needed. Its bounded
additivity on the carrier cone suffices, given a common three-axis frame
and the two conditional states in that frame. -/
theorem countDuality {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (e : Axes H) {f : ℝ × H → ℝ} (hf : Counts f)
    (ρ : DensityState (Fin 2)) (A B : Op) (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1)
    {x y : ℝ × H} (hx : A * ρ.mat * Aᴴ = block e x) (hy : B * ρ.mat * Bᴴ = block e y) :
    ‖coherence ρ A B‖ ^ 2 + (f x - f y) ^ 2 ≤ 1 := by
  obtain ⟨M, ⟨hM, hN, h⟩, _⟩ := hf.born e
  have xok := (positiveBlock e x).mp (hx ▸ ρ.psd.mul_mul_conjTranspose_same A)
  have yok := (positiveBlock e y).mp (hy ▸ ρ.psd.mul_mul_conjTranspose_same B)
  simpa only [read, hx, hy, h x xok, h y yok, Complex.ofReal_re] using
    duality ρ A B hA hB M hM hN

/-! ## A fixed interaction can erase all contrast with or without a path record. -/

/-- Conditional sign flip on the second arm. -/
def Z : Op := !![1, 0; 0, -1]

theorem zUnitary : Zᴴ * Z = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Z, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

/-- Detector with a real Bloch vector in the closed XZ disk. -/
def detector (v d : ℝ) (h : v ^ 2 + d ^ 2 ≤ 1) : DensityState (Fin 2) :=
  density (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
    ⟨(1, !₂[v, d, 0]), by
      change ‖(!₂[v, d, 0] : EuclideanSpace ℝ (Fin 3))‖ ≤ 1
      have hs : ‖(!₂[v, d, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = v ^ 2 + d ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
        simp [Fin.sum_univ_three, pow_two]
      nlinarith, rfl⟩

variable (v d : ℝ) (h : v ^ 2 + d ^ 2 ≤ 1)

theorem detectorMat :
    (detector v d h).mat = !![(1 + (v : ℂ)) / 2, (d : ℂ) / 2; (d : ℂ) / 2, (1 - (v : ℂ)) / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [detector, density, block]

theorem detectorCoherence :
    coherence (detector v d h) 1 Z = v := by
  simp only [coherence, Matrix.one_mul, Matrix.trace, Fin.sum_univ_two,
    Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp [detectorMat, Z]
  ring

def plus : Op := (detector 0 1 (by norm_num)).mat

theorem plusEffect : plus.PosSemidef ∧ (1 - plus).PosSemidef := by
  have heq : 1 - plus = (detector 0 (-1) (by norm_num)).mat := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [plus, detectorMat, Matrix.one_apply]
  rw [heq]
  exact ⟨(detector 0 1 _).psd, (detector 0 (-1) _).psd⟩

private theorem bias (M : Op) :
    read (detector v d h) 1 M - read (detector v d h) Z M =
    d * ((M 0 1).re + (M 1 0).re) := by
  simp only [read, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
    Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp [detectorMat, Z]
  ring

theorem plusBias :
    read (detector v d h) 1 plus - read (detector v d h) Z plus = d := by
  rw [bias]
  norm_num [plus, detectorMat]

/-- The X readout attains the best bias for every member of this disk.
The diagonal parameter moves the fringes' contrast independently of
the off-diagonal parameter that determines the path record. -/
theorem bestBias :
    IsGreatest {b : ℝ | ∃ M : Op, M.PosSemidef ∧
      (1 - M).PosSemidef ∧ b = |read (detector v d h) 1 M - read (detector v d h) Z M|} |d| := by
  refine ⟨⟨plus, plusEffect.1, plusEffect.2, by rw [plusBias]⟩, ?_⟩
  rintro b ⟨M, hM, hN, rfl⟩
  let ref := detector 0 1 (by norm_num)
  have hb := duality ref 1 Z (by simp) zUnitary M hM hN
  have hle : |read ref 1 M - read ref Z M| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ‖coherence ref 1 Z‖]
  have hscale : read (detector v d h) 1 M - read (detector v d h) Z M =
      d * (read ref 1 M - read ref Z M) := by
    simp only [ref, bias, one_mul]
  rw [hscale, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hle

/-- Even the whole screen response to arbitrary input amplitudes fails
to determine whether the marker permits perfect path identification. -/
theorem recordSplit :
    Dao.Core.Kernel.Observation.FiberSplit
      (fun ρ : DensityState (Fin 2) => intensity ρ 1 Z)
      (fun ρ => ∃ M : Op, M.PosSemidef ∧ (1 - M).PosSemidef ∧
        |read ρ 1 M - read ρ Z M| = 1) := by
  refine ⟨detector 0 1 (by norm_num), detector 0 0 (by norm_num), ?_, ?_, ?_⟩
  · funext a b
    simp only [interference _ 1 Z (by simp) zUnitary, detectorCoherence]
  · exact ⟨plus, plusEffect.1, plusEffect.2, by rw [plusBias, abs_one]⟩
  · rintro ⟨M, hM, hN, h1⟩
    have h := (bestBias 0 0 (by norm_num)).2 ⟨M, hM, hN, h1.symm⟩
    norm_num at h

end Dao.Analysis.Quantum.PathDuality
