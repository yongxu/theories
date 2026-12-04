import QuantumOperatorLayer
import OperationalSpace.Models.QuantumL3
import Becoming.Kernel.Modal
import CausalFlowPhysics.DecoherenceAndClassicality
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Operator, Fourier and entropic uncertainty

Dimensionless information trade-offs for finite quantum states and finite signals.
The numerical action scale is an independent parameter.
-/

namespace InevitableLaws

open scoped Matrix BigOperators ComplexConjugate
open QuantumOperatorLayer

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

def expVal (ρ : DensityState n) (A : Matrix n n ℂ) : ℝ := (ρ.mat * A).trace.re

def centeredOp (ρ : DensityState n) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  A - (expVal ρ A : ℂ) • 1

def obsVar (ρ : DensityState n) (A : Matrix n n ℂ) : ℝ :=
  (ρ.mat * (centeredOp ρ A * centeredOp ρ A)).trace.re

def obsCov (ρ : DensityState n) (A B : Matrix n n ℂ) : ℝ :=
  (1 / 2 : ℝ) *
    (ρ.mat * (centeredOp ρ A * centeredOp ρ B + centeredOp ρ B * centeredOp ρ A)).trace.re

def obsCommExp (ρ : DensityState n) (A B : Matrix n n ℂ) : ℝ :=
  (ρ.mat * (A * B - B * A)).trace.im

theorem centeredOp_isHermitian (ρ : DensityState n) {A : Matrix n n ℂ}
    (hA : IsHermitian A) : IsHermitian (centeredOp ρ A) :=
  QuantumOperatorLayer.centeredOp_isHermitian ρ hA

theorem centeredOp_comm (ρ : DensityState n) (A B : Matrix n n ℂ) :
    centeredOp ρ A * centeredOp ρ B - centeredOp ρ B * centeredOp ρ A = A * B - B * A :=
  QuantumOperatorLayer.comm_centeredOp ρ A B

theorem obsVar_nonneg (ρ : DensityState n) {A : Matrix n n ℂ}
    (hA : IsHermitian A) : 0 ≤ obsVar ρ A :=
  QuantumOperatorLayer.obsVar_nonneg ρ hA

omit [DecidableEq n] in
/-- The Frobenius inner product, written as a trace. -/
theorem trace_inner_flat (X Y : Matrix n n ℂ) :
    inner ℂ (WithLp.toLp 2 (fun ij : n × n => X ij.1 ij.2))
      (WithLp.toLp 2 (fun ij : n × n => Y ij.1 ij.2)) = (Xᴴ * Y).trace := by
  simp only [PiLp.inner_apply, RCLike.inner_apply,
    Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  congr 1
  funext i
  apply Finset.sum_congr rfl
  intro j hj
  exact mul_comm _ _

omit [DecidableEq n] in
theorem frobenius_cauchy_schwarz (X Y : Matrix n n ℂ) :
    ‖(Xᴴ * Y).trace‖ ^ 2 ≤ (Xᴴ * X).trace.re * (Yᴴ * Y).trace.re := by
  let x := WithLp.toLp 2 (fun ij : n × n => X ij.1 ij.2)
  let y := WithLp.toLp 2 (fun ij : n × n => Y ij.1 ij.2)
  have h := norm_inner_le_norm (𝕜 := ℂ) x y
  have hs := pow_le_pow_left₀ (norm_nonneg (inner ℂ x y)) h 2
  rw [mul_pow, norm_sq_eq_re_inner (𝕜 := ℂ) x, norm_sq_eq_re_inner (𝕜 := ℂ) y] at hs
  simpa only [x, y, trace_inner_flat, RCLike.re_to_complex] using hs

theorem trace_density_reverse (ρ : DensityState n) {A B : Matrix n n ℂ}
    (hA : IsHermitian A) (hB : IsHermitian B) :
    (ρ.mat * (B * A)).trace = star (ρ.mat * (A * B)).trace := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hA.eq, hB.eq, ρ.isHermitian.eq, Matrix.trace_mul_comm]

theorem obsCommExp_real_zero (ρ : DensityState n) {A B : Matrix n n ℂ}
    (hA : IsHermitian A) (hB : IsHermitian B) :
    (ρ.mat * (A * B - B * A)).trace.re = 0 := by
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, trace_density_reverse ρ hA hB]
  simp

theorem obsCommExp_norm (ρ : DensityState n) {A B : Matrix n n ℂ}
    (hA : IsHermitian A) (hB : IsHermitian B) :
    ‖(ρ.mat * (A * B - B * A)).trace‖ = |obsCommExp ρ A B| := by
  exact (Complex.abs_im_eq_norm.mpr (obsCommExp_real_zero ρ hA hB)).symm

theorem centered_trace_re_im (ρ : DensityState n) {A B : Matrix n n ℂ}
    (hA : IsHermitian A) (hB : IsHermitian B) :
    (ρ.mat * (centeredOp ρ A * centeredOp ρ B)).trace.re = obsCov ρ A B ∧
    (ρ.mat * (centeredOp ρ A * centeredOp ρ B)).trace.im = (1 / 2 : ℝ) * obsCommExp ρ A B := by
  have hr := trace_density_reverse ρ (centeredOp_isHermitian ρ hA)
    (centeredOp_isHermitian ρ hB)
  constructor
  · unfold obsCov
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, hr]
    simp only [Complex.star_def, Complex.conj_re]
    ring
  · unfold obsCommExp
    rw [← centeredOp_comm ρ A B, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_im, hr]
    simp only [Complex.star_def, Complex.conj_im]
    ring

omit [DecidableEq n] in
theorem density_gram_trace (L : Matrix n n ℂ) {A B : Matrix n n ℂ}
    (hA : IsHermitian A) :
    ((A * L)ᴴ * (B * L)).trace = (L * Lᴴ * (A * B)).trace := by
  rw [Matrix.conjTranspose_mul, hA.eq]
  calc
    (Lᴴ * A * (B * L)).trace = (Lᴴ * (A * B) * L).trace := by
      simp only [Matrix.mul_assoc]
    _ = (L * Lᴴ * (A * B)).trace := Matrix.trace_mul_cycle _ _ _

theorem schrodinger_robertson_uncertainty (ρ : DensityState n) {A B : Matrix n n ℂ}
    (hA : IsHermitian A) (hB : IsHermitian B) :
    obsCov ρ A B ^ 2 + (1 / 4 : ℝ) * obsCommExp ρ A B ^ 2 ≤ obsVar ρ A * obsVar ρ B := by
  obtain ⟨L, hL⟩ := ρ.psd.exists_gram
  have hcA := centeredOp_isHermitian ρ hA
  have hcB := centeredOp_isHermitian ρ hB
  have h := frobenius_cauchy_schwarz (centeredOp ρ A * L) (centeredOp ρ B * L)
  rw [density_gram_trace L hcA, density_gram_trace L hcA,
    density_gram_trace L hcB, ← hL] at h
  have hz := centered_trace_re_im ρ hA hB
  rw [Complex.sq_norm, Complex.normSq_apply, hz.1, hz.2] at h
  dsimp [obsVar]
  nlinarith

theorem schrodinger_robertson_uncertainty_norm (ρ : DensityState n)
    {A B : Matrix n n ℂ} (hA : IsHermitian A) (hB : IsHermitian B) :
    obsCov ρ A B ^ 2 + (1 / 4 : ℝ) * ‖(ρ.mat * (A * B - B * A)).trace‖ ^ 2 ≤
      obsVar ρ A * obsVar ρ B := by
  rw [obsCommExp_norm ρ hA hB, sq_abs]
  exact schrodinger_robertson_uncertainty ρ hA hB

theorem heisenberg_robertson_uncertainty (ρ : DensityState n)
    {A B : Matrix n n ℂ} (hA : IsHermitian A) (hB : IsHermitian B) :
    (1 / 2 : ℝ) * ‖(ρ.mat * (A * B - B * A)).trace‖ ≤
      Real.sqrt (obsVar ρ A) * Real.sqrt (obsVar ρ B) := by
  have h := schrodinger_robertson_uncertainty_norm ρ hA hB
  have ha := Real.sq_sqrt (obsVar_nonneg ρ hA)
  have hb := Real.sq_sqrt (obsVar_nonneg ρ hB)
  have hab : (Real.sqrt (obsVar ρ A) * Real.sqrt (obsVar ρ B)) ^ 2 =
      obsVar ρ A * obsVar ρ B := by rw [mul_pow, ha, hb]
  nlinarith [sq_nonneg (obsCov ρ A B), norm_nonneg (ρ.mat * (A * B - B * A)).trace,
    mul_nonneg (Real.sqrt_nonneg (obsVar ρ A)) (Real.sqrt_nonneg (obsVar ρ B))]


theorem pauli_xy_uncertainty_saturated :
    obsVar ket0State pauliX = 1 ∧ obsVar ket0State pauliY = 1 ∧
      ‖(ket0State.mat * (pauliX * pauliY - pauliY * pauliX)).trace‖ = 2 := by
  have hx : expVal ket0State pauliX = 0 := by
    norm_num [expVal, ket0State_mat_eq, projZ0, pauliX, Matrix.trace, Fin.sum_univ_two]
  have hy : expVal ket0State pauliY = 0 := by
    norm_num [expVal, ket0State_mat_eq, projZ0, pauliY, Matrix.trace, Fin.sum_univ_two]
  have hz : (ket0State.mat * pauliZ).trace = 1 := by
    norm_num [ket0State_mat_eq, projZ0, pauliZ, Matrix.trace, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_⟩
  · simp [obsVar, centeredOp, hx, pauliX_sq, ket0State.trace_one]
  · simp [obsVar, centeredOp, hy, pauliY_sq, ket0State.trace_one]
  · change ‖(ket0State.mat * comm pauliX pauliY).trace‖ = 2
    rw [comm_pauliX_pauliY, Matrix.mul_smul, Matrix.trace_smul, hz]
    norm_num [norm_mul]

theorem commuting_observables_zero_bound (ρ : DensityState n) (A B : Matrix n n ℂ)
    (hAB : A * B = B * A) : obsCommExp ρ A B = 0 := by
  simp [obsCommExp, hAB]

theorem commuting_eigenstate_zero_variances :
    obsVar ket0State pauliZ = 0 ∧ obsVar ket0State 1 = 0 := by
  have hz : expVal ket0State pauliZ = 1 := by
    norm_num [expVal, ket0State_mat_eq, projZ0, pauliZ, Matrix.trace, Fin.sum_univ_two]
  constructor
  · have h0 : ket0State.mat * (pauliZ - 1) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [ket0State_mat_eq, projZ0, pauliZ, Matrix.mul_apply,
          Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_two]
    simp only [obsVar, centeredOp, hz, Complex.ofReal_one, one_smul,
      ← Matrix.mul_assoc, h0, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
  · simp [obsVar, centeredOp, expVal, ket0State.trace_one]


omit [DecidableEq n] in
theorem commutator_antiHermitian {A B : Matrix n n ℂ}
    (hA : IsHermitian A) (hB : IsHermitian B) :
    (A * B - B * A)ᴴ = -(A * B - B * A) := by
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hA.eq, hB.eq]
  abel

/-! ## Finite Fourier support uncertainty -/



theorem stdAddChar_conj {N : ℕ} [NeZero N] (j : ZMod N) :
    conj (ZMod.stdAddChar j) = ZMod.stdAddChar (-j) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj]

theorem zmod_dft_parseval {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    ∑ k, ‖ZMod.dft f k‖ ^ 2 = (N : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
  have hc (k : ZMod N) : conj (ZMod.dft f k) =
      ∑ x, ZMod.stdAddChar (x * k) * conj (f x) := by
    simp only [ZMod.dft_apply, smul_eq_mul, map_sum, map_mul,
      stdAddChar_conj, neg_neg]
  have hi (x : ZMod N) :
      ∑ k, ZMod.stdAddChar (x * k) * ZMod.dft f k = (N : ℂ) * f x := by
    have h := congrFun (ZMod.dft_dft f) (-x)
    change (∑ k, ZMod.stdAddChar (-(k * -x)) * ZMod.dft f k) =
      (N : ℂ) * f (- -x) at h
    simpa only [mul_neg, neg_neg, mul_comm] using h
  have he : (∑ k, conj (ZMod.dft f k) * ZMod.dft f k) =
      (N : ℂ) * ∑ x, conj (f x) * f x := by
    simp_rw [hc, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ x, conj (f x) * (∑ k, ZMod.stdAddChar (x * k) * ZMod.dft f k) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ = _ := by
        simp_rw [hi]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        ring
  simp_rw [← Complex.normSq_eq_conj_mul_self] at he
  have hr := congrArg Complex.re he
  simpa only [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    Complex.ofReal_re, zero_mul, sub_zero, Complex.normSq_eq_norm_sq] using hr

noncomputable def dft (N : ℕ) (f : Fin N → ℂ) (k : Fin N) : ℂ :=
  ((1 / Real.sqrt N : ℝ) : ℂ) * ∑ x : Fin N,
    Complex.exp (-2 * Real.pi * Complex.I * (x.val : ℂ) * (k.val : ℂ) / (N : ℂ)) * f x

theorem dft_succ_eq (n : ℕ) (f : Fin (n + 1) → ℂ) (k : Fin (n + 1)) :
    dft (n + 1) f k = ((1 / Real.sqrt (n + 1) : ℝ) : ℂ) *
      ZMod.dft (N := n + 1) f k := by
  unfold dft
  rw [ZMod.dft_apply]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  rw [smul_eq_mul]
  congr 1
  have h := ZMod.stdAddChar_coe (N := n + 1) (-((x.val : ℤ) * (k.val : ℤ)))
  simp only [Int.cast_neg, Int.cast_mul, Int.cast_natCast] at h
  have hx' : (x.val : ZMod (n + 1)) = x := ZMod.natCast_zmod_val (n := n + 1) x
  have hk' : (k.val : ZMod (n + 1)) = k := ZMod.natCast_zmod_val (n := n + 1) k
  rw [hx', hk'] at h
  rw [h]
  congr 1
  push_cast
  ring

theorem dft_parseval (N : ℕ) (hN : 0 < N) (f : Fin N → ℂ) :
    ∑ k : Fin N, ‖dft N f k‖ ^ 2 = ∑ x : Fin N, ‖f x‖ ^ 2 := by
  cases N with
  | zero => omega
  | succ n =>
    have hn : (0 : ℝ) < n + 1 := by positivity
    simp_rw [dft_succ_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt (n + 1)), mul_pow]
    rw [← Finset.mul_sum]
    have hp : (∑ k : Fin (n + 1), ‖ZMod.dft (N := n + 1) f k‖ ^ 2) =
        ((n + 1 : ℕ) : ℝ) * ∑ x : Fin (n + 1), ‖f x‖ ^ 2 :=
      zmod_dft_parseval (N := n + 1) f
    rw [hp]
    push_cast
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hn)]
    field_simp [ne_of_gt hn]

noncomputable def finSupport {N : ℕ} (f : Fin N → ℂ) : Finset (Fin N) :=
  by
    classical
    exact Finset.univ.filter fun x => f x ≠ 0

theorem sum_support_norm_sq {N : ℕ} (f : Fin N → ℂ) :
    ∑ x ∈ finSupport f, ‖f x‖ ^ 2 = ∑ x : Fin N, ‖f x‖ ^ 2 := by
  classical
  apply Finset.sum_subset (Finset.filter_subset _ _) 
  intro x hx hx'
  have hf : f x = 0 := by simpa [finSupport] using hx'
  simp [hf]

theorem dft_pointwise_bound (N : ℕ) (hN : 0 < N) (f : Fin N → ℂ) (k : Fin N) :
    ‖dft N f k‖ ^ 2 ≤ ((finSupport f).card : ℝ) / N * ∑ x : Fin N, ‖f x‖ ^ 2 := by
  classical
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have he (x : Fin N) :
      ‖Complex.exp (-2 * Real.pi * Complex.I * (x.val : ℂ) * (k.val : ℂ) / (N : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  have hs : (∑ x : Fin N,
      Complex.exp (-2 * Real.pi * Complex.I * (x.val : ℂ) * (k.val : ℂ) / (N : ℂ)) * f x) =
      ∑ x ∈ finSupport f,
      Complex.exp (-2 * Real.pi * Complex.I * (x.val : ℂ) * (k.val : ℂ) / (N : ℂ)) * f x := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx hx'
    have hf : f x = 0 := by simpa [finSupport] using hx'
    simp [hf]
  have hb := norm_sum_le (finSupport f) (fun x =>
    Complex.exp (-2 * Real.pi * Complex.I * (x.val : ℂ) * (k.val : ℂ) / (N : ℂ)) * f x)
  simp_rw [norm_mul, he, one_mul] at hb
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (finSupport f) (fun _ => (1 : ℝ))
    (fun x => ‖f x‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hc
  rw [sum_support_norm_sq] at hc
  have hd : ‖dft N f k‖ ≤ (1 / Real.sqrt N) * ∑ x ∈ finSupport f, ‖f x‖ := by
    unfold dft
    rw [hs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have hd2 := mul_self_le_mul_self (norm_nonneg _) hd
  have hh : (1 / Real.sqrt N) ^ 2 = 1 / (N : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hn)]
  have hh' := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 1 / N)
  rw [← sq, ← sq, mul_pow, hh] at hd2
  calc
    ‖dft N f k‖ ^ 2 ≤ (1 / (N : ℝ)) * (∑ x ∈ finSupport f, ‖f x‖) ^ 2 := hd2
    _ ≤ (1 / (N : ℝ)) * ((finSupport f).card * ∑ x : Fin N, ‖f x‖ ^ 2) := hh'
    _ = _ := by ring

theorem donoho_stark_fourier_uncertainty (N : ℕ) (hN : 0 < N)
    (f : Fin N → ℂ) (hf : ∃ x, f x ≠ 0) :
    (N : ℝ) ≤ (finSupport f).card * (finSupport (dft N f)).card := by
  classical
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have he : 0 < ∑ x : Fin N, ‖f x‖ ^ 2 := by
    obtain ⟨x, hx⟩ := hf
    exact Finset.sum_pos' (fun y _ => sq_nonneg _) ⟨x, Finset.mem_univ x,
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)⟩
  have hs := Finset.sum_le_sum (s := finSupport (dft N f))
    (fun k _ => dft_pointwise_bound N hN f k)
  rw [sum_support_norm_sq, dft_parseval N hN f] at hs
  simp only [Finset.sum_const, nsmul_eq_mul] at hs
  have hs' : (1 : ℝ) ≤ (finSupport (dft N f)).card * ((finSupport f).card / N) := by
    apply (mul_le_mul_iff_left₀ he).mp
    nlinarith [hs]
  have hs'' : (1 : ℝ) ≤ ((finSupport f).card * (finSupport (dft N f)).card : ℝ) / N := by
    calc
      (1 : ℝ) ≤ (finSupport (dft N f)).card * ((finSupport f).card / N) := hs'
      _ = ((finSupport f).card * (finSupport (dft N f)).card : ℝ) / N := by ring
  simpa only [one_mul] using (le_div_iff₀ hn).mp hs''

theorem donoho_stark_fourier_uncertainty_nat (N : ℕ) (hN : 0 < N)
    (f : Fin N → ℂ) (hf : ∃ x, f x ≠ 0) :
    N ≤ (finSupport f).card * (finSupport (dft N f)).card := by
  exact_mod_cast donoho_stark_fourier_uncertainty N hN f hf

noncomputable def deltaZero (N : ℕ) (f : Fin N) : ℂ := if f.val = 0 then 1 else 0

theorem dft_delta_saturates (N : ℕ) (hN : 0 < N) :
    (finSupport (deltaZero N)).card = 1 ∧
      (finSupport (dft N (deltaZero N))).card = N := by
  classical
  let z : Fin N := ⟨0, hN⟩
  have hd : finSupport (deltaZero N) = {z} := by
    ext x
    simp only [finSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, deltaZero]
    split_ifs with hx
    · simp only [ne_eq, one_ne_zero, not_false_eq_true, true_iff]
      exact Fin.ext hx
    · simp only [ne_eq, not_true_eq_false, false_iff]
      intro h
      exact hx (congrArg Fin.val h)
  have hv (k : Fin N) : dft N (deltaZero N) k = ((1 / Real.sqrt N : ℝ) : ℂ) := by
    unfold dft
    have hz : (∑ x : Fin N,
        Complex.exp (-2 * Real.pi * Complex.I * (x.val : ℂ) * (k.val : ℂ) / (N : ℂ)) *
          deltaZero N x) = 1 := by
      rw [Finset.sum_eq_single z]
      · simp [deltaZero, z]
      · intro x hx hxz
        have hx' : x.val ≠ 0 := fun h => hxz (Fin.ext h)
        simp [deltaZero, hx']
      · intro h
        exact (h (Finset.mem_univ z)).elim
    rw [hz, mul_one]
  have hs : finSupport (dft N (deltaZero N)) = Finset.univ := by
    ext k
    simp only [finSupport, Finset.mem_filter, Finset.mem_univ, true_and, hv,
      Complex.ofReal_ne_zero, iff_true]
    exact one_div_ne_zero (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hN))
  rw [hd, hs]
  simp


/-! ## Binary entropy and the Bloch ball -/
open Set
noncomputable def binEnt (p : ℝ) : ℝ := -(p * Real.log p + (1-p)*Real.log (1-p))
theorem binEnt_eq (p : ℝ) : binEnt p = Real.binEntropy p := by
  simp only [binEnt, Real.binEntropy, Real.log_inv]; ring
noncomputable def entGap (u : ℝ) : ℝ := Real.binEntropy ((1+u)/2) - (1-u^2)*Real.log 2
noncomputable def entGapDeriv (u : ℝ) : ℝ :=
  (Real.log (1-u) - Real.log (1+u))/2 + 2*u*Real.log 2

theorem entGap_hasDerivAt {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt entGap (entGapDeriv u) u := by
  have hp0 : (1+u)/2 ≠ 0 := by linarith [hu.1]
  have hp1 : (1+u)/2 ≠ 1 := by linarith [hu.2]
  have h := ((Real.hasDerivAt_binEntropy hp0 hp1).comp u
    (((hasDerivAt_id u).const_add 1).div_const 2)).sub
    ((((hasDerivAt_id u).pow 2).const_sub 1).mul_const (Real.log 2))
  convert h using 1
  dsimp [entGapDeriv]
  have hminus : 1-(1+u)/2 = (1-u)/2 := by ring
  rw [hminus, Real.log_div (by linarith [hu.2]) (by norm_num),
    Real.log_div (by linarith [hu.1]) (by norm_num)]
  ring

theorem entGapDeriv_hasDerivAt {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt entGapDeriv (2*Real.log 2 - 1/(1-u^2)) u := by
  have hm : 1-u ≠ 0 := by linarith [hu.2]
  have hp : 1+u ≠ 0 := by linarith [hu.1]
  have hs : 1-u^2 ≠ 0 := by nlinarith [mul_pos (show 0 < 1-u by linarith [hu.2]) (show 0 < 1+u by linarith [hu.1])]
  have h := (((((hasDerivAt_id u).const_sub 1).log hm).sub
    (((hasDerivAt_id u).const_add 1).log hp)).div_const 2).add
    (((hasDerivAt_id u).const_mul 2).mul_const (Real.log 2))
  convert h using 1
  simp only [id_eq]
  field_simp [hm, hp, hs]
  ring

theorem entGapDeriv_concave : ConcaveOn ℝ (Ico (0 : ℝ) 1) entGapDeriv := by
  have hd : ∀ x ∈ Ico (0 : ℝ) 1,
      HasDerivAt entGapDeriv (2*Real.log 2 - 1/(1-x^2)) x := by
    intro x hx
    exact entGapDeriv_hasDerivAt ⟨by linarith [hx.1], hx.2⟩
  apply AntitoneOn.concaveOn_of_deriv (convex_Ico 0 1)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    have hx' : x ∈ Ico (0 : ℝ) 1 := interior_subset hx
    have hy' : y ∈ Ico (0 : ℝ) 1 := interior_subset hy
    rw [(hd x hx').deriv, (hd y hy').deriv]
    have hpos : 0 < 1-y^2 := by
      nlinarith [mul_pos (sub_pos.mpr hy'.2) (show 0 < 1+y by linarith [hy'.1])]
    have hle : 1-y^2 ≤ 1-x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hx'.1 hy'.1)]
    have hinv := one_div_le_one_div_of_le hpos hle
    linarith

theorem entGap_nonneg {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : 0 ≤ entGap u := by
  have h0 : entGap 0 = 0 := by
    have hhalf : Real.binEntropy (1 / 2) = Real.log 2 := by
      simpa only [one_div] using Real.binEntropy_two_inv
    norm_num [entGap, hhalf]
  have h1 : entGap 1 = 0 := by norm_num [entGap]
  rcases eq_or_lt_of_le hu.1 with he | hu0
  · simpa [← he] using h0.ge
  rcases eq_or_lt_of_le hu.2 with he | hu1
  · simpa [he] using h1.ge
  have hc : Continuous entGap := by unfold entGap; fun_prop
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt entGap (entGapDeriv x) x := by
    intro x hx
    exact entGap_hasDerivAt ⟨by linarith [hx.1], hx.2⟩
  by_contra! hneg
  obtain ⟨a, ha, hda⟩ := exists_hasDerivAt_eq_slope entGap entGapDeriv hu0
    hc.continuousOn (fun x hx => hd x ⟨hx.1, lt_trans hx.2 hu1⟩)
  obtain ⟨b, hb, hdb⟩ := exists_hasDerivAt_eq_slope entGap entGapDeriv hu1
    hc.continuousOn (fun x hx => hd x ⟨lt_trans hu0 hx.1, hx.2⟩)
  have hdaneg : entGapDeriv a < 0 := by
    rw [hda, h0, sub_zero, sub_zero]
    exact div_neg_of_neg_of_pos hneg hu0
  have hdbpos : 0 < entGapDeriv b := by
    rw [hdb, h1, zero_sub]
    exact div_pos (neg_pos.mpr hneg) (sub_pos.mpr hu1)
  have hb0 : 0 < b := lt_trans hu0 hb.1
  have hab : a < b := lt_trans ha.2 hb.1
  have hw0 : 0 ≤ 1-a/b := by
    have := (div_lt_one hb0).mpr hab
    linarith
  have hw1 : 0 ≤ a/b := le_of_lt (div_pos ha.1 hb0)
  have hsum : (1-a/b) + a/b = 1 := by ring
  have hconc := entGapDeriv_concave.2 (show (0 : ℝ) ∈ Ico 0 1 by norm_num)
    (show b ∈ Ico (0 : ℝ) 1 from ⟨hb0.le, hb.2⟩) hw0 hw1 hsum
  have hpoint : (1-a/b)*(0 : ℝ)+(a/b)*b = a := by field_simp; ring
  have hz : entGapDeriv 0 = 0 := by simp [entGapDeriv]
  simp only [smul_eq_mul] at hconc
  rw [hpoint, hz, mul_zero, zero_add] at hconc
  have hp := mul_pos (div_pos ha.1 hb0) hdbpos
  linarith

theorem binEnt_ge_quad_log2 (u : ℝ) (hu : |u| ≤ 1) :
    (1-u^2)*Real.log 2 ≤ binEnt ((1+u)/2) := by
  rw [binEnt_eq]
  apply sub_nonneg.mp
  change 0 ≤ entGap u
  obtain ⟨hl, hr⟩ := abs_le.mp hu
  by_cases hpos : 0 ≤ u
  · exact entGap_nonneg ⟨hpos, hr⟩
  · have h := entGap_nonneg (u := -u) ⟨by linarith, by linarith⟩
    have he : entGap (-u) = entGap u := by
      unfold entGap
      rw [show (1 + -u)/2 = 1-(1+u)/2 by ring, Real.binEntropy_one_sub]
      ring
    rwa [he] at h

open scoped Matrix BigOperators
open QuantumOperatorLayer

theorem qubit_offdiag_norm_sq_le (ρ : DensityState (Fin 2)) :
    ‖ρ.mat 0 1‖ ^ 2 ≤ (ρ.mat 0 0).re * (ρ.mat 1 1).re := by
  have hs := ρ.psd.1.apply_conj 0 1
  let q : ℝ := (ρ.mat 0 1).re ^ 2 + (ρ.mat 0 1).im ^ 2
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq : ∀ t : ℝ, 0 ≤ (ρ.mat 0 0).re * (t * t) +
      (2 * q) * t + (ρ.mat 1 1).re * q := by
    intro t
    have h := ρ.psd.2 ![(t : ℂ), star (ρ.mat 0 1)]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Complex.mul_re,
      Complex.mul_im, hs, q] at h ⊢
    convert h using 1
    ring
  have hd := discrim_le_zero hq
  simp only [discrim] at hd
  have hprod := mul_nonneg (ρ.psd.diag_nonneg 0) (ρ.psd.diag_nonneg 1)
  have hle : q ≤ (ρ.mat 0 0).re * (ρ.mat 1 1).re := by
    by_cases hzero : q = 0
    · simpa [hzero] using hprod
    · have hpos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hzero)
      by_contra h
      have hgap : 0 < q - (ρ.mat 0 0).re * (ρ.mat 1 1).re :=
        sub_pos.mpr (lt_of_not_ge h)
      have hp := mul_pos hpos hgap
      nlinarith
  rw [Complex.sq_norm, Complex.normSq_apply]
  simpa only [q, pow_two] using hle

theorem qubit_bloch_ball (ρ : DensityState (Fin 2)) :
    (2 * (projZ0 * ρ.mat).trace.re - 1) ^ 2 +
      (2 * (projXPlus * ρ.mat).trace.re - 1) ^ 2 ≤ 1 := by
  have hs := congrArg Complex.re (ρ.psd.1.apply_conj 0 1)
  simp only [Complex.star_def, Complex.conj_re] at hs
  have ht := congrArg Complex.re ρ.trace_one
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Complex.add_re,
    Complex.one_re] at ht
  have ht' : (ρ.mat 1 1).re = 1 - (ρ.mat 0 0).re := by linarith
  have hd := qubit_offdiag_norm_sq_le ρ
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hd
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num [projZ0, projXPlus, Complex.mul_re, hs]
  rw [ht'] at hd ⊢
  nlinarith [sq_nonneg (ρ.mat 0 1).im]

theorem ket0_measurement_probabilities :
    (projZ0 * ket0State.mat).trace.re = 1 ∧
    (projXPlus * ket0State.mat).trace.re = (1 / 2 : ℝ) := by
  rw [ket0State_mat_eq]
  norm_num [projZ0, projXPlus, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.mul_re]

theorem plus_measurement_probabilities :
    (projZ0 * plusState.mat).trace.re = (1 / 2 : ℝ) ∧
    (projXPlus * plusState.mat).trace.re = 1 := by
  rw [plusState_mat_eq]
  norm_num [projZ0, projXPlus, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.mul_re]


theorem binEnt_zero : binEnt 0 = 0 := by simp [binEnt]

theorem binEnt_one : binEnt 1 = 0 := by simp [binEnt]

theorem binEnt_half : binEnt (1 / 2) = Real.log 2 := by
  rw [binEnt_eq]
  simpa only [one_div] using Real.binEntropy_two_inv

theorem maassen_uffink_qubit_entropic_uncertainty (ρ : DensityState (Fin 2)) :
    Real.log 2 ≤ binEnt (projZ0 * ρ.mat).trace.re + binEnt (projXPlus * ρ.mat).trace.re := by
  let z := 2 * (projZ0 * ρ.mat).trace.re - 1
  let x := 2 * (projXPlus * ρ.mat).trace.re - 1
  have hball : z ^ 2 + x ^ 2 ≤ 1 := qubit_bloch_ball ρ
  have hz : |z| ≤ 1 :=
    (sq_le_one_iff_abs_le_one z).mp (by nlinarith [sq_nonneg x])
  have hx : |x| ≤ 1 :=
    (sq_le_one_iff_abs_le_one x).mp (by nlinarith [sq_nonneg z])
  have hZ := binEnt_ge_quad_log2 z hz
  have hX := binEnt_ge_quad_log2 x hx
  have ez : (1 + z) / 2 = (projZ0 * ρ.mat).trace.re := by dsimp [z]; ring
  have ex : (1 + x) / 2 = (projXPlus * ρ.mat).trace.re := by dsimp [x]; ring
  rw [ez] at hZ
  rw [ex] at hX
  have hlog : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  nlinarith [mul_nonneg (sub_nonneg.mpr hball) hlog]

/-- Upstream names the plus eigenstate `plusState`. -/
abbrev ketPlusState := plusState

theorem maassen_uffink_ket0_saturated :
    binEnt (projZ0 * ket0State.mat).trace.re +
      binEnt (projXPlus * ket0State.mat).trace.re = Real.log 2 := by
  rw [ket0_measurement_probabilities.1, ket0_measurement_probabilities.2,
    binEnt_one, binEnt_half, zero_add]

theorem maassen_uffink_ketPlus_saturated :
    binEnt (projZ0 * ketPlusState.mat).trace.re +
      binEnt (projXPlus * ketPlusState.mat).trace.re = Real.log 2 := by
  rw [plus_measurement_probabilities.1, plus_measurement_probabilities.2,
    binEnt_one, binEnt_half, add_zero]

/-- The same entropy bound expressed through the operational effect interface. -/
theorem maassen_uffink_operational (ρ : DensityState (Fin 2)) :
    Real.log 2 ≤
      binEnt (OperationalSpace.Models.QuantumL3.projZ0Effect.eval
        (OperationalSpace.Models.QuantumL3.densityToState ρ)) +
      binEnt (OperationalSpace.Models.QuantumL3.projXPlusEffect.eval
        (OperationalSpace.Models.QuantumL3.densityToState ρ)) := by
  exact maassen_uffink_qubit_entropic_uncertainty ρ

/-- Pointer decoherence preserves the Shannon entropy of the pointer measurement. -/
theorem pointer_decoherence_z_entropy {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i))
    (ω : DensityState e) (ρ : DensityState (Fin 2)) :
    binEnt (projZ0 *
      (CausalFlowPhysics.stinespringLocalChannel (CausalFlowPhysics.pointerControlledUnitary V)
        (CausalFlowPhysics.pointerControlledUnitary_isUnitary V hV).1 ω).apply ρ.mat).trace.re =
      binEnt (projZ0 * ρ.mat).trace.re := by
  have h := CausalFlowPhysics.pointer_decoherence_diag_preserved V hV ω ρ.mat 0
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
  simpa [projZ0] using congrArg (fun z : ℂ => binEnt z.re) h

/-! ## The dimensionless laws leave the action scale undetermined -/

def DimensionlessUncertaintyLaw (ρ : DensityState (Fin 2)) (_ : ℝ) : Prop :=
  (∀ A B : Matrix (Fin 2) (Fin 2) ℂ, IsHermitian A → IsHermitian B →
    obsCov ρ A B ^ 2 + (1 / 4 : ℝ) * obsCommExp ρ A B ^ 2 ≤ obsVar ρ A * obsVar ρ B) ∧
  (∀ (N : ℕ), 0 < N → ∀ f : Fin N → ℂ, (∃ x, f x ≠ 0) →
    N ≤ (finSupport f).card * (finSupport (dft N f)).card) ∧
  Real.log 2 ≤ binEnt (projZ0 * ρ.mat).trace.re + binEnt (projXPlus * ρ.mat).trace.re

theorem dimensionless_uncertainty_law (ρ : DensityState (Fin 2)) (hbar : ℝ) :
    DimensionlessUncertaintyLaw ρ hbar :=
  ⟨fun _ _ hA hB => schrodinger_robertson_uncertainty ρ hA hB,
    fun N hN f hf => donoho_stark_fourier_uncertainty_nat N hN f hf,
    maassen_uffink_qubit_entropic_uncertainty ρ⟩

theorem dimensionless_uncertainty_paramIndep :
    Becoming.Kernel.Modal.ParamIndep DimensionlessUncertaintyLaw := by
  intro ρ v w h
  exact h

/-- At fixed state the dimensionless law ignores its real scale parameter. Both the
proposed scale and its successor satisfy the same formal constraints. -/
theorem hbar_scale_firewall (target : ℝ) :
    ¬ ∀ ρ hbar, DimensionlessUncertaintyLaw ρ hbar → hbar = target := by
  apply Becoming.Kernel.Modal.ParamIndep.cannot_entail
    dimensionless_uncertainty_paramIndep (dimensionless_uncertainty_law ket0State 0)
    (v₀ := target + 1)
  linarith

end
end InevitableLaws
