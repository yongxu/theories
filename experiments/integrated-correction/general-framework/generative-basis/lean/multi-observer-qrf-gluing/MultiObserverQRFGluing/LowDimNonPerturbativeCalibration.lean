import MultiObserverQRFGluing.RelationalGluingCore
import MultiObserverQRFGluing.NonAbelianQRFHolonomy
import Becoming.Kernel.Modal
import OperationalSpace.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Low-Dimensional Non-Perturbative Calibration (`MultiObserverQRFGluing.LowDimNonPerturbativeCalibration`)

Formalizes exact low-dimensional non-perturbative quantum-gravity calibration models alongside
explicit `Becoming.Kernel.Modal.ParamIndep` non-overclaim boundaries:

1. **2+1D Chern–Simons / BTZ Calibration (`sw2_conical_holonomy_trace`, `sw2_conical_flat_limit_iff`,
   `sw2_btz_holonomy_trace_and_det`, `sw2_btz_entropy_calibration`):**
   - Exact $SU(2)$ conical-defect holonomy `su2Exp Q (π (1 - 4GM))` with trace
     `2 cos(π (1 - 4GM))` and vacuum-normalized relative holonomy `su2Exp Q (-4πGM)` with
     trace `2 cos(4πGM)`, proving the sub-extremal flat limit `M = 0 ↔ Tr(U_def) = 2`
     (`↔ Tr(U_loop) = -2`).
   - Exact $SL(2, \mathbb{R})$ hyperbolic matrix exponential `exp(t · σ_z) = cosh t · 1 + sinh t · σ_z`
     via `HasDerivAt`, yielding the BTZ horizon holonomy with `Tr = 2 cosh(2π r_+ / l)` and `det = 1`,
     strictly separating `r_+ > 0` (`Tr > 2`) from `r_+ = 0` (`Tr = 2`).
   - Finite-capacity horizon entropy `S_BTZ = π r_+ / (2 G) = (2π r_+) / (4 G)`, strictly monotone in
     `r_+` and matching the `1 / (4 G)` capacity density law.
2. **1+1D JT / Finite-`D = exp(S₀)` Spectral Form Factor (`sw2_jt_sff_ramp_plateau_floor_and_semiclassical_decay`):**
   - Ramp-plateau SFF `g(t) = min(t / (2π D), 1)` and normalized `G(t) = (1 / D) g(t)` with
     `D = exp(S₀)`: exact linear ramp for `0 ≤ t ≤ 2π D`, plateau saturation at `t ≥ 2π D`,
     non-perturbative late-time floor `g(t) ≥ 1 / D > 0` for all `t ≥ 2π` (when `S₀ ≥ 0`), and
     semiclassical decay `g(t) → 0` as `D → ∞` (or `S₀ → ∞`) at fixed `t ≥ 0`.
3. **4D Graviton Non-Entailment Lock (`sw2_lowdim_calibration_cannot_entail_4d_graviton_dynamics`):**
   - Via `Becoming.Kernel.Modal.ParamIndep`, exact 2+1D topological CS/BTZ and 1+1D JT
     calibration laws never entail 4D propagating spin-2 graviton dynamics.

**Explicit Scope & Limitations (`Not proved`):**
- Does not establish 4D propagating graviton renormalization, 4D black-hole evaporation unitarity,
  or continuum 4D quantum gravity (`sw2_lowdim_calibration_cannot_entail_4d_graviton_dynamics`).
-/

namespace MultiObserverQRFGluing

open Becoming.Kernel.Modal
open OperationalSpace
open QuantumOperatorLayer
open QuantumFrontierFoundations
open scoped Matrix

noncomputable section

/-! ## Section 1: 2+1D Chern–Simons Conical Defect & Hyperbolic BTZ Calibration -/

/-- Spin-1/2 $SU(2)$ conical-defect Chern–Simons loop holonomy `exp(i π (1 - 4GM) Q)` for a
traceless unit Pauli axis `Q` (`Q * Q = 1`, `Q.trace = 0`). -/
def sw2ConicalHolonomy (Q : Matrix (Fin 2) (Fin 2) ℂ) (G M : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  su2Exp Q (Real.pi * (1 - 4 * G * M))

/-- Vacuum-normalized conical-defect holonomy `exp(-i 4πGM Q)` factoring out the `2π` spinor
sign `-I = exp(i π Q)` of flat space. -/
def sw2ConicalDeficitHolonomy (Q : Matrix (Fin 2) (Fin 2) ℂ) (G M : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  su2Exp Q (-(4 * Real.pi * G * M))

/-- Exact trace and spinor-sign relation for 2+1D $SU(2)$ conical-defect holonomies. -/
theorem sw2_conical_holonomy_trace {Q : Matrix (Fin 2) (Fin 2) ℂ}
    (hQ : Q * Q = 1) (hTrQ : Q.trace = 0) (G M : ℝ) :
    (sw2ConicalHolonomy Q G M).trace = (2 * Real.cos (Real.pi * (1 - 4 * G * M)) : ℂ) ∧
    (sw2ConicalDeficitHolonomy Q G M).trace = (2 * Real.cos (4 * Real.pi * G * M) : ℂ) ∧
    sw2ConicalDeficitHolonomy Q G M = -sw2ConicalHolonomy Q G M := by
  have h1 : sw2ConicalHolonomy Q G M =
      (Real.cos (Real.pi * (1 - 4 * G * M)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (Complex.I * (Real.sin (Real.pi * (1 - 4 * G * M)) : ℂ)) • Q :=
    su2_exp_formula hQ (Real.pi * (1 - 4 * G * M))
  have h2 : sw2ConicalDeficitHolonomy Q G M =
      (Real.cos (-(4 * Real.pi * G * M)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (Complex.I * (Real.sin (-(4 * Real.pi * G * M)) : ℂ)) • Q :=
    su2_exp_formula hQ (-(4 * Real.pi * G * M))
  have hTr1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by simp [Matrix.trace_one]
  have hAngle : Real.pi * (1 - 4 * G * M) = Real.pi - 4 * Real.pi * G * M := by ring
  have hRel : sw2ConicalDeficitHolonomy Q G M = -sw2ConicalHolonomy Q G M := by
    rw [h1, h2, hAngle, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_neg, Real.sin_neg]
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_neg]
    ring
  refine ⟨?_, ?_, hRel⟩
  · rw [h1, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hTr1, hTrQ,
      smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
    push_cast; ring
  · rw [h2, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hTr1, hTrQ,
      smul_eq_mul, smul_eq_mul, mul_zero, add_zero, Real.cos_neg]
    push_cast; ring

/-- **Flat Limit Equivalence (`sw2_conical_flat_limit_iff`):**
For `0 < G` and sub-extremal defect mass `0 ≤ M` with `4 * G * M < 1`, vanishing mass `M = 0`
is equivalent to `Tr(sw2ConicalDeficitHolonomy) = 2` (and to `Tr(sw2ConicalHolonomy) = -2`). -/
theorem sw2_conical_flat_limit_iff {Q : Matrix (Fin 2) (Fin 2) ℂ}
    (hQ : Q * Q = 1) (hTrQ : Q.trace = 0) {G M : ℝ}
    (hG : 0 < G) (hM : 0 ≤ M) (hSub : 4 * G * M < 1) :
    (M = 0 ↔ (sw2ConicalDeficitHolonomy Q G M).trace = (2 : ℂ)) ∧
    (M = 0 ↔ (sw2ConicalHolonomy Q G M).trace = (-2 : ℂ)) := by
  obtain ⟨hTrLoop, hTrDef, hRel⟩ := sw2_conical_holonomy_trace hQ hTrQ G M
  have hCosIff : M = 0 ↔ Real.cos (4 * Real.pi * G * M) = 1 := by
    constructor
    · intro h0
      rw [h0, mul_zero, Real.cos_zero]
    · intro hCos
      by_contra hMNe
      have hMPos : 0 < M := lt_of_le_of_ne hM (Ne.symm hMNe)
      have hArgPos : 0 < 4 * Real.pi * G * M := by positivity
      have hArgLt : 4 * Real.pi * G * M < Real.pi := by
        nlinarith [Real.pi_pos]
      have hLt : Real.cos (4 * Real.pi * G * M) < Real.cos 0 :=
        Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
          ⟨hArgPos.le, hArgLt.le⟩ hArgPos
      rw [Real.cos_zero, hCos] at hLt
      exact lt_irrefl 1 hLt
  have hDefIff : M = 0 ↔ (sw2ConicalDeficitHolonomy Q G M).trace = (2 : ℂ) := by
    rw [hCosIff, hTrDef]
    constructor
    · intro h1; rw [h1]; norm_num
    · intro h2
      have hRe := congrArg Complex.re h2
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.re_ofNat, Complex.im_ofNat] at hRe
      linarith
  have hLoopIff : M = 0 ↔ (sw2ConicalHolonomy Q G M).trace = (-2 : ℂ) := by
    refine hDefIff.trans ?_
    rw [hRel, Matrix.trace_neg]
    constructor
    · intro h; exact neg_eq_iff_eq_neg.mp h
    · intro h; rw [h]; norm_num
  exact ⟨hDefIff, hLoopIff⟩

/-- Hyperbolic $SL(2, \mathbb{R})$ matrix exponential `exp(t · H_gen)` on `Matrix (Fin 2) (Fin 2) ℂ`. -/
def sw2SL2HypExp (H_gen : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp ((t : ℂ) • H_gen)

/-- **Hyperbolic $SL(2, \mathbb{R})$ Exponential Formula via `HasDerivAt` (`sw2_sl2_hyp_exp_formula`):**
For any involution `H_gen * H_gen = 1`, `exp(t · H_gen) = cosh t · 1 + sinh t · H_gen`. -/
theorem sw2_sl2_hyp_exp_formula {H_gen : Matrix (Fin 2) (Fin 2) ℂ}
    (hH : H_gen * H_gen = 1) (t : ℝ) :
    sw2SL2HypExp H_gen t =
      (Real.cosh t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Real.sinh t : ℂ) • H_gen := by
  let opH := qubitOp H_gen
  have hopH : opH * opH = 1 := by
    rw [← qubitOp_mul, hH, qubitOp_one]
  let g₁ : ℝ → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    fun u => NormedSpace.exp (u • (-opH))
  let g₂ : ℝ → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    fun u => (Real.cosh u : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
      (Real.sinh u : ℂ) • opH
  have hg₁ : ∀ u : ℝ, HasDerivAt g₁ (g₁ u * (-opH)) u := fun u =>
    hasDerivAt_exp_smul_const (-opH) u
  have hg₂ : ∀ u : ℝ, HasDerivAt g₂ (opH * g₂ u) u := by
    intro u
    have hCosh : HasDerivAt (fun x : ℝ => (Real.cosh x : ℂ)) ((Real.sinh u : ℝ) : ℂ) u := by
      have hc := (Complex.ofRealCLM.hasDerivAt (x := Real.cosh u)).scomp u (Real.hasDerivAt_cosh u)
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.real_smul,
        Complex.ofReal_one, smul_eq_mul, mul_one] using hc
    have hSinh : HasDerivAt (fun x : ℝ => (Real.sinh x : ℂ)) ((Real.cosh u : ℝ) : ℂ) u := by
      have hs := (Complex.ofRealCLM.hasDerivAt (x := Real.sinh u)).scomp u (Real.hasDerivAt_sinh u)
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.real_smul,
        Complex.ofReal_one, smul_eq_mul, mul_one] using hs
    have hSum : HasDerivAt g₂
        (((Real.sinh u : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) +
          (Real.cosh u : ℂ) • opH) u :=
      (hCosh.smul_const (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))).add
        (hSinh.smul_const opH)
    have hEqAlg :
        ((Real.sinh u : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
          (Real.cosh u : ℂ) • opH) = opH * g₂ u := by
      dsimp only [g₂]
      simp only [mul_add, mul_smul_comm, mul_one, hopH]
      rw [add_comm]
    simpa only [hEqAlg] using hSum
  have hProd : ∀ u : ℝ, HasDerivAt (fun x => g₁ x * g₂ x) 0 u := by
    intro u
    have hD := (hg₁ u).mul (hg₂ u)
    have hZero : g₁ u * (-opH) * g₂ u + g₁ u * (opH * g₂ u) = 0 := by
      simp only [mul_assoc]
      rw [← mul_add, ← add_mul, neg_add_cancel, zero_mul, mul_zero]
    simpa only [hZero] using hD
  have hDiff : Differentiable ℝ (fun x => g₁ x * g₂ x) := fun u => (hProd u).differentiableAt
  have hDerivZero : ∀ u : ℝ, deriv (fun x => g₁ x * g₂ x) u = 0 := fun u => (hProd u).deriv
  have hConst : g₁ t * g₂ t = g₁ 0 * g₂ 0 := is_const_of_deriv_eq_zero hDiff hDerivZero t 0
  have hAtZero : g₁ 0 * g₂ 0 = 1 := by
    have hg10 : g₁ 0 = 1 := by
      change NormedSpace.exp ((0 : ℝ) • (-opH)) = 1
      rw [show (0 : ℝ) • (-opH) = 0 by ext v; simp, NormedSpace.exp_zero]
    have hg20 : g₂ 0 = 1 := by
      change (Real.cosh 0 : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
        (Real.sinh 0 : ℂ) • opH = 1
      rw [Real.cosh_zero, Real.sinh_zero, Complex.ofReal_one, Complex.ofReal_zero]
      ext v; simp
    rw [hg10, hg20, one_mul]
  have hProdOne : g₁ t * g₂ t = 1 := hConst.trans hAtZero
  have hSmulNeg : (t : ℝ) • (-opH) = -((t : ℂ) • opH) := by
    ext v i; simp [Complex.real_smul]
  have hLeftInv : NormedSpace.exp ((t : ℂ) • opH) * g₁ t = 1 := by
    change NormedSpace.exp ((t : ℂ) • opH) * NormedSpace.exp ((t : ℝ) • (-opH)) = 1
    rw [hSmulNeg]
    have hMatInv : NormedSpace.exp ((t : ℂ) • H_gen) *
        NormedSpace.exp (-((t : ℂ) • H_gen)) = 1 := by
      have hC : Commute ((t : ℂ) • H_gen) (-((t : ℂ) • H_gen)) :=
        (Commute.refl ((t : ℂ) • H_gen)).neg_right
      rw [← Matrix.exp_add_of_commute _ _ hC, add_neg_cancel, NormedSpace.exp_zero]
    have hLift := congrArg qubitOp hMatInv
    have hNegH : qubitOp (-((t : ℂ) • H_gen)) = -qubitOp ((t : ℂ) • H_gen) :=
      (matrixToEuclideanCLMStarAlgEquiv 2).map_neg _
    rw [qubitOp_mul, qubitOp_one, qubitOp_exp, qubitOp_exp, hNegH, qubitOp_smul] at hLift
    exact hLift
  have hOpEq : NormedSpace.exp ((t : ℂ) • opH) = g₂ t := by
    calc NormedSpace.exp ((t : ℂ) • opH)
        = NormedSpace.exp ((t : ℂ) • opH) * (g₁ t * g₂ t) := by rw [hProdOne, mul_one]
      _ = (NormedSpace.exp ((t : ℂ) • opH) * g₁ t) * g₂ t := by rw [mul_assoc]
      _ = g₂ t := by rw [hLeftInv, one_mul]
  apply qubitOp_injective
  unfold sw2SL2HypExp
  rw [qubitOp_exp, qubitOp_smul, hOpEq]
  dsimp only [g₂]
  rw [qubitOp_add, qubitOp_smul, qubitOp_smul, qubitOp_one]

/-- Hyperbolic 2+1D BTZ horizon holonomy `exp((2π r_+ / l) σ_z) ∈ SL(2, ℝ)`. -/
def sw2BTZLoopHolonomy (r_plus l : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  sw2SL2HypExp pauliZ (2 * Real.pi * r_plus / l)

/-- **Hyperbolic BTZ Holonomy Calibration (`sw2_btz_holonomy_trace_and_det`):**
`sw2BTZLoopHolonomy r_plus l` has unit determinant, trace `2 cosh(2π r_+ / l)`, and for `0 < l`
satisfies `2 ≤ 2 cosh(2π r_+ / l)` with equality iff `r_+ = 0`. -/
theorem sw2_btz_holonomy_trace_and_det {r_plus l : ℝ} (hl : 0 < l) :
    (sw2BTZLoopHolonomy r_plus l).trace = (2 * Real.cosh (2 * Real.pi * r_plus / l) : ℂ) ∧
    (sw2BTZLoopHolonomy r_plus l).det = 1 ∧
    2 ≤ 2 * Real.cosh (2 * Real.pi * r_plus / l) ∧
    (r_plus = 0 ↔ 2 * Real.cosh (2 * Real.pi * r_plus / l) = 2) := by
  have hExp := sw2_sl2_hyp_exp_formula pauliZ_sq (2 * Real.pi * r_plus / l)
  have hTr1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by simp [Matrix.trace_one]
  have hTrZ : pauliZ.trace = 0 := by simp [Matrix.trace, Fin.sum_univ_two, pauliZ]
  have hTr : (sw2BTZLoopHolonomy r_plus l).trace =
      (2 * Real.cosh (2 * Real.pi * r_plus / l) : ℂ) := by
    unfold sw2BTZLoopHolonomy
    rw [hExp, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hTr1, hTrZ,
      smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
    push_cast; ring
  have hDet : (sw2BTZLoopHolonomy r_plus l).det = 1 := by
    unfold sw2BTZLoopHolonomy
    rw [hExp]
    simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      pauliZ, Matrix.one_apply, Fin.isValue]
    have hId : Real.cosh (2 * Real.pi * r_plus / l) ^ 2 -
        Real.sinh (2 * Real.pi * r_plus / l) ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq _
    have hIdC := congrArg (fun r : ℝ => (r : ℂ)) hId
    push_cast at hIdC
    calc
      (((Real.cosh (2 * Real.pi * r_plus / l) : ℂ) * 1 +
          (Real.sinh (2 * Real.pi * r_plus / l) : ℂ) * 1) *
         ((Real.cosh (2 * Real.pi * r_plus / l) : ℂ) * 1 +
          (Real.sinh (2 * Real.pi * r_plus / l) : ℂ) * (-1)) -
        ((Real.cosh (2 * Real.pi * r_plus / l) : ℂ) * 0 +
          (Real.sinh (2 * Real.pi * r_plus / l) : ℂ) * 0) *
         ((Real.cosh (2 * Real.pi * r_plus / l) : ℂ) * 0 +
          (Real.sinh (2 * Real.pi * r_plus / l) : ℂ) * 0))
          = (Real.cosh (2 * Real.pi * r_plus / l) : ℂ) ^ 2 -
              (Real.sinh (2 * Real.pi * r_plus / l) : ℂ) ^ 2 := by ring
      _ = 1 := by exact_mod_cast hId
  have hGe : 2 ≤ 2 * Real.cosh (2 * Real.pi * r_plus / l) := by
    linarith [Real.one_le_cosh (2 * Real.pi * r_plus / l)]
  have hIff : r_plus = 0 ↔ 2 * Real.cosh (2 * Real.pi * r_plus / l) = 2 := by
    constructor
    · intro h0
      rw [h0, mul_zero, zero_div, Real.cosh_zero, mul_one]
    · intro hEq
      have hCosh1 : Real.cosh (2 * Real.pi * r_plus / l) = 1 := by linarith
      have hExpPos : 0 < Real.exp (2 * Real.pi * r_plus / l) := Real.exp_pos _
      rw [Real.cosh_eq, Real.exp_neg] at hCosh1
      have hSum2 : Real.exp (2 * Real.pi * r_plus / l) +
          (Real.exp (2 * Real.pi * r_plus / l))⁻¹ = 2 := by linarith
      have hSq : (Real.exp (2 * Real.pi * r_plus / l) - 1) ^ 2 = 0 := by
        field_simp [hExpPos.ne'] at hSum2 ⊢
        linarith
      have hExp1 : Real.exp (2 * Real.pi * r_plus / l) = 1 :=
        sub_eq_zero.mp (sq_eq_zero_iff.mp hSq)
      have hArg0 : 2 * Real.pi * r_plus / l = 0 :=
        Real.exp_injective (hExp1.trans Real.exp_zero.symm)
      have hMul0 : 2 * Real.pi * r_plus = 0 := (div_eq_zero_iff.mp hArg0).resolve_right hl.ne'
      exact (mul_eq_zero.mp hMul0).resolve_left (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  exact ⟨hTr, hDet, hGe, hIff⟩

/-- 2+1D BTZ horizon circumference `A_H = 2π r_+`. -/
def sw2BTZHorizonLength (r_plus : ℝ) : ℝ :=
  2 * Real.pi * r_plus

/-- 2+1D BTZ Bekenstein–Hawking horizon entropy `S_BTZ = π r_+ / (2 G)`. -/
def sw2BTZEntropy (G r_plus : ℝ) : ℝ :=
  Real.pi * r_plus / (2 * G)

/-- General `1 / (4 G)` area-entropy law `S(A) = A / (4 G)`. -/
def sw2AreaEntropyLaw (G area : ℝ) : ℝ :=
  area / (4 * G)

/-- Finite-capacity horizon information density `η_S = 1 / (4 G)` (in units `ħ = 1`). -/
def sw2CapacityDensity (G : ℝ) : ℝ :=
  1 / (4 * G)

/-- **2+1D Finite-Capacity BTZ Entropy Calibration (`sw2_btz_entropy_calibration`):**
`S_BTZ = π r_+ / (2 G)` matches `(2π r_+) / (4 G)` (`sw2AreaEntropyLaw`) and `η_S · A_H`
identically, is strictly increasing in `r_+`, strictly positive for `r_+ > 0`, and strictly
decreasing in `G` (finite `G > 0` prevents infinite entropy capacity). -/
theorem sw2_btz_entropy_calibration {G : ℝ} (hG : 0 < G) :
    (∀ r_plus : ℝ,
      sw2BTZEntropy G r_plus = sw2AreaEntropyLaw G (sw2BTZHorizonLength r_plus) ∧
      sw2BTZEntropy G r_plus = sw2CapacityDensity G * sw2BTZHorizonLength r_plus) ∧
    (∀ r₁ r₂ : ℝ, r₁ < r₂ → sw2BTZEntropy G r₁ < sw2BTZEntropy G r₂) ∧
    (∀ r_plus : ℝ, 0 < r_plus → 0 < sw2BTZEntropy G r_plus) ∧
    (∀ G₂ r_plus : ℝ, G < G₂ → 0 < r_plus → sw2BTZEntropy G₂ r_plus < sw2BTZEntropy G r_plus) := by
  refine ⟨fun r_plus => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · unfold sw2BTZEntropy sw2AreaEntropyLaw sw2BTZHorizonLength
    field_simp [hG.ne']; ring
  · unfold sw2BTZEntropy sw2CapacityDensity sw2BTZHorizonLength
    field_simp [hG.ne']; ring
  · intro r₁ r₂ hr
    unfold sw2BTZEntropy
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hr Real.pi_pos) (by positivity)
  · intro r_plus hr
    unfold sw2BTZEntropy
    positivity
  · intro G₂ r_plus hG2 hr
    unfold sw2BTZEntropy
    exact div_lt_div_of_pos_left (mul_pos Real.pi_pos hr) (by positivity) (by linarith)

/-! ## Section 2: 1+1D JT / Finite-`D = exp(S₀)` Spectral Form Factor Ramp–Plateau -/

/-- Effective non-perturbative JT black-hole Hilbert space dimension `D = exp(S₀)`. -/
def sw2JTHilbertDim (S₀ : ℝ) : ℝ :=
  Real.exp S₀

/-- Ramp–plateau spectral form factor model `g(t) = min(t / (2π D), 1)`. -/
def sw2JTSFF (D t : ℝ) : ℝ :=
  min (t / (2 * Real.pi * D)) 1

/-- Normalized `1/D`-plateau spectral form factor `G(t) = (1 / D) min(t / (2π D), 1)`. -/
def sw2JTSFFUnnormalized (D t : ℝ) : ℝ :=
  (1 / D) * sw2JTSFF D t

/-- **1+1D JT / RMT Ramp–Plateau & Semiclassical Decay (`sw2_jt_sff_ramp_plateau_floor_and_semiclassical_decay`):**
1. For any `S₀ ≥ 0`, `D = exp(S₀) ≥ 1 > 0`.
2. Linear ramp on `0 ≤ t ≤ 2π D`: `g(t) = t / (2π D)` is strictly increasing.
3. Plateau saturation on `2π D ≤ t`: `g(t) = 1` and `G(t) = 1 / D > 0`.
4. Non-perturbative late-time floor: for every `t ≥ 2π` (with `D ≥ 1`), `g(t) ≥ 1 / D > 0`.
5. Semiclassical limit (`D → ∞` or `S₀ → ∞`): at any fixed `t ≥ 0`, both `g(t) → 0` and `G(t) → 0`. -/
theorem sw2_jt_sff_ramp_plateau_floor_and_semiclassical_decay :
    (∀ S₀ : ℝ, 0 < sw2JTHilbertDim S₀ ∧ (0 ≤ S₀ → 1 ≤ sw2JTHilbertDim S₀)) ∧
    (∀ D t : ℝ, 0 < D → t ≤ 2 * Real.pi * D → sw2JTSFF D t = t / (2 * Real.pi * D)) ∧
    (∀ D t₁ t₂ : ℝ, 0 < D → t₁ < t₂ → t₂ ≤ 2 * Real.pi * D →
      sw2JTSFF D t₁ < sw2JTSFF D t₂) ∧
    (∀ D t : ℝ, 0 < D → 2 * Real.pi * D ≤ t →
      sw2JTSFF D t = 1 ∧ sw2JTSFFUnnormalized D t = 1 / D ∧ 0 < 1 / D) ∧
    (∀ S₀ t : ℝ, 0 ≤ S₀ → 2 * Real.pi ≤ t →
      0 < 1 / sw2JTHilbertDim S₀ ∧ 1 / sw2JTHilbertDim S₀ ≤ sw2JTSFF (sw2JTHilbertDim S₀) t) ∧
    (∀ t : ℝ, 0 ≤ t →
      Filter.Tendsto (fun D : ℝ => sw2JTSFF D t) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun D : ℝ => sw2JTSFFUnnormalized D t) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun S₀ : ℝ => sw2JTSFF (sw2JTHilbertDim S₀) t) Filter.atTop (nhds 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S₀
    exact ⟨Real.exp_pos S₀, fun hS => Real.one_le_exp hS⟩
  · intro D t hD ht
    unfold sw2JTSFF
    exact min_eq_left ((div_le_one (by positivity)).mpr ht)
  · intro D t₁ t₂ hD ht12 ht2
    unfold sw2JTSFF
    rw [min_eq_left ((div_le_one (by positivity)).mpr (le_trans ht12.le ht2)),
      min_eq_left ((div_le_one (by positivity)).mpr ht2)]
    exact div_lt_div_of_pos_right ht12 (by positivity)
  · intro D t hD ht
    have hMin : sw2JTSFF D t = 1 := by
      unfold sw2JTSFF
      exact min_eq_right ((one_le_div (by positivity)).mpr ht)
    refine ⟨hMin, ?_, one_div_pos.mpr hD⟩
    unfold sw2JTSFFUnnormalized
    rw [hMin, mul_one]
  · intro S₀ t hS ht
    have hD1 : 1 ≤ sw2JTHilbertDim S₀ := Real.one_le_exp hS
    have hDPos : 0 < sw2JTHilbertDim S₀ := Real.exp_pos S₀
    have hFloor1 : 1 / sw2JTHilbertDim S₀ ≤ 1 := (div_le_one hDPos).mpr hD1
    have hFloorRamp : 1 / sw2JTHilbertDim S₀ ≤ t / (2 * Real.pi * sw2JTHilbertDim S₀) := by
      calc
        1 / sw2JTHilbertDim S₀ = (2 * Real.pi) / (2 * Real.pi * sw2JTHilbertDim S₀) := by
          field_simp [Real.pi_ne_zero, hDPos.ne']
        _ ≤ t / (2 * Real.pi * sw2JTHilbertDim S₀) :=
          div_le_div_of_nonneg_right ht (by positivity)
    exact ⟨one_div_pos.mpr hDPos, le_min hFloorRamp hFloor1⟩
  · intro t ht
    have hTend1 : Filter.Tendsto (fun D : ℝ => sw2JTSFF D t) Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      refine ⟨max 1 (t / (2 * Real.pi * ε) + 1), fun D hD => ?_⟩
      have hD1 : 1 ≤ D := le_trans (le_max_left _ _) hD
      have hDPos : 0 < D := lt_of_lt_of_le zero_lt_one hD1
      have hDBound : t / (2 * Real.pi * ε) < D :=
        lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_right _ _) hD)
      have hDivLt : t / (2 * Real.pi * D) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ (by positivity)] at hDBound
        linarith
      have hNonneg : 0 ≤ sw2JTSFF D t := by
        unfold sw2JTSFF
        exact le_min (div_nonneg ht (by positivity)) zero_le_one
      have hLe : sw2JTSFF D t ≤ t / (2 * Real.pi * D) := min_le_left _ _
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hNonneg]
      exact lt_of_le_of_lt hLe hDivLt
    have hTend2 : Filter.Tendsto (fun D : ℝ => sw2JTSFFUnnormalized D t) Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hTend1 ε hε
      refine ⟨max 1 N, fun D hD => ?_⟩
      have hD1 : 1 ≤ D := le_trans (le_max_left _ _) hD
      have hDPos : 0 < D := lt_of_lt_of_le zero_lt_one hD1
      have hG : sw2JTSFF D t < ε := by
        have h := hN D (le_trans (le_max_right _ _) hD)
        have hNonneg : 0 ≤ sw2JTSFF D t := le_min (div_nonneg ht (by positivity)) zero_le_one
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg hNonneg] at h
      have hUnnNonneg : 0 ≤ sw2JTSFFUnnormalized D t := by
        unfold sw2JTSFFUnnormalized
        exact mul_nonneg (one_div_nonneg.mpr hDPos.le)
          (le_min (div_nonneg ht (by positivity)) zero_le_one)
      have hUnnLe : sw2JTSFFUnnormalized D t ≤ sw2JTSFF D t := by
        unfold sw2JTSFFUnnormalized
        exact mul_le_of_le_one_left (le_min (div_nonneg ht (by positivity)) zero_le_one)
          ((div_le_one hDPos).mpr hD1)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hUnnNonneg]
      exact lt_of_le_of_lt hUnnLe hG
    have hTend3 : Filter.Tendsto (fun S₀ : ℝ => sw2JTSFF (sw2JTHilbertDim S₀) t)
        Filter.atTop (nhds 0) :=
      hTend1.comp Real.tendsto_exp_atTop
    exact ⟨hTend1, hTend2, hTend3⟩

/-! ## Section 3: Non-Overclaim `ParamIndep` Lock against 4D Graviton Dynamics -/

set_option genSizeOfSpec false in
/-- Joint low-dimensional calibration configuration pairing 2+1D CS/BTZ parameters with a 1+1D
JT entropy offset `S₀ ≥ 0`. -/
structure Sw2LowDimCalibrationConfig where
  G : ℝ
  hG : 0 < G
  M : ℝ
  hM : 0 ≤ M
  hSub : 4 * G * M < 1
  r_plus : ℝ
  hr_plus : 0 ≤ r_plus
  l : ℝ
  hl : 0 < l
  S₀ : ℝ
  hS₀ : 0 ≤ S₀

/-- Joint low-dimensional calibration law bundling the exact 2+1D CS conical/BTZ theorems and
1+1D JT SFF ramp–plateau / semiclassical-decay laws. -/
def Sw2LowDimCalibrationLaw (cfg : Sw2LowDimCalibrationConfig) : Prop :=
  ((sw2ConicalHolonomy pauliZ cfg.G cfg.M).trace =
      (2 * Real.cos (Real.pi * (1 - 4 * cfg.G * cfg.M)) : ℂ)) ∧
  (cfg.M = 0 ↔ (sw2ConicalDeficitHolonomy pauliZ cfg.G cfg.M).trace = (2 : ℂ)) ∧
  ((sw2BTZLoopHolonomy cfg.r_plus cfg.l).trace =
      (2 * Real.cosh (2 * Real.pi * cfg.r_plus / cfg.l) : ℂ) ∧
    (sw2BTZLoopHolonomy cfg.r_plus cfg.l).det = 1) ∧
  (sw2BTZEntropy cfg.G cfg.r_plus =
      sw2AreaEntropyLaw cfg.G (sw2BTZHorizonLength cfg.r_plus)) ∧
  (∀ t : ℝ, 2 * Real.pi ≤ t →
    0 < 1 / sw2JTHilbertDim cfg.S₀ ∧
    1 / sw2JTHilbertDim cfg.S₀ ≤ sw2JTSFF (sw2JTHilbertDim cfg.S₀) t)

theorem sw2_pauliZ_trace : pauliZ.trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two, pauliZ]

theorem sw2_lowDimCalibrationLaw_holds (cfg : Sw2LowDimCalibrationConfig) :
    Sw2LowDimCalibrationLaw cfg := by
  have hCon := sw2_conical_holonomy_trace pauliZ_sq sw2_pauliZ_trace cfg.G cfg.M
  have hFlat := (sw2_conical_flat_limit_iff pauliZ_sq sw2_pauliZ_trace cfg.hG cfg.hM cfg.hSub).1
  have hBTZ := sw2_btz_holonomy_trace_and_det (r_plus := cfg.r_plus) cfg.hl
  have hEnt := (sw2_btz_entropy_calibration cfg.hG).1 cfg.r_plus
  have hJT := sw2_jt_sff_ramp_plateau_floor_and_semiclassical_decay.2.2.2.2.1 cfg.S₀
  exact ⟨hCon.1, hFlat, ⟨hBTZ.1, hBTZ.2.1⟩, hEnt.1, fun t ht => hJT t cfg.hS₀ ht⟩

/-- Concrete inhabited low-dimensional calibration witness (`G = 1, M = 0, r_+ = 1, l = 1, S₀ = 0`). -/
def sw2CanonicalLowDimConfig : Sw2LowDimCalibrationConfig where
  G := 1
  hG := zero_lt_one
  M := 0
  hM := le_rfl
  hSub := by norm_num
  r_plus := 1
  hr_plus := zero_le_one
  l := 1
  hl := zero_lt_one
  S₀ := 0
  hS₀ := le_rfl

theorem sw2_lowDimCalibrationLaw_inhabited :
    Sw2LowDimCalibrationLaw sw2CanonicalLowDimConfig :=
  sw2_lowDimCalibrationLaw_holds sw2CanonicalLowDimConfig

set_option genSizeOfSpec false in
/-- Specification for full 4D propagating spin-2 graviton dynamics (outside 2+1D topological CS
and 1+1D JT calibration). -/
structure Sw2FourDGravitonSpec where
  propagatingSpin2Modes : ℕ
  fourDGravitonCertified : Prop

def sw2UnprovedFourDGraviton : Sw2FourDGravitonSpec where
  propagatingSpin2Modes := 2
  fourDGravitonCertified := False

def Sw2LowDimLawWith4DGraviton (cfg : Sw2LowDimCalibrationConfig)
    (_ : Sw2FourDGravitonSpec) : Prop :=
  Sw2LowDimCalibrationLaw cfg

def Sw2FourDGravitonCertified (spec : Sw2FourDGravitonSpec) : Prop :=
  spec.fourDGravitonCertified

/-- **Low-Dimensional Non-Overclaim Lock (`sw2_lowdim_calibration_cannot_entail_4d_graviton_dynamics`):**
Via `Becoming.Kernel.Modal.ParamIndep`, exact 2+1D Chern–Simons/BTZ holonomy and 1+1D JT SFF
calibration laws never entail 4D propagating graviton dynamics. -/
theorem sw2_lowdim_calibration_cannot_entail_4d_graviton_dynamics
    (spec : Sw2FourDGravitonSpec) :
    ParamIndep Sw2LowDimLawWith4DGraviton ∧
    ¬ ∀ cfg s, Sw2LowDimLawWith4DGraviton cfg s → Sw2FourDGravitonCertified s := by
  have hInd : ParamIndep Sw2LowDimLawWith4DGraviton := fun _ _ _ h => h
  have hWit : Sw2LowDimLawWith4DGraviton sw2CanonicalLowDimConfig spec :=
    sw2_lowDimCalibrationLaw_inhabited
  have hFail : ¬ Sw2FourDGravitonCertified sw2UnprovedFourDGraviton := id
  exact ⟨hInd, hInd.cannot_entail
    (d := sw2CanonicalLowDimConfig) (v := spec) (v₀ := sw2UnprovedFourDGraviton)
    hWit hFail⟩

end

end MultiObserverQRFGluing
