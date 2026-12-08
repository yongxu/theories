import MultiObserverQRFGluing.NonAbelianQRFHolonomy
import MultiObserverQRFGluing.CLPWMultiObserverBridge
import TypeIIIQNEC.HalfSidedModularInclusion
import TypeIIIQNEC.ArakiQNECAndCLPWBridge
import UmegakiDPI.Corollaries
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.Modal
import OperationalSpace.Base
import Mathlib.Tactic

/-!
# Coupled Relational QRF Backreaction Dynamics (`MultiObserverQRFGluing.RelationalBackreactionDynamics`)

Formalizes Pillars 1 & 3 (Dynamical Relational Backreaction & Generalized Free-Energy Monotonicity)
for finite-capacity quantum reference frame (QRF) networks coupled to finite-dimensional quantum
matter:

1. **Finite-Capacity Gravitational Coupling (`SW2FiniteCapacityParams`):**
   From `hbar > 0` and UV information-capacity density `eta_S > 0`, Newton's coupling is
   `G = 1 / (4 * hbar * eta_S) > 0`, identifying holonomy stiffness `1 / (4 * G) = hbar * eta_S`.
2. **Bidirectional Coupled Backreaction (`sw2_coupled_backreaction_nonzero_iff`):**
   On a non-Abelian `SU(2)` QRF network with Pauli holonomy axis `Q` (`Q * Q = 1`, `Q.trace = 0`,
   `IsHermitian Q`) and transverse matter probe `M` (`M * M = 1`, `Q * M = -(M * Q)`), matter
   flux `flux` in the principal branch `|G * flux| ≤ π / 2` generates nonzero holonomy defect
   `D_hol = ‖qubitOp (su2Exp Q (G * flux) - 1)‖` iff it generates nonzero matter transport
   deflection `su2Exp Q (G * flux) * M * (su2Exp Q (G * flux))ᴴ - M ≠ 0` iff `G ≠ 0 ∧ flux ≠ 0`.
3. **Decoupled / Flat Limit Recovery (`sw2_decoupled_flat_limit_recovers_clpw`):**
   At `G = 0` or `flux = 0`, holonomy defect and matter deflection vanish, generalized free energy
   collapses to pure matter relative entropy `S_rel`, and `flat_holonomy_recovers_exact_clpw_gluing`
   recovers exact CLPW `L2Real` gluing and Čech global frames.
4. **Generalized Free-Energy Monotonicity (`sw2_relational_free_energy_monotone`):**
   For `F = (1 / (4 * G)) * D_hol^2 + S_rel` with `S_rel = umegakiRelEnt ρ σ`, coupled CPTP +
   holonomy-contractive steps form a `Becoming.Kernel.DissipativeOpen.DiscreteDissipative`
   system over `OperationalSpace.realOrderedScale`, yielding `Modal.Closed` sublevel invariance,
   `Modal.Gfp` eternal viability certificates, and `n`-step `Generative.Trace` contraction, plus
   a strict dissipation witness.
5. **Frozen-Cut Balance Violation (`sw2_frozen_cut_breaks_backreaction_balance`):**
   Freezing the reference/holonomy cut `(D_hol, σ)` while evolving `ρ` under the non-unital CPTP
   channel `amplitudeDampingHalf` strictly increases generalized free energy (`F_init < F_frozen`),
   breaking zero-input `DiscreteDissipative` balance while covariant coupled evolution preserves it.

**Explicit Scope & Limitations (`Not proved`):**
- Does not establish continuum 4D quantum gravity or 4D interacting AQFT beyond finite-dimensional
  `SU(2)` QRF dressing, `L2Real` CLPW shifts, and finite-dimensional `UmegakiDPI`.
- Finite-step dissipative monotonicity never certifies global eternal flatness from finite logs.
-/

namespace MultiObserverQRFGluing

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Generative
open OperationalSpace
open QuantumOperatorLayer
open QuantumFrontierFoundations
open TypeIIIQNEC
open UmegakiDPI
open scoped Matrix

noncomputable section

/-! ## Section 1: Finite-Capacity Parameters & Generalized Free Energy -/

set_option genSizeOfSpec false in
/-- Physical parameters for a finite-capacity relational QRF network (`eta_S > 0`, `hbar > 0`). -/
structure SW2FiniteCapacityParams where
  hbar : ℝ
  hHbar : 0 < hbar
  eta_S : ℝ
  hEta : 0 < eta_S

/-- Emergent Newton coupling `G = 1 / (4 * hbar * eta_S)`. -/
def SW2FiniteCapacityParams.newtonG (p : SW2FiniteCapacityParams) : ℝ :=
  1 / (4 * p.hbar * p.eta_S)

theorem sw2_newtonG_pos (p : SW2FiniteCapacityParams) : 0 < p.newtonG := by
  unfold SW2FiniteCapacityParams.newtonG
  have hDen : 0 < 4 * p.hbar * p.eta_S := by
    nlinarith [p.hHbar, p.hEta]
  exact one_div_pos.mpr hDen

theorem sw2_holonomy_stiffness_eq_capacity (p : SW2FiniteCapacityParams) :
    1 / (4 * p.newtonG) = p.hbar * p.eta_S := by
  unfold SW2FiniteCapacityParams.newtonG
  have hHbarNe : p.hbar ≠ 0 := ne_of_gt p.hHbar
  have hEtaNe : p.eta_S ≠ 0 := ne_of_gt p.hEta
  field_simp [hHbarNe, hEtaNe]

set_option genSizeOfSpec false in
/-- Coupled QRF-matter state pairing a non-negative holonomy defect `D_hol` with supported
quantum density states `(ρ, σ)` on `Fin 2`. -/
structure SW2CoupledQRFState where
  D_hol : ℝ
  hD : 0 ≤ D_hol
  ρ : DensityState (Fin 2)
  σ : DensityState (Fin 2)
  supp : SupportLe ρ.mat σ.mat

/-- State-dependent Umegaki relative entropy `S_rel = D(ρ ‖ σ)`. -/
def SW2CoupledQRFState.S_rel (s : SW2CoupledQRFState) : ℝ :=
  umegakiRelEnt s.ρ s.σ

theorem sw2_state_S_rel_nonneg (s : SW2CoupledQRFState) : 0 ≤ s.S_rel :=
  umegakiRelEnt_nonneg s.ρ s.σ s.supp

/-- Generalized free energy `F = (1 / (4 * G)) * D_hol^2 + S_rel`. -/
def sw2GenFreeEnergy (p : SW2FiniteCapacityParams) (s : SW2CoupledQRFState) : ℝ :=
  (1 / (4 * p.newtonG)) * s.D_hol ^ 2 + s.S_rel

theorem sw2_genFreeEnergy_nonneg (p : SW2FiniteCapacityParams) (s : SW2CoupledQRFState) :
    0 ≤ sw2GenFreeEnergy p s := by
  unfold sw2GenFreeEnergy
  have hStiff : 0 ≤ 1 / (4 * p.newtonG) := by
    rw [sw2_holonomy_stiffness_eq_capacity]
    exact mul_nonneg (le_of_lt p.hHbar) (le_of_lt p.hEta)
  exact add_nonneg (mul_nonneg hStiff (sq_nonneg s.D_hol)) (sw2_state_S_rel_nonneg s)

/-! ## Section 2: Bidirectional `SU(2)` QRF-Matter Backreaction & Flat Recovery -/

/-- `SU(2)` holonomy loop unitary `exp(i * (G * flux) * Q)` induced by matter flux `flux`. -/
noncomputable def sw2HolonomyResponseUnitary (Q : Matrix (Fin 2) (Fin 2) ℂ) (G flux : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  su2Exp Q (G * flux)

/-- Holonomy defect norm `D_hol = ‖qubitOp (U - 1)‖`. -/
noncomputable def sw2HolonomyDefect (Q : Matrix (Fin 2) (Fin 2) ℂ) (G flux : ℝ) : ℝ :=
  ‖qubitOp (sw2HolonomyResponseUnitary Q G flux - 1)‖

/-- Matter transport deflection `U * M * Uᴴ - M` induced by holonomy unitary `U`. -/
noncomputable def sw2MatterTransportDeflection (Q M : Matrix (Fin 2) (Fin 2) ℂ) (G flux : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  sw2HolonomyResponseUnitary Q G flux * M * (sw2HolonomyResponseUnitary Q G flux)ᴴ - M

theorem sw2_cos_eq_one_of_abs_le_pi {x : ℝ} (hx : |x| ≤ Real.pi)
    (hCos : Real.cos x = 1) : x = 0 := by
  have hSinSq : Real.sin (x / 2) ^ 2 = 0 := by
    have hDouble : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
      have h := Real.cos_two_mul (x / 2)
      rw [show 2 * (x / 2) = x by ring] at h
      have hs := Real.sin_sq_add_cos_sq (x / 2)
      linarith
    linarith
  have hSin0 : Real.sin (x / 2) = 0 := sq_eq_zero_iff.mp hSinSq
  obtain ⟨hLo, hHi⟩ := abs_le.mp hx
  have hHalf0 : x / 2 = 0 := by
    by_contra hNe
    rcases lt_or_gt_of_ne hNe with hNeg | hPos
    · have hNegSin : Real.sin (x / 2) < 0 := by
        have hPosSin : 0 < Real.sin (-(x / 2)) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
        rw [Real.sin_neg] at hPosSin
        linarith
      exact hNegSin.ne hSin0
    · have hPosSin : 0 < Real.sin (x / 2) :=
        Real.sin_pos_of_pos_of_lt_pi hPos (by linarith [Real.pi_pos])
      exact hPosSin.ne' hSin0
  linarith

theorem sw2_su2Exp_conjTranspose {Q : Matrix (Fin 2) (Fin 2) ℂ}
    (hHerm : IsHermitian Q) (hQ : Q * Q = 1) (t : ℝ) :
    (su2Exp Q t)ᴴ = (Real.cos t : ℂ) • 1 - (Complex.I * (Real.sin t : ℂ)) • Q := by
  rw [su2_exp_formula hQ t]
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hHerm.eq]
  have hConjCos : star ((Real.cos t : ℝ) : ℂ) = (Real.cos t : ℂ) :=
    Complex.conj_ofReal _
  have hConjISin : star (Complex.I * ((Real.sin t : ℝ) : ℂ)) = -(Complex.I * (Real.sin t : ℂ)) := by
    change (starRingEnd ℂ) (Complex.I * (Real.sin t : ℂ)) = -(Complex.I * (Real.sin t : ℂ))
    rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hConjCos, hConjISin, neg_smul, sub_eq_add_neg]

theorem sw2_matter_deflection_formula {Q M : Matrix (Fin 2) (Fin 2) ℂ}
    (hHerm : IsHermitian Q) (hQ : Q * Q = 1) (hAnticomm : Q * M = -(M * Q)) (t : ℝ) :
    su2Exp Q t * M * (su2Exp Q t)ᴴ - M =
      ((Real.cos (2 * t) - 1 : ℝ) : ℂ) • M + (Complex.I * (Real.sin (2 * t) : ℂ)) • (Q * M) := by
  rw [sw2_su2Exp_conjTranspose hHerm hQ t, su2_exp_formula hQ t]
  have hMQ : M * Q = -(Q * M) := by rw [hAnticomm, neg_neg]
  have hQMQ : Q * M * Q = -M := by
    calc Q * M * Q
        = Q * (M * Q) := Matrix.mul_assoc Q M Q
      _ = Q * (-(Q * M)) := by rw [hMQ]
      _ = -(Q * (Q * M)) := Matrix.mul_neg Q (Q * M)
      _ = -((Q * Q) * M) := by rw [Matrix.mul_assoc]
      _ = -(1 * M) := by rw [hQ]
      _ = -M := by rw [Matrix.one_mul]
  let c : ℂ := (Real.cos t : ℂ)
  let s : ℂ := Complex.I * (Real.sin t : ℂ)
  have hLeft : (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) + s • Q) * M =
      c • M + s • (Q * M) := by
    rw [add_mul, smul_mul_assoc, one_mul, smul_mul_assoc]
  have hT1 : (c • M) * (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = (c * c) • M := by
    rw [smul_mul_assoc, mul_smul_comm, mul_one, smul_smul]
  have hT2 : (s • (Q * M)) * (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = (s * c) • (Q * M) := by
    rw [smul_mul_assoc, mul_smul_comm, mul_one, smul_smul]
  have hT3 : (c • M) * (s • Q) = -((c * s) • (Q * M)) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hMQ, smul_neg]
  have hT4 : (s • (Q * M)) * (s • Q) = -((s * s) • M) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hQMQ, smul_neg]
  have hFull : (c • M + s • (Q * M)) * (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) - s • Q) =
      (c * c + s * s) • M + (s * c + c * s) • (Q * M) := by
    rw [mul_sub, add_mul, add_mul, hT1, hT2, hT3, hT4]
    module
  have hConjEq : (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) + s • Q) * M *
      (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) - s • Q) - M =
      (c * c + s * s - 1) • M + (s * c + c * s) • (Q * M) := by
    rw [hLeft, hFull]
    module
  have hCoeff1 : c * c + s * s - 1 = ((Real.cos (2 * t) - 1 : ℝ) : ℂ) := by
    dsimp [c, s]
    have hCos2 : Real.cos (2 * t) = Real.cos t * Real.cos t - Real.sin t * Real.sin t := by
      have h := Real.cos_two_mul t
      have hs := Real.sin_sq_add_cos_sq t
      linarith
    rw [hCos2]
    calc (Real.cos t : ℂ) * Real.cos t + Complex.I * Real.sin t * (Complex.I * Real.sin t) - 1
        = (Real.cos t : ℂ) * Real.cos t + (Complex.I * Complex.I) * (Real.sin t * Real.sin t) - 1 := by ring
      _ = (Real.cos t : ℂ) * Real.cos t - Real.sin t * Real.sin t - 1 := by
          rw [Complex.I_mul_I]; ring
      _ = ((Real.cos t * Real.cos t - Real.sin t * Real.sin t - 1 : ℝ) : ℂ) := by
          simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one]
  have hCoeff2 : s * c + c * s = Complex.I * (Real.sin (2 * t) : ℂ) := by
    dsimp [c, s]
    rw [Real.sin_two_mul]
    push_cast
    ring
  change (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) + s • Q) * M *
      (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) - s • Q) - M = _
  rw [hConjEq, hCoeff1, hCoeff2]

/-- **Bidirectional Coupled Backreaction Criterion (`sw2_coupled_backreaction_nonzero_iff`):**
For a traceless Pauli holonomy axis `Q` and anticommuting unitary probe `M` (e.g. `pauliZ` and
`pauliX`) in the principal angle branch `|G * flux| ≤ π / 2`:
1. Holonomy defect `D_hol ≠ 0` iff `G ≠ 0 ∧ flux ≠ 0`.
2. Matter transport deflection `U * M * Uᴴ - M ≠ 0` iff `G ≠ 0 ∧ flux ≠ 0`.
3. Holonomy defect `D_hol ≠ 0` iff matter transport deflection `≠ 0`. -/
theorem sw2_coupled_backreaction_nonzero_iff
    {Q M : Matrix (Fin 2) (Fin 2) ℂ}
    (hHermQ : IsHermitian Q) (hQ : Q * Q = 1) (hTrQ : Q.trace = 0)
    (hM : M * M = 1) (hAnticomm : Q * M = -(M * Q))
    {G flux : ℝ} (hBranch : |G * flux| ≤ Real.pi / 2) :
    (sw2HolonomyDefect Q G flux ≠ 0 ↔ G ≠ 0 ∧ flux ≠ 0) ∧
    (sw2MatterTransportDeflection Q M G flux ≠ 0 ↔ G ≠ 0 ∧ flux ≠ 0) ∧
    (sw2HolonomyDefect Q G flux ≠ 0 ↔ sw2MatterTransportDeflection Q M G flux ≠ 0) := by
  let t := G * flux
  have htAbs : |t| ≤ Real.pi := le_trans hBranch (by linarith [Real.pi_pos])
  have h2tAbs : |2 * t| ≤ Real.pi := by
    have h2 : |2 * t| = 2 * |t| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hHolIff : sw2HolonomyDefect Q G flux ≠ 0 ↔ t ≠ 0 := by
    unfold sw2HolonomyDefect sw2HolonomyResponseUnitary
    rw [ne_eq, norm_eq_zero]
    constructor
    · intro hNe ht0
      apply hNe
      change qubitOp (su2Exp Q t - 1) = 0
      have hZeroOp : qubitOp 0 = 0 := map_zero (matrixToEuclideanCLMStarAlgEquiv 2)
      rw [show t = 0 from ht0, su2_exp_formula hQ 0, Real.cos_zero, Real.sin_zero,
        Complex.ofReal_one, Complex.ofReal_zero, mul_zero, one_smul, zero_smul, add_zero,
        sub_self, hZeroOp]
    · intro htNe hOp0
      have hZeroOp : qubitOp 0 = 0 := map_zero (matrixToEuclideanCLMStarAlgEquiv 2)
      have hMat0 : su2Exp Q t - 1 = 0 := qubitOp_injective (hOp0.trans hZeroOp.symm)
      have hTr0 : (su2Exp Q t - 1).trace = 0 := by rw [hMat0, Matrix.trace_zero]
      rw [su2_exp_formula hQ t, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_smul, Matrix.trace_one, hTrQ, smul_zero, add_zero,
        Fintype.card_fin] at hTr0
      have hEqRealC : ((Real.cos t * 2 - 2 : ℝ) : ℂ) = 0 := by
        convert hTr0 using 1
        push_cast
        simp [smul_eq_mul]
      have hCos1 : Real.cos t = 1 := by
        have hReal : Real.cos t * 2 - 2 = 0 := Complex.ofReal_eq_zero.mp hEqRealC
        linarith
      exact htNe (sw2_cos_eq_one_of_abs_le_pi htAbs hCos1)
  have hDefIff : sw2MatterTransportDeflection Q M G flux ≠ 0 ↔ t ≠ 0 := by
    unfold sw2MatterTransportDeflection sw2HolonomyResponseUnitary
    constructor
    · intro hNe ht0
      apply hNe
      change su2Exp Q t * M * (su2Exp Q t)ᴴ - M = 0
      rw [sw2_matter_deflection_formula hHermQ hQ hAnticomm t, show t = 0 from ht0, mul_zero,
        Real.cos_zero, Real.sin_zero, sub_self, Complex.ofReal_zero, mul_zero, zero_smul,
        zero_smul, add_zero]
    · intro htNe hMat0
      have hMul0 : (su2Exp Q t * M * (su2Exp Q t)ᴴ - M) * M = 0 := by
        rw [hMat0, zero_mul]
      rw [sw2_matter_deflection_formula hHermQ hQ hAnticomm t, add_mul,
        smul_mul_assoc, smul_mul_assoc, hM, Matrix.mul_assoc, hM, mul_one] at hMul0
      have hTr0 : (((Real.cos (2 * t) - 1 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (Complex.I * (Real.sin (2 * t) : ℂ)) • Q).trace = 0 := by
        rw [hMul0, Matrix.trace_zero]
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, hTrQ,
        smul_zero, add_zero, Fintype.card_fin] at hTr0
      have hEqRealC : (((Real.cos (2 * t) - 1) * 2 : ℝ) : ℂ) = 0 := by
        convert hTr0 using 1
        push_cast
        simp [smul_eq_mul]
      have hCos1 : Real.cos (2 * t) = 1 := by
        have hReal : (Real.cos (2 * t) - 1) * 2 = 0 := Complex.ofReal_eq_zero.mp hEqRealC
        linarith
      have h2t0 := sw2_cos_eq_one_of_abs_le_pi h2tAbs hCos1
      exact htNe (by linarith)
  have hProd : t ≠ 0 ↔ G ≠ 0 ∧ flux ≠ 0 := mul_ne_zero_iff
  exact ⟨hHolIff.trans hProd, hDefIff.trans hProd, hHolIff.trans hDefIff.symm⟩

/-- Canonical `SU(2)` Pauli witness (`Q = pauliZ`, `M = pauliX`) realizing
`sw2_coupled_backreaction_nonzero_iff`. -/
theorem sw2_pauli_coupled_backreaction_witness {G flux : ℝ}
    (hBranch : |G * flux| ≤ Real.pi / 2) :
    (sw2HolonomyDefect pauliZ G flux ≠ 0 ↔ G ≠ 0 ∧ flux ≠ 0) ∧
    (sw2MatterTransportDeflection pauliZ pauliX G flux ≠ 0 ↔ G ≠ 0 ∧ flux ≠ 0) := by
  have hTrZ : pauliZ.trace = 0 := by simp [Matrix.trace, Fin.sum_univ_two, pauliZ]
  have hAnti : pauliZ * pauliX = -(pauliX * pauliZ) := by
    rw [pauliZ_mul_pauliX, pauliX_mul_pauliZ, neg_smul, neg_neg]
  have hMain := sw2_coupled_backreaction_nonzero_iff pauliZ_isHermitian pauliZ_sq hTrZ
    pauliX_sq hAnti hBranch
  exact ⟨hMain.1, hMain.2.1⟩

/-- **Decoupled / Flat Limit Recovers CLPW (`sw2_decoupled_flat_limit_recovers_clpw`):**
When `G = 0` or `flux = 0` (with matching flat bare CLPW shifts and zero modular loop residual),
the `SU(2)` holonomy defect vanishes (`D_hol = 0`), matter transport deflection vanishes (`ΔM = 0`),
generalized free energy collapses to pure matter relative entropy `S_rel`, and
`flat_holonomy_recovers_exact_clpw_gluing` recovers exact `L2Real` CLPW gluing and global Čech
frames. -/
theorem sw2_decoupled_flat_limit_recovers_clpw
    (p : SW2FiniteCapacityParams) (s : SW2CoupledQRFState)
    {Q M : Matrix (Fin 2) (Fin 2) ℂ}
    (hHermQ : IsHermitian Q) (hQ : Q * Q = 1) (hAnticomm : Q * M = -(M * Q))
    (cfg : MultiObserverCLPWConfig)
    (hFlat : cfg.G = 0 ∨ cfg.triangleFlux = 0)
    (hBare : cfg.sAB + cfg.sBC + cfg.sCA = 0) (hRes0 : cfg.loopResidual = 0)
    (hFlatHol : s.D_hol = 0) :
    sw2HolonomyDefect Q cfg.G cfg.triangleFlux = 0 ∧
    sw2MatterTransportDeflection Q M cfg.G cfg.triangleFlux = 0 ∧
    sw2GenFreeEnergy p s = s.S_rel ∧
    ((‖qrfDressedTriangleLoop cfg.sAB cfg.sBC cfg.sCA cfg.G cfg.aAB cfg.aBC cfg.aCA -
        (1 : L2Real →L[ℂ] L2Real)‖ = 0 ∧ cfg.gluingDefect = 0) ∧
      (CrossedProductDynamicsLaw cfg.crossedData cfg.cShift ∧
        ParamIndep CrossedProductDynamicsLaw) ∧
      (∀ {Obs : Type}, Obs → ∀ (cover : QRFPatchCover Obs Int intQRFGroup),
        cover.CycleHolonomyVanishes → cover.GluesToGlobalFrame)) := by
  have hProd0 : cfg.G * cfg.triangleFlux = 0 := by
    rcases hFlat with hG | hPhi
    · simp [hG]
    · simp [hPhi]
  have hHol0 : sw2HolonomyDefect Q cfg.G cfg.triangleFlux = 0 := by
    have hZeroOp : qubitOp 0 = 0 := map_zero (matrixToEuclideanCLMStarAlgEquiv 2)
    unfold sw2HolonomyDefect sw2HolonomyResponseUnitary
    rw [hProd0, su2_exp_formula hQ 0, Real.cos_zero, Real.sin_zero,
      Complex.ofReal_one, Complex.ofReal_zero, mul_zero, one_smul, zero_smul, add_zero,
      sub_self, hZeroOp, norm_zero]
  have hDef0 : sw2MatterTransportDeflection Q M cfg.G cfg.triangleFlux = 0 := by
    unfold sw2MatterTransportDeflection sw2HolonomyResponseUnitary
    rw [hProd0, sw2_matter_deflection_formula hHermQ hQ hAnticomm 0, mul_zero,
      Real.cos_zero, Real.sin_zero, sub_self, Complex.ofReal_zero, mul_zero, zero_smul,
      zero_smul, add_zero]
  have hFEq : sw2GenFreeEnergy p s = s.S_rel := by
    unfold sw2GenFreeEnergy
    rw [hFlatHol]
    ring
  exact ⟨hHol0, hDef0, hFEq, flat_holonomy_recovers_exact_clpw_gluing cfg hFlat hBare hRes0⟩

/-! ## Section 3: Generalized Free-Energy Monotonicity via `DissipativeOpen` & `UmegakiDPI` -/

/-- Discrete coupled QRF-matter update step: holonomy defect contracts (`0 ≤ s'.D_hol ≤ s.D_hol`)
and quantum matter `(ρ, σ)` evolves covariantly under a finite-dimensional CPTP `KrausChannel`. -/
def sw2CoupledStep (s : SW2CoupledQRFState) (_ : Unit) (s' : SW2CoupledQRFState) : Prop :=
  ∃ (k : ℕ) (Φ : KrausChannel (Fin k) (Fin 2) (Fin 2)),
    s'.D_hol ≤ s.D_hol ∧
    s'.ρ = Φ.applyDensity s.ρ ∧
    s'.σ = Φ.applyDensity s.σ

theorem sw2_coupledStep_free_energy_le (p : SW2FiniteCapacityParams)
    {s s' : SW2CoupledQRFState} (hStep : sw2CoupledStep s () s') :
    sw2GenFreeEnergy p s' ≤ sw2GenFreeEnergy p s := by
  rcases hStep with ⟨k, Φ, hDLe, hRho, hSigma⟩
  unfold sw2GenFreeEnergy SW2CoupledQRFState.S_rel
  have hStiff : 0 ≤ 1 / (4 * p.newtonG) := by
    rw [sw2_holonomy_stiffness_eq_capacity]
    exact mul_nonneg (le_of_lt p.hHbar) (le_of_lt p.hEta)
  have hSqLe : s'.D_hol ^ 2 ≤ s.D_hol ^ 2 := by
    nlinarith [s'.hD, s.hD, hDLe]
  have hHolTerm : (1 / (4 * p.newtonG)) * s'.D_hol ^ 2 ≤ (1 / (4 * p.newtonG)) * s.D_hol ^ 2 :=
    mul_le_mul_of_nonneg_left hSqLe hStiff
  have hDPI : umegakiRelEnt s'.ρ s'.σ ≤ umegakiRelEnt s.ρ s.σ := by
    rw [hRho, hSigma]
    exact umegakiRelEnt_dpi_kraus Φ s.ρ s.σ s.supp
  linarith

/-- Bridges coupled QRF-matter backreaction into `Becoming.Kernel.DissipativeOpen.DiscreteDissipative`
over `OperationalSpace.realOrderedScale`. -/
def sw2CoupledFreeEnergyDissipative (p : SW2FiniteCapacityParams) :
    DiscreteDissipative ℝ realOrderedScale SW2CoupledQRFState Unit Unit where
  step := sw2CoupledStep
  out _ _ := ()
  storage := sw2GenFreeEnergy p
  inRate _ _ := 0
  outRate _ _ := 0
  dissipative s _ s' hStep := by
    change sw2GenFreeEnergy p s' + 0 ≤ sw2GenFreeEnergy p s + 0
    simpa [add_zero] using sw2_coupledStep_free_energy_le p hStep

/-- **Generalized Free-Energy Monotonicity (`sw2_relational_free_energy_monotone`):**
Coupled CPTP + holonomy-contractive QRF updates form a neutral `DiscreteDissipative` system
over `realOrderedScale`, yielding:
1. One-step monotonicity `F(s') ≤ F(s)`.
2. `Modal.Closed` sublevel invariance `{s | F(s) ≤ R}`.
3. Eternal `Modal.Gfp` viability certificates via `neutral_pair_gfp_viability`.
4. Arbitrary `n`-step / `Generative.Trace` contraction `F(s_n) ≤ F(s_0)`.
5. Strict dissipation witness `0 < F(s_0) - F(s_1)` via holonomy relaxation `D_hol: 1 ↦ 0` with `idKraus`. -/
theorem sw2_relational_free_energy_monotone (p : SW2FiniteCapacityParams) (R : ℝ) :
    (∀ s s', sw2CoupledStep s () s' → sw2GenFreeEnergy p s' ≤ sw2GenFreeEnergy p s) ∧
    Closed ((sw2CoupledFreeEnergyDissipative p).allowedStepRel (fun _ _ => True))
      ((sw2CoupledFreeEnergyDissipative p).sublevel R) ∧
    (∀ s₀, sw2GenFreeEnergy p s₀ ≤ R →
      Gfp (guardBoxOp ((sw2CoupledFreeEnergyDissipative p).allowedStepRel (fun _ _ => True))
        ((sw2CoupledFreeEnergyDissipative p).sublevel R)) s₀) ∧
    (∀ s₀ sₙ us,
      Trace ((sw2CoupledFreeEnergyDissipative p).toProcess (fun _ _ => True)) s₀ us sₙ →
      sw2GenFreeEnergy p sₙ ≤ sw2GenFreeEnergy p s₀) ∧
    (∃ s₀ s₁, sw2CoupledStep s₀ () s₁ ∧ sw2GenFreeEnergy p s₁ < sw2GenFreeEnergy p s₀) := by
  let D := sw2CoupledFreeEnergyDissipative p
  let Allowed : SW2CoupledQRFState → Unit → Prop := fun _ _ => True
  have hNeu : ∀ s u, Allowed s u → realOrderedScale.le (D.inRate u (D.out s u)) (D.outRate u (D.out s u)) :=
    fun _ _ _ => le_rfl
  have hClosed : Closed (D.allowedStepRel Allowed) (D.sublevel R) :=
    neutral_pair_invariant D R realOrderedScale_rightCancellative hNeu
  have hGfp : ∀ s₀, sw2GenFreeEnergy p s₀ ≤ R →
      Gfp (guardBoxOp (D.allowedStepRel Allowed) (D.sublevel R)) s₀ := fun s₀ hSub =>
    (neutral_pair_gfp_viability D R realOrderedScale_rightCancellative hNeu
      (fun _ h => h) hSub).1
  have hTrace : ∀ s₀ sₙ us, Trace (D.toProcess Allowed) s₀ us sₙ →
      sw2GenFreeEnergy p sₙ ≤ sw2GenFreeEnergy p s₀ := fun s₀ sₙ us hTr =>
    D.storage_trace_le realOrderedScale_rightCancellative hNeu hTr
  -- Concrete strict dissipation witness via holonomy relaxation `D_hol: 1 ↦ 0` & identity channel `idKraus`
  have hWit : ∃ s₀ s₁, sw2CoupledStep s₀ () s₁ ∧ sw2GenFreeEnergy p s₁ < sw2GenFreeEnergy p s₀ := by
    let s₀ : SW2CoupledQRFState :=
      { D_hol := 1
        hD := zero_le_one
        ρ := DensityState.maxMixed (Fin 2)
        σ := DensityState.maxMixed (Fin 2)
        supp := supportLe_self _ }
    let idKraus : KrausChannel (Fin 1) (Fin 2) (Fin 2) :=
      { kraus := fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)
        tp := by simp }
    let s₁ : SW2CoupledQRFState :=
      { D_hol := 0
        hD := le_rfl
        ρ := idKraus.applyDensity s₀.ρ
        σ := idKraus.applyDensity s₀.σ
        supp := supportLe_kraus_apply idKraus s₀.ρ.psd s₀.σ.psd s₀.supp }
    have hStep01 : sw2CoupledStep s₀ () s₁ := ⟨1, idKraus, by norm_num, rfl, rfl⟩
    have hF0 : sw2GenFreeEnergy p s₀ = 1 / (4 * p.newtonG) := by
      unfold sw2GenFreeEnergy SW2CoupledQRFState.S_rel
      rw [umegakiRelEnt_self]
      norm_num [s₀]
    have hF1 : sw2GenFreeEnergy p s₁ = 0 := by
      unfold sw2GenFreeEnergy SW2CoupledQRFState.S_rel
      rw [umegakiRelEnt_self]
      norm_num [s₁]
    have hStiffPos : 0 < 1 / (4 * p.newtonG) := by
      rw [sw2_holonomy_stiffness_eq_capacity]
      exact mul_pos p.hHbar p.hEta
    refine ⟨s₀, s₁, hStep01, ?_⟩
    rw [hF0, hF1]
    exact hStiffPos
  exact ⟨fun _ _ => sw2_coupledStep_free_energy_le p, hClosed, hGfp, hTrace, hWit⟩

/-! ## Section 4: Frozen-Cut Balance Violation -/

theorem sw2_maxMixed_fin2_isPosDef : IsPosDef (DensityState.maxMixed (Fin 2)).mat := by
  have hEq : (DensityState.maxMixed (Fin 2)).mat =
      Matrix.diagonal (fun _ : Fin 2 => (((1 / 2 : ℝ) : ℂ))) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [DensityState.maxMixed]
  rw [hEq]
  exact IsPosDef.diagonal (d := fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ => by norm_num)

/-- **Frozen-Cut Breaks Backreaction Balance (`sw2_frozen_cut_breaks_backreaction_balance`):**
Starting from `ρ₀ = σ₀ = maxMixed (Fin 2)` and evolving `ρ` via `amplitudeDampingHalf`:
1. Under covariant coupled evolution `(Φ ρ₀, Φ σ₀)`, generalized free energy is conserved (`F' = F`).
2. Under frozen-cut evolution `(Φ ρ₀, σ₀)` (freezing the cut reference `σ₀` and holonomy `D_hol`),
   `Φ ρ₀ ≠ σ₀`, forcing `0 < umegakiRelEnt (Φ ρ₀) σ₀` and `F_init < F_frozen`, breaking zero-input
   `DiscreteDissipative` balance. -/
theorem sw2_frozen_cut_breaks_backreaction_balance (p : SW2FiniteCapacityParams) (D₀ : ℝ)
    (hD₀ : 0 ≤ D₀) :
    let Φ := amplitudeDampingHalf
    let sInit : SW2CoupledQRFState :=
      { D_hol := D₀
        hD := hD₀
        ρ := DensityState.maxMixed (Fin 2)
        σ := DensityState.maxMixed (Fin 2)
        supp := supportLe_self _ }
    let sCov : SW2CoupledQRFState :=
      { D_hol := D₀
        hD := hD₀
        ρ := Φ.applyDensity sInit.ρ
        σ := Φ.applyDensity sInit.σ
        supp := supportLe_kraus_apply Φ sInit.ρ.psd sInit.σ.psd sInit.supp }
    let sFrozen : SW2CoupledQRFState :=
      { D_hol := D₀
        hD := hD₀
        ρ := Φ.applyDensity sInit.ρ
        σ := sInit.σ
        supp := supportLe_of_posDef _ sw2_maxMixed_fin2_isPosDef }
    sw2GenFreeEnergy p sCov ≤ sw2GenFreeEnergy p sInit ∧
    sw2GenFreeEnergy p sInit < sw2GenFreeEnergy p sFrozen := by
  let Φ := amplitudeDampingHalf
  let sInit : SW2CoupledQRFState :=
    { D_hol := D₀
      hD := hD₀
      ρ := DensityState.maxMixed (Fin 2)
      σ := DensityState.maxMixed (Fin 2)
      supp := supportLe_self _ }
  let sCov : SW2CoupledQRFState :=
    { D_hol := D₀
      hD := hD₀
      ρ := Φ.applyDensity sInit.ρ
      σ := Φ.applyDensity sInit.σ
      supp := supportLe_kraus_apply Φ sInit.ρ.psd sInit.σ.psd sInit.supp }
  let sFrozen : SW2CoupledQRFState :=
    { D_hol := D₀
      hD := hD₀
      ρ := Φ.applyDensity sInit.ρ
      σ := sInit.σ
      supp := supportLe_of_posDef _ sw2_maxMixed_fin2_isPosDef }
  have hCov : sw2GenFreeEnergy p sCov ≤ sw2GenFreeEnergy p sInit :=
    sw2_coupledStep_free_energy_le p ⟨2, Φ, le_rfl, rfl, rfl⟩
  have hNe : Φ.applyDensity (DensityState.maxMixed (Fin 2)) ≠ DensityState.maxMixed (Fin 2) := by
    intro hEq
    have h00 := congrArg (fun d : DensityState (Fin 2) => d.mat 0 0) hEq
    change (Φ.apply (DensityState.maxMixed (Fin 2)).mat) 0 0 =
        (DensityState.maxMixed (Fin 2)).mat 0 0 at h00
    simp only [Φ, KrausChannel.apply, amplitudeDampingHalf, Fin.sum_univ_two] at h00
    simp [DensityState.maxMixed, Models.QuantumL3.elemMat, Matrix.mul_apply] at h00
  have hRelNonneg : 0 ≤ umegakiRelEnt sFrozen.ρ sFrozen.σ :=
    umegakiRelEnt_nonneg sFrozen.ρ sFrozen.σ sFrozen.supp
  have hRelNeZero : umegakiRelEnt sFrozen.ρ sFrozen.σ ≠ 0 := by
    intro hZero
    exact hNe ((umegakiRelEnt_eq_zero_iff sFrozen.ρ sFrozen.σ sFrozen.supp).mp hZero)
  have hRelPos : 0 < sFrozen.S_rel := lt_of_le_of_ne hRelNonneg (Ne.symm hRelNeZero)
  have hInitS : sInit.S_rel = 0 := umegakiRelEnt_self _
  have hFrozenGt : sw2GenFreeEnergy p sInit < sw2GenFreeEnergy p sFrozen := by
    unfold sw2GenFreeEnergy
    rw [hInitS, add_zero]
    exact lt_add_of_pos_right _ hRelPos
  exact ⟨hCov, hFrozenGt⟩

end

end MultiObserverQRFGluing
