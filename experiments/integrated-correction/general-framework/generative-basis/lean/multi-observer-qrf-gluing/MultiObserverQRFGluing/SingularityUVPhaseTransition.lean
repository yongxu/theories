import MultiObserverQRFGluing.RelationalBackreactionDynamics
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Singularity UV Phase Transition & Quotient Breakdown (`MultiObserverQRFGluing.SingularityUVPhaseTransition`)

Formalizes Pillar 2 (UV Capacity Floor, Caustic Obstruction, Smooth Quotient Breakdown &
Micro-Relational Continuation) for finite-capacity relational QRF gravity:

1. **Mesoscopic Window & UV Capacity Floor (`SW2MesoscopicWindow`, `sw2AreaFloor`):**
   With `eta_S > 0`, `hbar > 0`, and `G = 1 / (4 * hbar * eta_S)`, the minimal UV area floor is
   `A_min = 1 / eta_S = 4 * hbar * G > 0` (`l_P = √A_min > 0`), embedded in the mesoscopic window
   `l_P(eta_S) < dx < L_curv`.
2. **Caustic Obstruction (`sw2_uv_capacity_floor_forbids_sharp_caustic`):**
   Under the area-expansion uncertainty relation `dA * dtheta ≥ hbar * G > 0` and finite UV
   angular capacity `dtheta ≤ 1 / 4` (with `dA ≤ A_mean`), sharp deterministic caustics (`A_mean = 0`
   or `dA = 0`) are forbidden, forcing `A_min ≤ dA ≤ A_mean` and order-1 relative fluctuations
   `1 ≤ dA / A_mean` at the UV bounce.
3. **Micro-Relational Continuation Beyond Quotient Breakdown
   (`sw2_micro_relational_continuation_beyond_quotient_breakdown`):**
   Bridging to `Becoming.Kernel.Modal.Closed` and `Becoming.Kernel.Modal.Gfp`, finite-dimensional
   CPTP/unitary relational evolution stays `Closed`, deadlock-free, and `Gfp`-viable past the UV
   bounce state `sBounce` where the smooth classical quotient (`dA < (1/2) * A_exp`) fails.
4. **Classical Limit (`sw2_classical_limit_recovers_caustic_floor_zero`):**
   As `eta_S → ∞` (`Filter.atTop`) or `hbar → 0` (`nhds 0`), both the UV area floor `1 / eta_S =
   4 * hbar * G` and Planck length `l_P` converge to `0`, and at `hbar = 0` (or `G = 0`) sharp
   caustics `(A_mean = 0, dA = 0)` become admissible.
5. **Non-Overclaim `ParamIndep` Lock (`sw2_uv_phase_transition_cannot_entail_4d_bh_evaporation`):**
   Via `Becoming.Kernel.Modal.ParamIndep`, finite-capacity UV bounce laws never entail full 4D
   black-hole evaporation unitarity or Page-curve resolution.

**Explicit Scope & Limitations (`Not proved`):**
- Does not establish full 4D non-perturbative quantum gravity, 4D black-hole evaporation
  unitarity, or continuum diffeomorphism-invariant semiclassical gravity.
- Finite-horizon bounce trajectories never certify global eternal smoothness (`验 ⊭`), and
  descriptive phase-transition laws never entail normative orientation (`独 ⊭`).
-/

namespace MultiObserverQRFGluing

open Becoming
open Becoming.Kernel.Modal
open QuantumOperatorLayer
open Filter
open scoped Matrix Topology

noncomputable section

/-! ## Section 1: UV Area Floor, Planck Length & Mesoscopic Window -/

/-- UV area capacity floor `A_min = 1 / eta_S`. -/
def sw2AreaFloor (p : SW2FiniteCapacityParams) : ℝ :=
  1 / p.eta_S

theorem sw2_areaFloor_pos (p : SW2FiniteCapacityParams) : 0 < sw2AreaFloor p :=
  one_div_pos.mpr p.hEta

theorem sw2_areaFloor_eq_four_hbar_G (p : SW2FiniteCapacityParams) :
    sw2AreaFloor p = 4 * p.hbar * p.newtonG := by
  unfold sw2AreaFloor SW2FiniteCapacityParams.newtonG
  have hHbarNe : p.hbar ≠ 0 := ne_of_gt p.hHbar
  have hEtaNe : p.eta_S ≠ 0 := ne_of_gt p.hEta
  field_simp [hHbarNe, hEtaNe]

/-- Emergent Planck length `l_P(eta_S) = √(1 / eta_S)`. -/
def sw2PlanckLength (p : SW2FiniteCapacityParams) : ℝ :=
  Real.sqrt (sw2AreaFloor p)

theorem sw2_planckLength_pos (p : SW2FiniteCapacityParams) : 0 < sw2PlanckLength p :=
  Real.sqrt_pos.mpr (sw2_areaFloor_pos p)

theorem sw2_planckLength_sq (p : SW2FiniteCapacityParams) :
    sw2PlanckLength p ^ 2 = sw2AreaFloor p :=
  Real.sq_sqrt (le_of_lt (sw2_areaFloor_pos p))

/-- Mesoscopic validity window `l_P(eta_S) < dx < L_curv`. -/
def SW2MesoscopicWindow (p : SW2FiniteCapacityParams) (dx L_curv : ℝ) : Prop :=
  sw2PlanckLength p < dx ∧ dx < L_curv

theorem sw2_mesoscopicWindow_inhabited (p : SW2FiniteCapacityParams) :
    ∃ dx L_curv : ℝ, SW2MesoscopicWindow p dx L_curv ∧ sw2AreaFloor p < dx ^ 2 := by
  let lp := sw2PlanckLength p
  have hLp : 0 < lp := sw2_planckLength_pos p
  refine ⟨2 * lp, 4 * lp, ⟨by linarith, by linarith⟩, ?_⟩
  have hSq : lp ^ 2 = sw2AreaFloor p := sw2_planckLength_sq p
  nlinarith [sw2_areaFloor_pos p]

/-! ## Section 2: Uncertainty Relation & Sharp Caustic Obstruction -/

set_option genSizeOfSpec false in
/-- Conjugate area-expansion state `(A_mean, dA, dtheta)` obeying `dA * dtheta ≥ hbar * G`. -/
structure SW2ConjugateAreaState (p : SW2FiniteCapacityParams) where
  A_mean : ℝ
  dA : ℝ
  dtheta : ℝ
  hA : 0 ≤ A_mean
  hdA : 0 ≤ dA
  hdTheta : 0 ≤ dtheta
  hUncert : p.hbar * p.newtonG ≤ dA * dtheta

/-- **UV Capacity Floor Forbids Sharp Caustics (`sw2_uv_capacity_floor_forbids_sharp_caustic`):**
Under `dA * dtheta ≥ hbar * G > 0`:
1. `0 < A_min = 4 * hbar * G`.
2. Neither `dA` nor `dtheta` can vanish (`0 < dA ∧ 0 < dtheta`), forbidding zero-uncertainty
   deterministic caustics.
3. Under nonnegative-area fluctuation `dA ≤ A_mean` and UV angular capacity `dtheta ≤ 1 / 4`,
   `A_min ≤ dA ≤ A_mean` (so sharp caustic `A_mean = 0` is impossible).
4. At the UV bounce `A_mean = A_min`, `1 ≤ dA / A_mean` (`O(1)` smooth-quotient breakdown). -/
theorem sw2_uv_capacity_floor_forbids_sharp_caustic (p : SW2FiniteCapacityParams)
    (s : SW2ConjugateAreaState p) :
    (0 < sw2AreaFloor p ∧ sw2AreaFloor p = 4 * p.hbar * p.newtonG) ∧
    (0 < s.dA ∧ 0 < s.dtheta) ∧
    (s.dA ≤ s.A_mean → s.dtheta ≤ (1 / 4 : ℝ) →
      sw2AreaFloor p ≤ s.dA ∧ sw2AreaFloor p ≤ s.A_mean ∧ s.A_mean ≠ 0) ∧
    (s.dA ≤ s.A_mean → s.dtheta ≤ (1 / 4 : ℝ) → s.A_mean = sw2AreaFloor p →
      1 ≤ s.dA / s.A_mean) := by
  have hFloorPos : 0 < sw2AreaFloor p := sw2_areaFloor_pos p
  have hFloorEq : sw2AreaFloor p = 4 * p.hbar * p.newtonG := sw2_areaFloor_eq_four_hbar_G p
  have hProdPos : 0 < p.hbar * p.newtonG := mul_pos p.hHbar (sw2_newtonG_pos p)
  have hdAPos : 0 < s.dA := by
    by_contra hLe
    have hZero : s.dA = 0 := le_antisymm (not_lt.mp hLe) s.hdA
    have hU := s.hUncert
    rw [hZero, zero_mul] at hU
    linarith
  have hdThetaPos : 0 < s.dtheta := by
    by_contra hLe
    have hZero : s.dtheta = 0 := le_antisymm (not_lt.mp hLe) s.hdTheta
    have hU := s.hUncert
    rw [hZero, mul_zero] at hU
    linarith
  have hFloorBound : s.dA ≤ s.A_mean → s.dtheta ≤ (1 / 4 : ℝ) →
      sw2AreaFloor p ≤ s.dA ∧ sw2AreaFloor p ≤ s.A_mean ∧ s.A_mean ≠ 0 := by
    intro hFluct hCap
    have hMul : s.dA * s.dtheta ≤ s.dA * (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left hCap s.hdA
    have hdAGe : sw2AreaFloor p ≤ s.dA := by
      rw [hFloorEq]
      linarith [s.hUncert, hMul]
    have hMeanGe : sw2AreaFloor p ≤ s.A_mean := le_trans hdAGe hFluct
    exact ⟨hdAGe, hMeanGe, ne_of_gt (lt_of_lt_of_le hFloorPos hMeanGe)⟩
  have hRelBounce : s.dA ≤ s.A_mean → s.dtheta ≤ (1 / 4 : ℝ) →
      s.A_mean = sw2AreaFloor p → 1 ≤ s.dA / s.A_mean := by
    intro hFluct hCap hAtFloor
    have hB := (hFloorBound hFluct hCap).1
    rw [← hAtFloor] at hB
    exact (one_le_div (lt_of_lt_of_le hFloorPos (by rw [hAtFloor]))).mpr hB
  exact ⟨⟨hFloorPos, hFloorEq⟩, ⟨hdAPos, hdThetaPos⟩, hFloorBound, hRelBounce⟩

/-! ## Section 3: Micro-Relational Continuation Beyond Quotient Breakdown -/

/-- Positive-definite finite-capacity qubit area observable `diag(A_min, 2 * A_min)`. -/
noncomputable def sw2AreaOp (p : SW2FiniteCapacityParams) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![((sw2AreaFloor p : ℝ) : ℂ), ((2 * sw2AreaFloor p : ℝ) : ℂ)]

theorem sw2_areaOp_sub_floor_psd (p : SW2FiniteCapacityParams) :
    IsPosSemidef (sw2AreaOp p - ((sw2AreaFloor p : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hEq : sw2AreaOp p - ((sw2AreaFloor p : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![((0 : ℝ) : ℂ), ((sw2AreaFloor p : ℝ) : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sw2AreaOp] <;> ring
  rw [hEq]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro v
    simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.ofReal_zero, zero_mul, mul_zero, zero_add, Complex.add_re]
    have hTerm : (star (v 1) * (((sw2AreaFloor p : ℝ) : ℂ) * v 1)).re =
        sw2AreaFloor p * (star (v 1) * v 1).re := by
      rw [mul_left_comm, Complex.re_ofReal_mul]
    have hSqNonneg : 0 ≤ (star (v 1) * v 1).re := by
      simp [Complex.mul_re]
      positivity
    rw [hTerm]
    exact mul_nonneg (le_of_lt (sw2_areaFloor_pos p)) hSqNonneg

theorem sw2_areaOp_expectation_ge_floor (p : SW2FiniteCapacityParams) (ρ : DensityState (Fin 2)) :
    sw2AreaFloor p ≤ (sw2AreaOp p * ρ.mat).trace.re := by
  have hNonneg : 0 ≤ ((sw2AreaOp p - ((sw2AreaFloor p : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      ρ.mat).trace.re :=
    (sw2_areaOp_sub_floor_psd p).trace_mul_nonneg ρ.psd
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    Complex.sub_re, Complex.re_ofReal_mul, ρ.trace_re, mul_one] at hNonneg
  linarith

set_option genSizeOfSpec false in
/-- Micro-relational UV bounce state pairing a finite-capacity density matrix `ρ` with area
uncertainty `dA`. -/
structure SW2MicroBounceState where
  ρ : DensityState (Fin 2)
  dA : ℝ
  hdA : 0 ≤ dA

/-- Expectation value `⟨A⟩ = Re Tr(A_op * ρ)`. -/
def SW2MicroBounceState.areaExp (p : SW2FiniteCapacityParams) (s : SW2MicroBounceState) : ℝ :=
  (sw2AreaOp p * s.ρ.mat).trace.re

/-- Smooth classical quotient regime `dA < (1 / 2) * ⟨A⟩` (breaks down when `dA ~ O(⟨A⟩)`). -/
def sw2SmoothQuotientValid (p : SW2FiniteCapacityParams) (s : SW2MicroBounceState) : Prop :=
  s.dA < (1 / 2 : ℝ) * s.areaExp p

/-- Physical UV capacity viability `A_min ≤ ⟨A⟩ ∧ A_min ≤ dA`. -/
def sw2MicroUVFloorLive (p : SW2FiniteCapacityParams) (s : SW2MicroBounceState) : Prop :=
  sw2AreaFloor p ≤ s.areaExp p ∧ sw2AreaFloor p ≤ s.dA

/-- Micro-relational CPTP/unitary continuation step on `SW2MicroBounceState`. -/
def sw2MicroCPTPStep (s₁ s₂ : SW2MicroBounceState) : Prop :=
  ∃ (k : ℕ) (Φ : KrausChannel (Fin k) (Fin 2) (Fin 2)),
    s₂.ρ = Φ.applyDensity s₁.ρ ∧ s₁.dA ≤ s₂.dA

/-- **Micro-Relational Continuation Beyond Quotient Breakdown
(`sw2_micro_relational_continuation_beyond_quotient_breakdown`):**
1. `sw2MicroCPTPStep` is deadlock-free (`∀ s, ∃ s', sw2MicroCPTPStep s s'`).
2. `sw2MicroUVFloorLive p` is `Becoming.Kernel.Modal.Closed` under `sw2MicroCPTPStep`.
3. Every live state lies in `Becoming.Kernel.Modal.Gfp (guardBoxOp sw2MicroCPTPStep (sw2MicroUVFloorLive p))`.
4. At the concrete UV bounce state `sBounce` (`ρ = ket0Qubit`, `dA = A_min`), the smooth
   quotient fails (`¬ sw2SmoothQuotientValid p sBounce`), yet `sBounce` lies in `Gfp` and steps
   via the nontrivial unitary bounce `su2Exp pauliX (π / 4)` to `sNext` preserving
   `sw2MicroUVFloorLive p`. -/
theorem sw2_micro_relational_continuation_beyond_quotient_breakdown
    (p : SW2FiniteCapacityParams) :
    (∀ s, ∃ s', sw2MicroCPTPStep s s') ∧
    Closed sw2MicroCPTPStep (sw2MicroUVFloorLive p) ∧
    (∀ s, sw2MicroUVFloorLive p s →
      Gfp (guardBoxOp sw2MicroCPTPStep (sw2MicroUVFloorLive p)) s) ∧
    (∃ sBounce sNext,
      ¬ sw2SmoothQuotientValid p sBounce ∧
      sw2MicroUVFloorLive p sBounce ∧
      Gfp (guardBoxOp sw2MicroCPTPStep (sw2MicroUVFloorLive p)) sBounce ∧
      sw2MicroCPTPStep sBounce sNext ∧
      sw2MicroUVFloorLive p sNext) := by
  have hDeadlock : ∀ s, ∃ s', sw2MicroCPTPStep s s' := by
    intro s
    let idCh : KrausChannel (Fin 1) (Fin 2) (Fin 2) := unitaryKrausChannel 1 (by simp)
    refine ⟨s, 1, idCh, ?_, le_rfl⟩
    apply DensityState.ext
    change s.ρ.mat = idCh.apply s.ρ.mat
    simp [idCh, KrausChannel.apply, unitaryKrausChannel]
  have hClosed : Closed sw2MicroCPTPStep (sw2MicroUVFloorLive p) := by
    intro s₁ ⟨_, hdA₁⟩ s₂ ⟨_, _, _, hdALe⟩
    exact ⟨sw2_areaOp_expectation_ge_floor p s₂.ρ, le_trans hdA₁ hdALe⟩
  have hGfp : ∀ s, sw2MicroUVFloorLive p s →
      Gfp (guardBoxOp sw2MicroCPTPStep (sw2MicroUVFloorLive p)) s := by
    intro s hs
    have hPost : PostFixed (guardBoxOp sw2MicroCPTPStep (sw2MicroUVFloorLive p))
        (sw2MicroUVFloorLive p) :=
      (postFixed_guardBoxOp_iff sw2MicroCPTPStep (sw2MicroUVFloorLive p)
        (sw2MicroUVFloorLive p)).mpr ⟨fun _ h => h, hClosed⟩
    exact gfp_greatest hPost s hs
  -- Concrete UV bounce witness at minimal area eigenstate ket0Qubit
  let sBounce : SW2MicroBounceState :=
    { ρ := ket0Qubit
      dA := sw2AreaFloor p
      hdA := le_of_lt (sw2_areaFloor_pos p) }
  have hBounceExp : sBounce.areaExp p = sw2AreaFloor p := by
    unfold SW2MicroBounceState.areaExp sw2AreaOp
    change (Matrix.diagonal ![((sw2AreaFloor p : ℝ) : ℂ), ((2 * sw2AreaFloor p : ℝ) : ℂ)] *
      ket0Qubit.mat).trace.re = sw2AreaFloor p
    simp [Matrix.trace, Fin.sum_univ_two, ket0Qubit, DensityState.pure, Matrix.mul_apply]
  have hQuotFail : ¬ sw2SmoothQuotientValid p sBounce := by
    unfold sw2SmoothQuotientValid
    rw [hBounceExp]
    linarith [sw2_areaFloor_pos p]
  have hBounceLive : sw2MicroUVFloorLive p sBounce :=
    ⟨sw2_areaOp_expectation_ge_floor p sBounce.ρ, le_rfl⟩
  let U_bounce : Matrix (Fin 2) (Fin 2) ℂ := su2Exp pauliX (Real.pi / 4)
  have hU_unit : IsUnitary U_bounce := su2Exp_isUnitary pauliX_isHermitian pauliX_sq (Real.pi / 4)
  let Φ_bounce : KrausChannel (Fin 1) (Fin 2) (Fin 2) := unitaryKrausChannel U_bounce hU_unit.1
  let sNext : SW2MicroBounceState :=
    { ρ := Φ_bounce.applyDensity sBounce.ρ
      dA := sw2AreaFloor p
      hdA := le_of_lt (sw2_areaFloor_pos p) }
  have hStepBounce : sw2MicroCPTPStep sBounce sNext := ⟨1, Φ_bounce, rfl, le_rfl⟩
  have hNextLive : sw2MicroUVFloorLive p sNext := hClosed sBounce hBounceLive sNext hStepBounce
  exact ⟨hDeadlock, hClosed, hGfp,
    ⟨sBounce, sNext, hQuotFail, hBounceLive, hGfp sBounce hBounceLive, hStepBounce, hNextLive⟩⟩

/-! ## Section 4: Classical Limit & Non-Overclaim `ParamIndep` Lock -/

/-- **Classical Limit Recovers Zero Floor & Sharp Caustics (`sw2_classical_limit_recovers_caustic_floor_zero`):**
1. As UV capacity `eta_S → ∞`, `1 / eta_S → 0` and Planck length `√(1 / eta_S) → 0`.
2. As `hbar → 0` at fixed `G`, both `4 * hbar * G → 0` and `hbar * G → 0`.
3. At exact classical `hbar = 0`, the area floor vanishes (`4 * 0 * G = 0`) and a sharp
   deterministic caustic `(A_mean = 0, dA = 0, dtheta = 0)` obeys `0 * G ≤ dA * dtheta`. -/
theorem sw2_classical_limit_recovers_caustic_floor_zero (G : ℝ) :
    Tendsto (fun eta : ℝ => 1 / eta) atTop (nhds 0) ∧
    Tendsto (fun eta : ℝ => Real.sqrt (1 / eta)) atTop (nhds 0) ∧
    Tendsto (fun h : ℝ => 4 * h * G) (nhds 0) (nhds 0) ∧
    Tendsto (fun h : ℝ => h * G) (nhds 0) (nhds 0) ∧
    ((4 * (0 : ℝ) * G = 0) ∧ ((0 : ℝ) * G ≤ (0 : ℝ) * (0 : ℝ))) := by
  have hInv : Tendsto (fun eta : ℝ => 1 / eta) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hSqrt : Tendsto (fun eta : ℝ => Real.sqrt (1 / eta)) atTop (nhds 0) := by
    have hc : ContinuousAt Real.sqrt 0 := Real.continuous_sqrt.continuousAt
    have hComp := hc.tendsto.comp hInv
    simpa [Function.comp_def, Real.sqrt_zero] using hComp
  have h4hG : Tendsto (fun h : ℝ => 4 * h * G) (nhds 0) (nhds 0) := by
    have hMul : Tendsto (fun h : ℝ => 4 * h * G) (nhds 0) (nhds (4 * 0 * G)) :=
      ((tendsto_id.const_mul 4).mul_const G)
    simpa using hMul
  have hhG : Tendsto (fun h : ℝ => h * G) (nhds 0) (nhds 0) := by
    have hMul : Tendsto (fun h : ℝ => h * G) (nhds 0) (nhds (0 * G)) :=
      tendsto_id.mul_const G
    simpa using hMul
  exact ⟨hInv, hSqrt, h4hG, hhG, ⟨by ring, by norm_num⟩⟩

section UVPhaseTransitionNonOverclaim

set_option genSizeOfSpec false in
/-- Configuration bundling finite-capacity UV bounce, mesoscopic window, and relational
continuation laws. -/
structure SW2UVPhaseTransitionConfig where
  params : SW2FiniteCapacityParams
  dx : ℝ
  L_curv : ℝ
  windowHolds : SW2MesoscopicWindow params dx L_curv

def sw2CanonicalUVParams : SW2FiniteCapacityParams where
  hbar := 1
  hHbar := zero_lt_one
  eta_S := 1
  hEta := zero_lt_one

def sw2CanonicalUVConfig : SW2UVPhaseTransitionConfig where
  params := sw2CanonicalUVParams
  dx := 2 * sw2PlanckLength sw2CanonicalUVParams
  L_curv := 4 * sw2PlanckLength sw2CanonicalUVParams
  windowHolds := ⟨by linarith [sw2_planckLength_pos sw2CanonicalUVParams],
    by linarith [sw2_planckLength_pos sw2CanonicalUVParams]⟩

/-- Joint UV phase-transition law uniting caustic obstruction, micro `Gfp` continuation beyond
smooth quotient breakdown, and classical-limit recovery. -/
def SW2UVPhaseTransitionLaw (cfg : SW2UVPhaseTransitionConfig) : Prop :=
  SW2MesoscopicWindow cfg.params cfg.dx cfg.L_curv ∧
  (∀ s : SW2ConjugateAreaState cfg.params, s.dA ≤ s.A_mean → s.dtheta ≤ (1 / 4 : ℝ) →
    sw2AreaFloor cfg.params ≤ s.A_mean) ∧
  (∃ sBounce sNext,
    ¬ sw2SmoothQuotientValid cfg.params sBounce ∧
    sw2MicroUVFloorLive cfg.params sBounce ∧
    Gfp (guardBoxOp sw2MicroCPTPStep (sw2MicroUVFloorLive cfg.params)) sBounce ∧
    sw2MicroCPTPStep sBounce sNext ∧
    sw2MicroUVFloorLive cfg.params sNext)

theorem sw2_uvPhaseTransitionLaw_holds (cfg : SW2UVPhaseTransitionConfig) :
    SW2UVPhaseTransitionLaw cfg := by
  refine ⟨cfg.windowHolds, ?_, (sw2_micro_relational_continuation_beyond_quotient_breakdown cfg.params).2.2.2⟩
  intro s hs1 hs2
  exact ((sw2_uv_capacity_floor_forbids_sharp_caustic cfg.params s).2.2.1 hs1 hs2).2.1

theorem sw2_uvPhaseTransitionLaw_inhabited :
    SW2UVPhaseTransitionLaw sw2CanonicalUVConfig :=
  sw2_uvPhaseTransitionLaw_holds sw2CanonicalUVConfig

set_option genSizeOfSpec false in
/-- External specification for full 4D black-hole evaporation unitarity & Page-curve resolution. -/
structure SW2FourDBHEvapSpec where
  blackHoleMass : ℝ
  evaporationUnitarilyResolved : Prop

def sw2Unproved4DBHEvap : SW2FourDBHEvapSpec where
  blackHoleMass := 1
  evaporationUnitarilyResolved := False

def SW2UVLawWith4DBHEvap (cfg : SW2UVPhaseTransitionConfig)
    (_ : SW2FourDBHEvapSpec) : Prop :=
  SW2UVPhaseTransitionLaw cfg

def SW2FourDBHEvapCertified (spec : SW2FourDBHEvapSpec) : Prop :=
  spec.evaporationUnitarilyResolved

/-- **Non-Overclaim `ParamIndep` Lock (`sw2_uv_phase_transition_cannot_entail_4d_bh_evaporation`):**
Via `Becoming.Kernel.Modal.ParamIndep`, finite-capacity UV bounce & quotient-breakdown continuation
laws never entail full 4D black-hole evaporation unitarity. -/
theorem sw2_uv_phase_transition_cannot_entail_4d_bh_evaporation
    (spec : SW2FourDBHEvapSpec) :
    ParamIndep SW2UVLawWith4DBHEvap ∧
    ¬ ∀ cfg s, SW2UVLawWith4DBHEvap cfg s → SW2FourDBHEvapCertified s := by
  have hInd : ParamIndep SW2UVLawWith4DBHEvap := fun _ _ _ h => h
  have hWit : SW2UVLawWith4DBHEvap sw2CanonicalUVConfig spec :=
    sw2_uvPhaseTransitionLaw_inhabited
  have hFail : ¬ SW2FourDBHEvapCertified sw2Unproved4DBHEvap := id
  exact ⟨hInd, hInd.cannot_entail
    (d := sw2CanonicalUVConfig) (v := spec) (v₀ := sw2Unproved4DBHEvap) hWit hFail⟩

end UVPhaseTransitionNonOverclaim

end

end MultiObserverQRFGluing
