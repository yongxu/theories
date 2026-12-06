import InfiniteDimOperational.InfiniteDimNoBroadcasting
import InfiniteDimOperational.ExergyWillemsBridge
import OperationalSpace.InfiniteDim
import QuantumOperatorLayer.QuantumOperatorBase
import QuantumOperatorLayer.PartialTrace
import QuantumOperatorLayer.IncompatibleObservables
import QuantumOperatorLayer.BellBlindness
import QuantumOnticFoundations.ObjectiveCollapseBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Spatial Collapse, `ℓ²(ℕ, ℂ)` Pointer Dephasing & Relativistic Microcausality

Pillar 3 of `QuantumDeepFoundations` (`CFP7`). Advances `CFP6`'s `ObjectiveCollapseBounds` and
joins directly to `WH1` (`InfiniteDimOperational`) and `QuantumOperatorLayer.BellBlindness` across
three coupled layers:

1. **Coupled Continuous-Space CSL / Lindblad Moment Dynamics (`SpatialCSLParams`):**
   Unifies spatial off-diagonal coherence damping
   `spatialCollapseRate p = p.lam * (1 - Real.exp (-(p.dx ^ 2) / (4 * p.rC ^ 2)))`
   and coupled Lindblad kinetic-energy heating power
   `spatialHeatingPower p = p.hbar ^ 2 * p.lam / (4 * p.m * p.rC ^ 2)`
   under one shared `(lam, rC, m, hbar, dx)` parameter structure—resolving `CFP6`'s decoupled
   heating-formula limitation. Proves positivity, monotonicity in `(lam, dx)`, anti-monotonicity in
   `rC`, coupled free-CSL position/momentum variance evolution (`cslMomentumVar`,
   `cslPositionVar`, `cslKineticEnergy`), the exact ratio identity eliminating `lam` in favor of
   interferometric visibility and calorimetric power `(vObs, PObs)`, and joint falsification bounds
   on `lam`.
2. **Direct `WH1` (`InfiniteDimOperational`) Bridge on `ℓ²(ℕ, ℂ)`:**
   Constructs the self-adjoint spatial parity involution `spatialModeFlip0` on `L2Nat := ℓ²(ℕ, ℂ)`
   and the unital completely positive spatial pointer-dephasing map `spatialDephaseHeis p t ht` on
   `BoundedOpL2 := B(ℓ²(ℕ, ℂ))`, lifting via `UnitalPositiveMap.pullbackUnitMap` to
   `spatialDephaseMap` on `cstarBaseNormSpace BoundedOpL2`. Proves exact `exp(-Γ t)` coherence
   decay and `baseDist` drift `(1 - exp(-Γ t)) / 2` for `l2PlusVec`, pointer invariance on every
   `l2BasisVec n`, contraction under `boundedOpL2_unital_positive_baseDist_dpi`, a zero-supply
   `OperationalSpace.Willems.RelDissipative` open system, and direct contrast between
   `l2Nat_no_broadcasting_witness` and `l2Nat_orthogonal_broadcasting_witness`.
3. **Algebraic Relativistic Microcausality (`MicrocausalityNet`) & Boundary Walls:**
   Formalizes an isotone net of local matrix `StarSubalgebra`s over causal regions with a
   symmetric, irreflexive, downward-monotone `Spacelike` relation obeying `[A, B] = 0` for
   spacelike-localized observables. Proves exact spacelike no-signaling (`Φ.adjoint B = B` and
   invariant expectation `Tr(Φ(ρ) B) = Tr(ρ B)`) for arbitrary local CPTP `KrausChannel`s,
   refutes instantaneous spacelike collapse signaling (`Microcausality` ∧
   `NoInstantaneousCollapseSignaling`), constructs the concrete `bipartiteDiamondNet` witness
   showing spacelike commutativity permits CHSH-violating `bellPhiPlus` correlations (`2√2 > 2`)
   while forbidding signaling, and proves the empirical undetectability window
   (`spatial_csl_undetectability_window`: for any `(ε_v, ε_P) > 0`, positive `(lam, rC)` falls
   simultaneously below both visibility and calorimetric detection thresholds).

**Explicit Scope & Limitations (Rule 2):** Relativistic microcausality is formalized for isotone
nets of finite-dimensional matrix `StarSubalgebra`s (`MicrocausalityNet`); continuous-spectrum
Wightman/Haag–Kastler Type III local von Neumann nets are not formalized here, and finite-precision
visibility and calorimetric experiments leave arbitrarily small positive `(lam, rC)` inside the
empirical undetectability window (`spatial_csl_undetectability_window`).
-/

namespace QuantumDeepFoundations

open scoped Matrix Kronecker BigOperators
open InfiniteDimOperational
open OperationalSpace
open OperationalSpace.Willems
open QuantumOperatorLayer
open QuantumOnticFoundations

/-! ## Section 1: Coupled Continuous-Space CSL / Lindblad Moment Dynamics -/

set_option genSizeOfSpec false in
/-- Coupled continuous-space CSL parameter tuple `(lam, rC, m, hbar, dx)` governing both spatial
off-diagonal coherence damping and Lindblad kinetic-energy heating. -/
structure SpatialCSLParams where
  lam : ℝ
  hlam : 0 < lam
  rC : ℝ
  hrC : 0 < rC
  m : ℝ
  hm : 0 < m
  hbar : ℝ
  hhbar : 0 < hbar
  dx : ℝ

/-- Spatial off-diagonal coherence damping rate `λ * (1 - exp(-Δx² / (4 r_C²)))`. -/
noncomputable def spatialCollapseRate (p : SpatialCSLParams) : ℝ :=
  p.lam * (1 - Real.exp (-(p.dx ^ 2) / (4 * p.rC ^ 2)))

/-- Coupled Lindblad kinetic-energy heating power `ℏ² λ / (4 m r_C²)`. -/
noncomputable def spatialHeatingPower (p : SpatialCSLParams) : ℝ :=
  p.hbar ^ 2 * p.lam / (4 * p.m * p.rC ^ 2)

/-- Coupled Lindblad momentum variance `⟨p²⟩(t) = varP0 + (ℏ² λ / (2 r_C²)) t`. -/
noncomputable def cslMomentumVar (p : SpatialCSLParams) (varP0 t : ℝ) : ℝ :=
  varP0 + (p.hbar ^ 2 * p.lam / (2 * p.rC ^ 2)) * t

/-- Coupled Lindblad kinetic energy `⟨p²/(2m)⟩(t) = E0 + spatialHeatingPower p * t`. -/
noncomputable def cslKineticEnergy (p : SpatialCSLParams) (E0 t : ℝ) : ℝ :=
  E0 + spatialHeatingPower p * t

/-- Coupled free + CSL position variance
`⟨x²⟩(t) = varX0 + (covXP0 / m) t + (varP0 / m²) t² + (ℏ² λ / (6 m² r_C²)) t³`. -/
noncomputable def cslPositionVar (p : SpatialCSLParams) (varX0 covXP0 varP0 t : ℝ) : ℝ :=
  varX0 + (covXP0 / p.m) * t + (varP0 / p.m ^ 2) * t ^ 2 +
    (p.hbar ^ 2 * p.lam / (6 * p.m ^ 2 * p.rC ^ 2)) * t ^ 3

theorem spatialCollapseRate_nonneg (p : SpatialCSLParams) :
    0 ≤ spatialCollapseRate p := by
  unfold spatialCollapseRate
  have hexp_le : Real.exp (-(p.dx ^ 2) / (4 * p.rC ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hnum : -(p.dx ^ 2) ≤ 0 := neg_nonpos.mpr (sq_nonneg p.dx)
    have hden : 0 ≤ 4 * p.rC ^ 2 := by positivity [p.hrC]
    exact div_nonpos_of_nonpos_of_nonneg hnum hden
  exact mul_nonneg p.hlam.le (sub_nonneg.mpr hexp_le)

theorem spatialCollapseRate_pos (p : SpatialCSLParams) (hdx : p.dx ≠ 0) :
    0 < spatialCollapseRate p := by
  unfold spatialCollapseRate
  have hsq : 0 < p.dx ^ 2 := sq_pos_of_ne_zero hdx
  have hden : 0 < 4 * p.rC ^ 2 := by positivity [p.hrC]
  have harg : -(p.dx ^ 2) / (4 * p.rC ^ 2) < 0 := by
    rw [neg_div, neg_lt_zero]
    exact div_pos hsq hden
  have hexp_lt : Real.exp (-(p.dx ^ 2) / (4 * p.rC ^ 2)) < 1 :=
    Real.exp_lt_one_iff.mpr harg
  exact mul_pos p.hlam (sub_pos.mpr hexp_lt)

theorem spatialCollapseRate_zero_dx (p : SpatialCSLParams) (hdx : p.dx = 0) :
    spatialCollapseRate p = 0 := by
  simp [spatialCollapseRate, hdx]

theorem spatialCollapseRate_lt_lam (p : SpatialCSLParams) :
    spatialCollapseRate p < p.lam := by
  unfold spatialCollapseRate
  have hexp_pos : 0 < Real.exp (-(p.dx ^ 2) / (4 * p.rC ^ 2)) := Real.exp_pos _
  have hlt : 1 - Real.exp (-(p.dx ^ 2) / (4 * p.rC ^ 2)) < 1 := by linarith
  calc
    p.lam * (1 - Real.exp (-(p.dx ^ 2) / (4 * p.rC ^ 2))) < p.lam * 1 :=
      mul_lt_mul_of_pos_left hlt p.hlam
    _ = p.lam := mul_one _

theorem spatialHeatingPower_pos (p : SpatialCSLParams) :
    0 < spatialHeatingPower p := by
  unfold spatialHeatingPower
  have hlam := p.hlam
  have hrC := p.hrC
  have hm := p.hm
  have hbar := p.hhbar
  positivity

theorem spatialHeatingPower_mono_lam (p₁ p₂ : SpatialCSLParams)
    (hrC : p₁.rC = p₂.rC) (hm : p₁.m = p₂.m) (hhbar : p₁.hbar = p₂.hbar)
    (hlam : p₁.lam ≤ p₂.lam) :
    spatialHeatingPower p₁ ≤ spatialHeatingPower p₂ := by
  unfold spatialHeatingPower
  rw [hrC, hm, hhbar]
  have hden : 0 < 4 * p₂.m * p₂.rC ^ 2 := by positivity [p₂.hm, p₂.hrC]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hlam (sq_nonneg p₂.hbar)) hden.le

theorem spatialHeatingPower_antimono_rC (p₁ p₂ : SpatialCSLParams)
    (hlam : p₁.lam = p₂.lam) (hm : p₁.m = p₂.m) (hhbar : p₁.hbar = p₂.hbar)
    (hrC : p₁.rC ≤ p₂.rC) :
    spatialHeatingPower p₂ ≤ spatialHeatingPower p₁ := by
  unfold spatialHeatingPower
  rw [hlam, hm, hhbar]
  have hnum : 0 ≤ p₂.hbar ^ 2 * p₂.lam := by positivity [p₂.hlam]
  have hden1 : 0 < 4 * p₂.m * p₁.rC ^ 2 := by positivity [p₂.hm, p₁.hrC]
  have hden_le : 4 * p₂.m * p₁.rC ^ 2 ≤ 4 * p₂.m * p₂.rC ^ 2 := by
    have hsq : p₁.rC ^ 2 ≤ p₂.rC ^ 2 :=
      pow_le_pow_left₀ p₁.hrC.le hrC 2
    linarith [mul_le_mul_of_nonneg_left hsq (by positivity [p₂.hm] : 0 ≤ 4 * p₂.m)]
  exact div_le_div_of_nonneg_left hnum hden1 hden_le

theorem spatialCollapseRate_mono_lam (p₁ p₂ : SpatialCSLParams)
    (hrC : p₁.rC = p₂.rC) (hdx : p₁.dx = p₂.dx) (hlam : p₁.lam ≤ p₂.lam) :
    spatialCollapseRate p₁ ≤ spatialCollapseRate p₂ := by
  unfold spatialCollapseRate
  rw [hrC, hdx]
  have hexp_le : Real.exp (-(p₂.dx ^ 2) / (4 * p₂.rC ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity [p₂.hrC])
  exact mul_le_mul_of_nonneg_right hlam (sub_nonneg.mpr hexp_le)

theorem spatialCollapseRate_mono_dx (p₁ p₂ : SpatialCSLParams)
    (hlam : p₁.lam = p₂.lam) (hrC : p₁.rC = p₂.rC)
    (hdx1 : 0 ≤ p₁.dx) (hdx : p₁.dx ≤ p₂.dx) :
    spatialCollapseRate p₁ ≤ spatialCollapseRate p₂ := by
  unfold spatialCollapseRate
  rw [hlam, hrC]
  have hsq : p₁.dx ^ 2 ≤ p₂.dx ^ 2 := pow_le_pow_left₀ hdx1 hdx 2
  have hden : 0 < 4 * p₂.rC ^ 2 := by positivity [p₂.hrC]
  have harg : -(p₂.dx ^ 2) / (4 * p₂.rC ^ 2) ≤ -(p₁.dx ^ 2) / (4 * p₂.rC ^ 2) :=
    div_le_div_of_nonneg_right (neg_le_neg hsq) hden.le
  have hexp : Real.exp (-(p₂.dx ^ 2) / (4 * p₂.rC ^ 2)) ≤
      Real.exp (-(p₁.dx ^ 2) / (4 * p₂.rC ^ 2)) :=
    Real.exp_le_exp.mpr harg
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hexp 1) p₂.hlam.le

theorem spatialCollapseRate_antimono_rC (p₁ p₂ : SpatialCSLParams)
    (hlam : p₁.lam = p₂.lam) (hdx : p₁.dx = p₂.dx) (hrC : p₁.rC ≤ p₂.rC) :
    spatialCollapseRate p₂ ≤ spatialCollapseRate p₁ := by
  unfold spatialCollapseRate
  rw [hlam, hdx]
  have hsq_rC : p₁.rC ^ 2 ≤ p₂.rC ^ 2 := pow_le_pow_left₀ p₁.hrC.le hrC 2
  have hden1 : 0 < 4 * p₁.rC ^ 2 := by positivity [p₁.hrC]
  have hden_le : 4 * p₁.rC ^ 2 ≤ 4 * p₂.rC ^ 2 := by linarith
  have hdiv : p₂.dx ^ 2 / (4 * p₂.rC ^ 2) ≤ p₂.dx ^ 2 / (4 * p₁.rC ^ 2) :=
    div_le_div_of_nonneg_left (sq_nonneg p₂.dx) hden1 hden_le
  have harg : -(p₂.dx ^ 2) / (4 * p₁.rC ^ 2) ≤ -(p₂.dx ^ 2) / (4 * p₂.rC ^ 2) := by
    rw [neg_div, neg_div]
    exact neg_le_neg hdiv
  have hexp : Real.exp (-(p₂.dx ^ 2) / (4 * p₁.rC ^ 2)) ≤
      Real.exp (-(p₂.dx ^ 2) / (4 * p₂.rC ^ 2)) :=
    Real.exp_le_exp.mpr harg
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hexp 1) p₂.hlam.le

/-- Coupled 2-Kraus pointer-dephasing collapse channel induced by `SpatialCSLParams` over duration `t`. -/
noncomputable def spatialCollapseChannel (p : SpatialCSLParams) (t : ℝ) (ht : 0 ≤ t) :
    KrausChannel (Fin 2) (Fin 2) (Fin 2) :=
  collapseChannel (spatialCollapseRate p) t (spatialCollapseRate_nonneg p) ht

theorem spatialCollapse_heatingDrift_eq (p : SpatialCSLParams) (t : ℝ) :
    collapseHeatingDrift p.hbar p.lam p.m p.rC t = spatialHeatingPower p * t := by
  unfold collapseHeatingDrift spatialHeatingPower
  ring

theorem cslKineticEnergy_eq_momentumVar_div (p : SpatialCSLParams) (varP0 t : ℝ) :
    cslKineticEnergy p (varP0 / (2 * p.m)) t = cslMomentumVar p varP0 t / (2 * p.m) := by
  unfold cslKineticEnergy cslMomentumVar spatialHeatingPower
  have hm : p.m ≠ 0 := p.hm.ne'
  have hrC : p.rC ≠ 0 := p.hrC.ne'
  field_simp [hm, hrC]
  ring

theorem spatialCollapse_visibility_and_heating (p : SpatialCSLParams) (t : ℝ) (ht : 0 ≤ t) :
    2 * ‖(collapseApply CausalFlowPhysics.ketPlusState (spatialCollapseRate p) t
        (spatialCollapseRate_nonneg p) ht).mat 0 1‖ =
      Real.exp (-(spatialCollapseRate p * t)) ∧
    cslKineticEnergy p 0 t = spatialHeatingPower p * t := by
  refine ⟨(collapse_visibility_eq_exp_neg (spatialCollapseRate p) t
    (spatialCollapseRate_nonneg p) ht).1, ?_⟩
  simp [cslKineticEnergy]

/-- Exact algebraic coupling identity between `spatialCollapseRate p` and `spatialHeatingPower p`. -/
theorem spatialCollapse_heating_coupling_identity (p : SpatialCSLParams) :
    p.hbar ^ 2 * spatialCollapseRate p =
      4 * p.m * p.rC ^ 2 * spatialHeatingPower p *
        (1 - Real.exp (-(p.dx ^ 2) / (4 * p.rC ^ 2))) := by
  unfold spatialCollapseRate spatialHeatingPower
  have hm : p.m ≠ 0 := p.hm.ne'
  have hrC : p.rC ≠ 0 := p.hrC.ne'
  field_simp [hm, hrC]

/-- Exact ratio identity eliminating `lam`: `spatialCollapseRate p / spatialHeatingPower p` depends
only on `(m, hbar, rC, dx)` and is completely independent of `lam`. -/
theorem spatialCSL_ratio_eliminates_lam (p : SpatialCSLParams) :
    spatialCollapseRate p / spatialHeatingPower p =
      4 * p.m * p.rC ^ 2 * (1 - Real.exp (-(p.dx ^ 2) / (4 * p.rC ^ 2))) / p.hbar ^ 2 := by
  unfold spatialCollapseRate spatialHeatingPower
  have hm : p.m ≠ 0 := p.hm.ne'
  have hrC : p.rC ≠ 0 := p.hrC.ne'
  have hbar : p.hbar ≠ 0 := p.hhbar.ne'
  have hlam : p.lam ≠ 0 := p.hlam.ne'
  field_simp [hm, hrC, hbar, hlam]

/-- Observable `(vObs, PObs)` ratio identity eliminating `lam` in favor of interferometric
visibility `vObs = exp(-spatialCollapseRate p * t)` and calorimetric heating power `PObs`. -/
theorem spatialCSL_observable_ratio_eliminates_lam (p : SpatialCSLParams) (t vObs PObs : ℝ)
    (ht : 0 < t) (hv : vObs = Real.exp (-(spatialCollapseRate p * t)))
    (hP : PObs = spatialHeatingPower p) :
    (-Real.log vObs / t) / PObs =
      4 * p.m * p.rC ^ 2 * (1 - Real.exp (-(p.dx ^ 2) / (4 * p.rC ^ 2))) / p.hbar ^ 2 := by
  have hrate : -Real.log vObs / t = spatialCollapseRate p := by
    rw [hv, Real.log_exp]
    have htne : t ≠ 0 := ht.ne'
    field_simp [htne]
  rw [hrate, hP]
  exact spatialCSL_ratio_eliminates_lam p

/-- Interferometric visibility lower bound `vObs ≤ exp(-spatialCollapseRate p * t)` caps `lam`. -/
theorem spatialCSL_lam_upper_bound_from_visibility (p : SpatialCSLParams) (t vObs : ℝ)
    (ht : 0 < t) (hv0 : 0 < vObs) (hv1 : vObs ≤ 1) (hdx : p.dx ≠ 0)
    (hvis : vObs ≤ Real.exp (-(spatialCollapseRate p * t))) :
    p.lam ≤ (-Real.log vObs / t) / (1 - Real.exp (-(p.dx ^ 2) / (4 * p.rC ^ 2))) := by
  have hrate := (collapse_rate_upper_bound_from_visibility
    (spatialCollapseRate p) t vObs ht hv0 hv1 hvis).2.1
  have hfac_pos : 0 < 1 - Real.exp (-(p.dx ^ 2) / (4 * p.rC ^ 2)) := by
    have hsq : 0 < p.dx ^ 2 := sq_pos_of_ne_zero hdx
    have hden : 0 < 4 * p.rC ^ 2 := by positivity [p.hrC]
    have harg : -(p.dx ^ 2) / (4 * p.rC ^ 2) < 0 := by
      rw [neg_div, neg_lt_zero]
      exact div_pos hsq hden
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr harg)
  rw [le_div_iff₀ hfac_pos]
  simpa only [spatialCollapseRate] using hrate

/-- Bulk calorimetric heating power upper bound `spatialHeatingPower p ≤ PObs` caps `lam`. -/
theorem spatialCSL_lam_upper_bound_from_heating (p : SpatialCSLParams) (PObs : ℝ)
    (hheat : spatialHeatingPower p ≤ PObs) :
    p.lam ≤ 4 * p.m * p.rC ^ 2 * PObs / p.hbar ^ 2 := by
  unfold spatialHeatingPower at hheat
  have hden : 0 < 4 * p.m * p.rC ^ 2 := by positivity [p.hm, p.hrC]
  have hbar_sq : 0 < p.hbar ^ 2 := sq_pos_of_ne_zero p.hhbar.ne'
  have hmul : p.hbar ^ 2 * p.lam ≤ PObs * (4 * p.m * p.rC ^ 2) := (div_le_iff₀ hden).mp hheat
  rw [le_div_iff₀ hbar_sq]
  linarith

/-- Joint interferometric-visibility + bulk-calorimetric falsification ceiling on `lam`, together
with refutation of any larger collapse rate exceeding either bound. -/
theorem spatialCSL_joint_falsification_bound (p : SpatialCSLParams) (t vObs PObs : ℝ)
    (ht : 0 < t) (hv0 : 0 < vObs) (hv1 : vObs ≤ 1) (hdx : p.dx ≠ 0)
    (hvis : vObs ≤ Real.exp (-(spatialCollapseRate p * t)))
    (hheat : spatialHeatingPower p ≤ PObs) :
    p.lam ≤ min ((-Real.log vObs / t) / (1 - Real.exp (-(p.dx ^ 2) / (4 * p.rC ^ 2))))
        (4 * p.m * p.rC ^ 2 * PObs / p.hbar ^ 2) ∧
    (∀ p₀ : SpatialCSLParams, p₀.rC = p.rC → p₀.m = p.m → p₀.hbar = p.hbar → p₀.dx = p.dx →
      min ((-Real.log vObs / t) / (1 - Real.exp (-(p.dx ^ 2) / (4 * p.rC ^ 2))))
        (4 * p.m * p.rC ^ 2 * PObs / p.hbar ^ 2) < p₀.lam →
      Real.exp (-(spatialCollapseRate p₀ * t)) < vObs ∨ PObs < spatialHeatingPower p₀) := by
  have hv_bd := spatialCSL_lam_upper_bound_from_visibility p t vObs ht hv0 hv1 hdx hvis
  have hh_bd := spatialCSL_lam_upper_bound_from_heating p PObs hheat
  refine ⟨le_min hv_bd hh_bd, fun p₀ hrC hm hhbar hdx_eq hgt => ?_⟩
  rcases min_lt_iff.mp hgt with hgt_v | hgt_h
  · left
    have hfac_pos : 0 < 1 - Real.exp (-(p.dx ^ 2) / (4 * p.rC ^ 2)) := by
      have hsq : 0 < p.dx ^ 2 := sq_pos_of_ne_zero hdx
      have hden : 0 < 4 * p.rC ^ 2 := by positivity [p.hrC]
      exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by rw [neg_div, neg_lt_zero]; exact div_pos hsq hden))
    have hrate_gt : -Real.log vObs / t < spatialCollapseRate p₀ := by
      unfold spatialCollapseRate
      rw [hrC, hdx_eq]
      exact (div_lt_iff₀ hfac_pos).mp hgt_v
    exact (collapse_rate_upper_bound_from_visibility (spatialCollapseRate p) t vObs
      ht hv0 hv1 hvis).2.2 (spatialCollapseRate p₀) hrate_gt
  · right
    have hbar_sq : 0 < p.hbar ^ 2 := sq_pos_of_ne_zero p.hhbar.ne'
    have hden : 0 < 4 * p.m * p.rC ^ 2 := by positivity [p.hm, p.hrC]
    have hmul : 4 * p.m * p.rC ^ 2 * PObs < p.hbar ^ 2 * p₀.lam := by
      simpa [mul_comm] using (div_lt_iff₀ hbar_sq).mp hgt_h
    unfold spatialHeatingPower
    rw [hrC, hm, hhbar]
    exact (lt_div_iff₀ hden).mpr (by linarith)

/-! ## Section 2: Direct `WH1` (`InfiniteDimOperational`) Bridge on `ℓ²(ℕ, ℂ)` -/

/-- Self-adjoint spatial mode-0 reflection `Z₀ := I - 2 |e₀⟩⟨e₀|` on `L2Nat := ℓ²(ℕ, ℂ)`. -/
noncomputable def spatialModeFlip0 : BoundedOpL2 :=
  (1 : BoundedOpL2) - (2 : ℂ) • rankOneProj (l2BasisVec 0)

theorem spatialModeFlip0_star : star spatialModeFlip0 = spatialModeFlip0 := by
  unfold spatialModeFlip0
  rw [star_sub, star_one, star_smul, star_rankOneProj]
  have htwo : star (2 : ℂ) = (2 : ℂ) := by
    change star ((2 : ℝ) : ℂ) = ((2 : ℝ) : ℂ)
    rw [Complex.star_def, Complex.conj_ofReal]
  rw [htwo]

theorem spatialModeFlip0_sq : spatialModeFlip0 * spatialModeFlip0 = 1 := by
  unfold spatialModeFlip0
  simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    rankOneProj_mul_self (l2BasisVec_norm 0)]
  ext x i
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem spatialModeFlip0_apply_basis_zero :
    spatialModeFlip0 (l2BasisVec 0) = -(l2BasisVec 0) := by
  unfold spatialModeFlip0
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.smul_apply, rankOneProj_apply, l2BasisVec_inner, if_pos rfl, one_smul]
  calc l2BasisVec 0 - (2 : ℂ) • l2BasisVec 0
      = (1 : ℂ) • l2BasisVec 0 - (2 : ℂ) • l2BasisVec 0 := by rw [one_smul]
    _ = ((1 : ℂ) - 2) • l2BasisVec 0 := (sub_smul (1 : ℂ) 2 (l2BasisVec 0)).symm
    _ = (-1 : ℂ) • l2BasisVec 0 := by norm_num
    _ = -(l2BasisVec 0) := neg_one_smul ℂ (l2BasisVec 0)

theorem spatialModeFlip0_apply_basis_succ (n : ℕ) :
    spatialModeFlip0 (l2BasisVec (n + 1)) = l2BasisVec (n + 1) := by
  unfold spatialModeFlip0
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.smul_apply, rankOneProj_apply, l2BasisVec_inner,
    if_neg (Nat.succ_ne_zero n), zero_smul, smul_zero, sub_zero]

/-- Orthogonal partner `|-⟩ := (-e₀ + e₁) / √2` of `InfiniteDimOperational.l2PlusVec` in `ℓ²(ℕ, ℂ)`. -/
noncomputable def l2MinusVec : L2Nat :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (-l2BasisVec 0 + l2BasisVec 1)

theorem l2MinusVec_norm : ‖l2MinusVec‖ = 1 := by
  have hsq : ‖l2MinusVec‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    dsimp only [l2MinusVec]
    simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
      l2BasisVec_inner, ↓reduceIte, Nat.one_ne_zero, zero_ne_one]
    have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2 = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt zero_le_two, inv_mul_cancel₀ two_ne_zero]
    have hC : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (-((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-1 + 0)) + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-0 + 1)) =
        (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hC, h2, Complex.ofReal_one, RCLike.one_re]
  nlinarith [norm_nonneg l2MinusVec]

theorem l2Plus_l2Minus_inner_zero : inner ℂ l2PlusVec l2MinusVec = 0 := by
  dsimp only [l2PlusVec, l2MinusVec]
  simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_add_left,
    inner_add_right, inner_neg_right, l2BasisVec_inner, ↓reduceIte, Nat.one_ne_zero, zero_ne_one]
  ring

theorem spatialModeFlip0_apply_l2PlusVec :
    spatialModeFlip0 l2PlusVec = l2MinusVec := by
  dsimp only [l2PlusVec, l2MinusVec]
  rw [map_smul, map_add, spatialModeFlip0_apply_basis_zero, spatialModeFlip0_apply_basis_succ 0]

/-- Heisenberg-picture spatial pointer-dephasing `UnitalPositiveMap` on `BoundedOpL2 := B(ℓ²(ℕ, ℂ))`
driven by `SpatialCSLParams` over duration `t ≥ 0`. -/
noncomputable def spatialDephaseHeis (p : SpatialCSLParams) (t : ℝ) (ht : 0 ≤ t) :
    UnitalPositiveMap BoundedOpL2 BoundedOpL2 :=
  let q : ℝ := (1 + Real.exp (-(spatialCollapseRate p * t))) / 2
  have hbd := collapseEnvProb_bounds (spatialCollapseRate p) t (spatialCollapseRate_nonneg p) ht
  have hq0 : 0 ≤ q := by
    dsimp [q]
    unfold collapseEnvProb at hbd
    linarith [hbd.1]
  have h1mq0 : 0 ≤ 1 - q := by
    dsimp [q]
    unfold collapseEnvProb at hbd
    linarith [hbd.2]
  { toCLM := LinearMap.mkContinuous
      { toFun := fun a => (q : ℂ) • a + ((1 - q : ℝ) : ℂ) • (spatialModeFlip0 * a * spatialModeFlip0)
        map_add' := fun a b => by
          rw [mul_add, add_mul, smul_add, smul_add]
          abel
        map_smul' := fun c a => by
          simp only [RingHom.id_apply, smul_add, mul_smul_comm, smul_mul_assoc, smul_comm c] }
      (q + (1 - q) * (‖spatialModeFlip0‖ * ‖spatialModeFlip0‖))
      (fun a => by
        change ‖(q : ℂ) • a + ((1 - q : ℝ) : ℂ) • (spatialModeFlip0 * a * spatialModeFlip0)‖ ≤ _
        calc
          ‖(q : ℂ) • a + ((1 - q : ℝ) : ℂ) • (spatialModeFlip0 * a * spatialModeFlip0)‖
              ≤ ‖(q : ℂ) • a‖ + ‖((1 - q : ℝ) : ℂ) • (spatialModeFlip0 * a * spatialModeFlip0)‖ :=
            norm_add_le _ _
          _ = q * ‖a‖ + (1 - q) * ‖spatialModeFlip0 * a * spatialModeFlip0‖ := by
            rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg hq0, Real.norm_of_nonneg h1mq0]
          _ ≤ q * ‖a‖ + (1 - q) * (‖spatialModeFlip0‖ * ‖a‖ * ‖spatialModeFlip0‖) := by
            refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ h1mq0)
            calc
              ‖spatialModeFlip0 * a * spatialModeFlip0‖
                  ≤ ‖spatialModeFlip0 * a‖ * ‖spatialModeFlip0‖ := norm_mul_le _ _
              _ ≤ (‖spatialModeFlip0‖ * ‖a‖) * ‖spatialModeFlip0‖ :=
                mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ = (q + (1 - q) * (‖spatialModeFlip0‖ * ‖spatialModeFlip0‖)) * ‖a‖ := by ring)
    map_one := by
      change (q : ℂ) • (1 : BoundedOpL2) +
          ((1 - q : ℝ) : ℂ) • (spatialModeFlip0 * 1 * spatialModeFlip0) = 1
      rw [mul_one, spatialModeFlip0_sq, ← add_smul, ← Complex.ofReal_add]
      have hsum : q + (1 - q) = 1 := by ring
      rw [hsum, Complex.ofReal_one, one_smul]
    map_nonneg := fun a ha => by
      obtain ⟨b, rfl⟩ := (isCStarNonneg_iff_exists_star_mul_self a).mp ha
      have hconj : IsCStarNonneg (spatialModeFlip0 * (star b * b) * spatialModeFlip0) := by
        refine (isCStarNonneg_iff_exists_star_mul_self _).mpr ⟨b * spatialModeFlip0, ?_⟩
        rw [star_mul, spatialModeFlip0_star]
        simp only [mul_assoc]
      exact isCStarNonneg_add (isCStarNonneg_smul_real hq0 (isCStarNonneg_star_mul_self b))
        (isCStarNonneg_smul_real h1mq0 hconj) }

/-- Schrödinger-picture spatial pointer-dephasing `PositiveUnitMap` on `cstarBaseNormSpace BoundedOpL2`. -/
noncomputable def spatialDephaseMap (p : SpatialCSLParams) (t : ℝ) (ht : 0 ≤ t) :
    PositiveUnitMap (cstarBaseNormSpace BoundedOpL2) (cstarBaseNormSpace BoundedOpL2) :=
  (spatialDephaseHeis p t ht).pullbackUnitMap

theorem spatialDephaseHeis_apply (p : SpatialCSLParams) (t : ℝ) (ht : 0 ≤ t) (a : BoundedOpL2) :
    (spatialDephaseHeis p t ht).toCLM a =
      (((1 + Real.exp (-(spatialCollapseRate p * t))) / 2 : ℝ) : ℂ) • a +
        ((1 - (1 + Real.exp (-(spatialCollapseRate p * t))) / 2 : ℝ) : ℂ) •
          (spatialModeFlip0 * a * spatialModeFlip0) :=
  rfl

theorem vectorFunctional_conj_flip0 (x : L2Nat) (a : BoundedOpL2) :
    (vectorFunctional x).1 (spatialModeFlip0 * a * spatialModeFlip0) =
      (vectorFunctional (spatialModeFlip0 x)).1 a := by
  rw [vectorFunctional_apply, vectorFunctional_apply]
  calc
    inner ℂ x ((spatialModeFlip0 * a * spatialModeFlip0) x)
        = inner ℂ x ((star spatialModeFlip0) (a (spatialModeFlip0 x))) := by
      rw [spatialModeFlip0_star]
      rfl
    _ = inner ℂ x ((ContinuousLinearMap.adjoint spatialModeFlip0) (a (spatialModeFlip0 x))) := by
      rw [ContinuousLinearMap.star_eq_adjoint]
    _ = inner ℂ (spatialModeFlip0 x) (a (spatialModeFlip0 x)) :=
      ContinuousLinearMap.adjoint_inner_right spatialModeFlip0 x (a (spatialModeFlip0 x))

theorem spatialDephaseMap_fixes_basis (p : SpatialCSLParams) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    (spatialDephaseMap p t ht).map (vectorFunctional (l2BasisVec n)) =
      vectorFunctional (l2BasisVec n) := by
  apply CStarHermSpan.ext
  ext a
  change (vectorFunctional (l2BasisVec n)).1 ((spatialDephaseHeis p t ht).toCLM a) =
    (vectorFunctional (l2BasisVec n)).1 a
  rw [spatialDephaseHeis_apply, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    vectorFunctional_conj_flip0]
  have hflip : (vectorFunctional (spatialModeFlip0 (l2BasisVec n))).1 a =
      (vectorFunctional (l2BasisVec n)).1 a := by
    cases n with
    | zero =>
      rw [spatialModeFlip0_apply_basis_zero, vectorFunctional_apply, vectorFunctional_apply,
        map_neg, inner_neg_left, inner_neg_right, neg_neg]
    | succ m =>
      rw [spatialModeFlip0_apply_basis_succ]
  rw [hflip, ← add_mul, ← Complex.ofReal_add]
  have hsum : (1 + Real.exp (-(spatialCollapseRate p * t))) / 2 +
      (1 - (1 + Real.exp (-(spatialCollapseRate p * t))) / 2) = 1 := by ring
  rw [hsum, Complex.ofReal_one, one_mul]

theorem spatialDephaseMap_l2PlusVec_eq (p : SpatialCSLParams) (t : ℝ) (ht : 0 ≤ t) :
    (spatialDephaseMap p t ht).map (vectorFunctional l2PlusVec) =
      ((1 + Real.exp (-(spatialCollapseRate p * t))) / 2 : ℝ) • vectorFunctional l2PlusVec +
        ((1 - Real.exp (-(spatialCollapseRate p * t))) / 2 : ℝ) • vectorFunctional l2MinusVec := by
  apply CStarHermSpan.ext
  ext a
  change (vectorFunctional l2PlusVec).1 ((spatialDephaseHeis p t ht).toCLM a) = _
  rw [spatialDephaseHeis_apply, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    vectorFunctional_conj_flip0, spatialModeFlip0_apply_l2PlusVec]
  simp only [CStarHermSpan.val_add, CStarHermSpan.val_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, Complex.real_smul]
  have hcoef : 1 - (1 + Real.exp (-(spatialCollapseRate p * t))) / 2 =
      (1 - Real.exp (-(spatialCollapseRate p * t))) / 2 := by ring
  rw [hcoef]

/-- Exact coherence expectation decay and `ℓ²(ℕ, ℂ)` operational `baseDist` drift under
`spatialDephaseMap`, matching `CFP6` `collapse_traceDist_from_unitary` directly on `B(ℓ²(ℕ, ℂ))`. -/
theorem spatialDephase_l2Nat_coherence_and_baseDist (p : SpatialCSLParams) (t : ℝ) (ht : 0 ≤ t) :
    ((spatialDephaseMap p t ht).map (vectorFunctional l2PlusVec)).1 (rankOneProj l2PlusVec) =
      (((1 + Real.exp (-(spatialCollapseRate p * t))) / 2 : ℝ) : ℂ) ∧
    (cstarBaseNormSpace BoundedOpL2).baseDist
        (vectorFunctional l2PlusVec)
        ((spatialDephaseMap p t ht).map (vectorFunctional l2PlusVec)) =
      (1 - Real.exp (-(spatialCollapseRate p * t))) / 2 := by
  have hbd := collapseEnvProb_bounds (spatialCollapseRate p) t (spatialCollapseRate_nonneg p) ht
  let δ : ℝ := (1 - Real.exp (-(spatialCollapseRate p * t))) / 2
  have hδ0 : 0 ≤ δ := by
    dsimp [δ]
    unfold collapseEnvProb at hbd
    linarith [hbd.2]
  have h11 : (vectorFunctional l2PlusVec).1 (rankOneProj l2PlusVec) = 1 :=
    vectorFunctional_rankOneProj_self l2PlusVec_norm
  have h01 : (vectorFunctional l2MinusVec).1 (rankOneProj l2PlusVec) = 0 := by
    rw [vectorFunctional_rankOneProj, ← inner_conj_symm, l2Plus_l2Minus_inner_zero, map_zero,
      norm_zero, zero_pow two_ne_zero, Complex.ofReal_zero]
  have heval : ((spatialDephaseMap p t ht).map (vectorFunctional l2PlusVec)).1
      (rankOneProj l2PlusVec) =
      (((1 + Real.exp (-(spatialCollapseRate p * t))) / 2 : ℝ) : ℂ) := by
    rw [spatialDephaseMap_l2PlusVec_eq]
    simp only [CStarHermSpan.val_add, CStarHermSpan.val_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, Complex.real_smul, h11, h01, mul_one, mul_zero, add_zero]
  refine ⟨heval, le_antisymm ?_ ?_⟩
  · have hsplit : vectorFunctional l2PlusVec -
        (spatialDephaseMap p t ht).map (vectorFunctional l2PlusVec) =
        δ • vectorFunctional l2PlusVec - δ • vectorFunctional l2MinusVec := by
      rw [spatialDephaseMap_l2PlusVec_eq]
      apply CStarHermSpan.ext
      ext a
      simp only [CStarHermSpan.val_sub, CStarHermSpan.val_add, CStarHermSpan.val_smul,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, Complex.real_smul]
      dsimp [δ]
      push_cast
      ring
    have hpCone : (cstarBaseNormSpace BoundedOpL2).cone (δ • vectorFunctional l2PlusVec) :=
      isPositiveFunctional_smul_real hδ0 (vectorFunctionalCLM_isPositive l2PlusVec)
    have hqCone : (cstarBaseNormSpace BoundedOpL2).cone (δ • vectorFunctional l2MinusVec) :=
      isPositiveFunctional_smul_real hδ0 (vectorFunctionalCLM_isPositive l2MinusVec)
    have hle := (cstarBaseNormSpace BoundedOpL2).baseSeminorm_le_of_split hpCone hqCone hsplit
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, vectorFunctional_trace,
      vectorFunctional_trace, l2PlusVec_norm, l2MinusVec_norm] at hle
    unfold BaseNormSpace.baseDist
    dsimp [δ] at hle
    linarith
  · let E : BoundedOpL2 := rankOneProj l2PlusVec
    have hE_star : star E = E := star_rankOneProj l2PlusVec
    have hE_idem : E * E = E := rankOneProj_mul_self l2PlusVec_norm
    have hE0 : IsCStarNonneg E := by
      have hEq : E = star E * E := by rw [hE_star, hE_idem]
      rw [hEq]
      exact isCStarNonneg_star_mul_self E
    have hE1 : IsCStarLE E 1 := by
      rw [isCStarLE_iff_sub_nonneg]
      have hEq : (1 : BoundedOpL2) - E = star (1 - E) * (1 - E) := by
        simp only [star_sub, star_one, hE_star, sub_mul, mul_sub, one_mul, mul_one, hE_idem]
        abel
      rw [hEq]
      exact isCStarNonneg_star_mul_self (1 - E)
    have hTrEq : (cstarBaseNormSpace BoundedOpL2).trace (vectorFunctional l2PlusVec) =
        (cstarBaseNormSpace BoundedOpL2).trace
          ((spatialDephaseMap p t ht).map (vectorFunctional l2PlusVec)) := by
      change (cstarBaseNormSpace BoundedOpL2).trace (vectorFunctional l2PlusVec) =
        (cstarBaseNormSpace BoundedOpL2).trace
          ((spatialDephaseHeis p t ht).pullbackUnitMap.map (vectorFunctional l2PlusVec))
      exact ((spatialDephaseHeis p t ht).pullbackUnitMap.preserves_trace _).symm
    have hBound := (cstar_effect_diff_le_baseDist hE0 hE1 hTrEq).1
    rw [h11, heval] at hBound
    have hDiff : ((1 : ℂ) - (((1 + Real.exp (-(spatialCollapseRate p * t))) / 2 : ℝ) : ℂ)).re = δ := by
      dsimp [δ]
      ring
    rw [hDiff, abs_of_nonneg hδ0] at hBound
    exact hBound

/-- Operational `Willems.RelDissipative` open system for spatial pointer-dephasing on `ℓ²(ℕ, ℂ)`
measuring `baseDist` against the pointer basis state `l2BasisVec 0`, certifying contraction via
`WH1` `boundedOpL2_unital_positive_baseDist_dpi`. -/
noncomputable def spatialDephaseWillemsSystem (p : SpatialCSLParams) (t : ℝ) (ht : 0 ≤ t) :
    RelDissipative (CStarHermSpan BoundedOpL2) Unit Unit :=
  RelDissipative.ofDet
    (fun σ _ => (spatialDephaseMap p t ht).map σ)
    (fun _ _ => ())
    (fun σ => (cstarBaseNormSpace BoundedOpL2).baseDist σ (vectorFunctional (l2BasisVec 0)))
    (fun _ _ => 0)
    (fun σ _ => by
      have hdpi := boundedOpL2_unital_positive_baseDist_dpi
        (spatialDephaseHeis p t ht) σ (vectorFunctional (l2BasisVec 0))
      have hfix : (spatialDephaseMap p t ht).map (vectorFunctional (l2BasisVec 0)) =
          vectorFunctional (l2BasisVec 0) :=
        spatialDephaseMap_fixes_basis p t ht 0
      change (cstarBaseNormSpace BoundedOpL2).baseDist
          ((spatialDephaseMap p t ht).map σ) ((spatialDephaseMap p t ht).map (vectorFunctional (l2BasisVec 0))) ≤
        (cstarBaseNormSpace BoundedOpL2).baseDist σ (vectorFunctional (l2BasisVec 0)) at hdpi
      rw [hfix] at hdpi
      linarith)

/-- Contraction of operational `baseDist` on `B(ℓ²(ℕ, ℂ))` under `spatialDephaseMap`,
derived directly from `WH1` `boundedOpL2_unital_positive_baseDist_dpi`. -/
theorem spatialDephase_contracts_l2Nat_baseDist (p : SpatialCSLParams) (t : ℝ) (ht : 0 ≤ t)
    (σ τ : CStarHermSpan BoundedOpL2) :
    (cstarBaseNormSpace BoundedOpL2).baseDist
        ((spatialDephaseMap p t ht).map σ) ((spatialDephaseMap p t ht).map τ) ≤
      (cstarBaseNormSpace BoundedOpL2).baseDist σ τ :=
  boundedOpL2_unital_positive_baseDist_dpi (spatialDephaseHeis p t ht) σ τ

/-- Joint-broadcasting predicate on `L2Composite` for a pair `(ψ, φ)` under a positive
trace-nonincreasing map (`PositiveContractiveMap`). -/
def SpatialContractiveBroadcastable (ψ φ : L2Nat) : Prop :=
  ∃ Φ : OperationalSpace.InfiniteDim.PositiveContractiveMap (cstarBaseNormSpace BoundedOpL2)
      (cstarBaseNormSpace (L2Composite →L[ℂ] L2Composite)),
    (∀ a : BoundedOpL2, (Φ.map (vectorFunctional ψ)).1 (actLeftHom a) =
      (vectorFunctional ψ).1 a) ∧
    (∀ a : BoundedOpL2, (Φ.map (vectorFunctional ψ)).1 (actRightHom a) =
      (vectorFunctional ψ).1 a) ∧
    (∀ a : BoundedOpL2, (Φ.map (vectorFunctional φ)).1 (actLeftHom a) =
      (vectorFunctional φ).1 a) ∧
    (∀ a : BoundedOpL2, (Φ.map (vectorFunctional φ)).1 (actRightHom a) =
      (vectorFunctional φ).1 a)

/-- Joint-broadcasting predicate on `L2Composite` for a pair `(ψ, φ)` under a positive
trace-preserving map (`PositiveUnitMap`). -/
def SpatialUnitBroadcastable (ψ φ : L2Nat) : Prop :=
  ∃ Φ : PositiveUnitMap (cstarBaseNormSpace BoundedOpL2)
      (cstarBaseNormSpace (L2Composite →L[ℂ] L2Composite)),
    (∀ a : BoundedOpL2, (Φ.map (vectorFunctional ψ)).1 (actLeftHom a) =
      (vectorFunctional ψ).1 a) ∧
    (∀ a : BoundedOpL2, (Φ.map (vectorFunctional ψ)).1 (actRightHom a) =
      (vectorFunctional ψ).1 a) ∧
    (∀ a : BoundedOpL2, (Φ.map (vectorFunctional φ)).1 (actLeftHom a) =
      (vectorFunctional φ).1 a) ∧
    (∀ a : BoundedOpL2, (Φ.map (vectorFunctional φ)).1 (actRightHom a) =
      (vectorFunctional φ).1 a)

/-- **WH1 Infinite-Dimensional Pointer-Basis vs. No-Broadcasting Bridge (`spatial_wh1_no_broadcasting_and_pointer_bridge`):**
On genuine infinite-dimensional `ℓ²(ℕ, ℂ)` (`l2Nat_infinite_dim`):
1. Non-orthogonal `(l2BasisVec 0, l2PlusVec)` cannot be broadcast onto `L2Composite`
   (`l2Nat_no_broadcasting_witness`);
2. Orthogonal pointer-basis states `(l2BasisVec 0, l2BasisVec 1)` ARE jointly broadcastable on
   `L2Composite` (`l2Nat_orthogonal_broadcasting_witness`). -/
theorem spatial_wh1_no_broadcasting_and_pointer_bridge :
    (¬ ∃ (N : ℕ) (T : L2Nat →ₗ[ℂ] (Fin N → ℂ)), Function.Injective T) ∧
    ¬ SpatialContractiveBroadcastable (l2BasisVec 0) l2PlusVec ∧
    SpatialUnitBroadcastable (l2BasisVec 0) (l2BasisVec 1) :=
  ⟨l2Nat_infinite_dim, l2Nat_no_broadcasting_witness, l2Nat_orthogonal_broadcasting_witness⟩

/-! ## Section 3: Algebraic Relativistic Microcausality (`MicrocausalityNet`) & Boundary Walls -/

set_option genSizeOfSpec false in
/-- Isotone net of local matrix `StarSubalgebra`s over causal regions `Reg` equipped with a
symmetric, irreflexive, downward-monotone `Spacelike` relation satisfying `[A, B] = 0`. -/
structure MicrocausalityNet (Reg n : Type*) [Fintype n] [DecidableEq n] where
  leRegion : Reg → Reg → Prop
  leRegion_refl : ∀ R, leRegion R R
  leRegion_trans : ∀ {R₁ R₂ R₃}, leRegion R₁ R₂ → leRegion R₂ R₃ → leRegion R₁ R₃
  Spacelike : Reg → Reg → Prop
  spacelike_symm : ∀ {R₁ R₂}, Spacelike R₁ R₂ → Spacelike R₂ R₁
  spacelike_irrefl : ∀ R, ¬ Spacelike R R
  spacelike_mono : ∀ {R₁ R₁' R₂ R₂'},
    leRegion R₁' R₁ → leRegion R₂' R₂ → Spacelike R₁ R₂ → Spacelike R₁' R₂'
  alg : Reg → StarSubalgebra ℂ (Matrix n n ℂ)
  isotone : ∀ {R₁ R₂}, leRegion R₁ R₂ → alg R₁ ≤ alg R₂
  microcausal : ∀ {R₁ R₂} {A B : Matrix n n ℂ},
    Spacelike R₁ R₂ → A ∈ alg R₁ → B ∈ alg R₂ → A * B - B * A = 0

/-- A CPTP `KrausChannel` is localized in causal region `R` when every Kraus operator lies in `net.alg R`. -/
def IsLocalKrausChannel {Reg n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (net : MicrocausalityNet Reg n) (R : Reg) (Φ : KrausChannel ι n n) : Prop :=
  ∀ k : ι, Φ.kraus k ∈ net.alg R

/-- **Exact Spacelike Heisenberg No-Signaling (`microcausality_heisenberg_no_signaling`):**
For any spacelike-separated regions `Spacelike R₁ R₂`, any local CPTP Kraus channel `Φ` in `R₁`
acts as the exact identity in the Heisenberg picture on every observable `B ∈ net.alg R₂`:
`∑ k, K_kᴴ B K_k = B`. -/
theorem microcausality_heisenberg_no_signaling {Reg n ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype ι]
    (net : MicrocausalityNet Reg n) {R₁ R₂ : Reg} (hSpace : net.Spacelike R₁ R₂)
    (Φ : KrausChannel ι n n) (hLoc : IsLocalKrausChannel net R₁ Φ)
    {B : Matrix n n ℂ} (hB : B ∈ net.alg R₂) :
    Φ.adjoint B = B := by
  unfold KrausChannel.adjoint
  have hterm : ∀ k : ι, (Φ.kraus k)ᴴ * B * Φ.kraus k = ((Φ.kraus k)ᴴ * Φ.kraus k) * B := by
    intro k
    have hcomm : Φ.kraus k * B - B * Φ.kraus k = 0 := net.microcausal hSpace (hLoc k) hB
    have hmul : B * Φ.kraus k = Φ.kraus k * B := (sub_eq_zero.mp hcomm).symm
    rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc]
  simp_rw [hterm]
  rw [← Finset.sum_mul, Φ.tp, Matrix.one_mul]

/-- **Exact Spacelike Schrödinger No-Signaling (`microcausality_expectation_no_signaling`):**
Any local CPTP intervention `Φ` in `R₁` leaves every expectation value `Tr(ρ B)` in any spacelike
region `R₂` identically unchanged for every density state `ρ`. -/
theorem microcausality_expectation_no_signaling {Reg n ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype ι]
    (net : MicrocausalityNet Reg n) {R₁ R₂ : Reg} (hSpace : net.Spacelike R₁ R₂)
    (Φ : KrausChannel ι n n) (hLoc : IsLocalKrausChannel net R₁ Φ)
    (ρ : DensityState n) {B : Matrix n n ℂ} (hB : B ∈ net.alg R₂) :
    ((Φ.applyDensity ρ).mat * B).trace = (ρ.mat * B).trace := by
  change (Φ.apply ρ.mat * B).trace = (ρ.mat * B).trace
  rw [← Φ.trace_mul_adjoint_eq ρ.mat B,
    microcausality_heisenberg_no_signaling net hSpace Φ hLoc hB]

/-- State-update map `collapseUpdate` is locally CPTP-realizable in `R₁` if a `KrausChannel`
localized in `net.alg R₁` implements it on all density states. -/
def IsLocallyRealizableUpdate {Reg n : Type*} [Fintype n] [DecidableEq n]
    (net : MicrocausalityNet Reg n) (R₁ : Reg)
    (collapseUpdate : DensityState n → DensityState n) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (Φ : KrausChannel ι n n),
    IsLocalKrausChannel net R₁ Φ ∧ ∀ ρ : DensityState n, collapseUpdate ρ = Φ.applyDensity ρ

/-- **No Instantaneous Spacelike Collapse Signaling (`no_instantaneous_spacelike_collapse_signaling`):**
Under `MicrocausalityNet`, any instantaneous state update `collapseUpdate` that alters a local
observable expectation `Tr(ρ B)` in a spacelike region `R₂` (`Spacelike R₁ R₂`, `B ∈ net.alg R₂`)
contradicts local CPTP realizability in `R₁`. -/
theorem no_instantaneous_spacelike_collapse_signaling {Reg n : Type*}
    [Fintype n] [DecidableEq n]
    (net : MicrocausalityNet Reg n) {R₁ R₂ : Reg} (hSpace : net.Spacelike R₁ R₂)
    (collapseUpdate : DensityState n → DensityState n)
    (ρ : DensityState n) {B : Matrix n n ℂ} (hB : B ∈ net.alg R₂)
    (hSig : ((collapseUpdate ρ).mat * B).trace ≠ (ρ.mat * B).trace) :
    ¬ IsLocallyRealizableUpdate net R₁ collapseUpdate := by
  rintro ⟨ι, _, Φ, hLoc, hImpl⟩
  apply hSig
  rw [hImpl ρ]
  exact microcausality_expectation_no_signaling net hSpace Φ hLoc ρ hB

/-- Causal regions for the concrete bipartite causal diamond net. -/
inductive BipartiteRegion where
  | left
  | right
  | global
  deriving DecidableEq

/-- Left local matrix star-subalgebra `{ A ⊗ₖ 1 | A : M₂(ℂ) }`. -/
def leftDiamondSubalgebra : StarSubalgebra ℂ (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) where
  carrier := { M | ∃ A : Matrix (Fin 2) (Fin 2) ℂ, M = A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) }
  zero_mem' := ⟨0, by ext ⟨i, j⟩ ⟨i', j'⟩; simp⟩
  one_mem' := ⟨1, by
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [Matrix.kronecker_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]⟩
  add_mem' := by
    rintro _ _ ⟨A₁, rfl⟩ ⟨A₂, rfl⟩
    exact ⟨A₁ + A₂, by ext ⟨i, j⟩ ⟨i', j'⟩; simp [add_mul]⟩
  mul_mem' := by
    rintro _ _ ⟨A₁, rfl⟩ ⟨A₂, rfl⟩
    exact ⟨A₁ * A₂, by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]⟩
  algebraMap_mem' c := ⟨(c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ), by
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.kronecker_apply,
      Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
    by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]⟩
  star_mem' := by
    rintro _ ⟨A, rfl⟩
    refine ⟨Aᴴ, ?_⟩
    change (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ = Aᴴ ⊗ₖ 1
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

/-- Right local matrix star-subalgebra `{ 1 ⊗ₖ B | B : M₂(ℂ) }`. -/
def rightDiamondSubalgebra : StarSubalgebra ℂ (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) where
  carrier := { M | ∃ B : Matrix (Fin 2) (Fin 2) ℂ, M = (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ B }
  zero_mem' := ⟨0, by ext ⟨i, j⟩ ⟨i', j'⟩; simp⟩
  one_mem' := ⟨1, by
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [Matrix.kronecker_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]⟩
  add_mem' := by
    rintro _ _ ⟨B₁, rfl⟩ ⟨B₂, rfl⟩
    exact ⟨B₁ + B₂, by ext ⟨i, j⟩ ⟨i', j'⟩; simp [mul_add]⟩
  mul_mem' := by
    rintro _ _ ⟨B₁, rfl⟩ ⟨B₂, rfl⟩
    exact ⟨B₁ * B₂, by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]⟩
  algebraMap_mem' c := ⟨(c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ), by
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.kronecker_apply,
      Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
    by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]⟩
  star_mem' := by
    rintro _ ⟨B, rfl⟩
    refine ⟨Bᴴ, ?_⟩
    change ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ B)ᴴ = 1 ⊗ₖ Bᴴ
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

/-- Concrete non-vacuous bipartite causal diamond `MicrocausalityNet` on `Fin 2 × Fin 2`. -/
def bipartiteDiamondNet : MicrocausalityNet BipartiteRegion (Fin 2 × Fin 2) where
  leRegion R₁ R₂ := R₁ = R₂ ∨ R₂ = .global
  leRegion_refl _ := Or.inl rfl
  leRegion_trans := by
    intro R₁ R₂ R₃ h₁₂ h₂₃
    rcases h₁₂ with rfl | rfl
    · exact h₂₃
    · rcases h₂₃ with rfl | rfl <;> exact Or.inr rfl
  Spacelike R₁ R₂ := (R₁ = .left ∧ R₂ = .right) ∨ (R₁ = .right ∧ R₂ = .left)
  spacelike_symm := by
    rintro R₁ R₂ (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  spacelike_irrefl R h := by
    cases R <;> simp at h
  spacelike_mono := by
    rintro R₁ R₁' R₂ R₂' h₁ h₂ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rcases h₁ with rfl | hgl1
      · rcases h₂ with rfl | hgl2
        · exact Or.inl ⟨rfl, rfl⟩
        · cases hgl2
      · cases hgl1
    · rcases h₁ with rfl | hgl1
      · rcases h₂ with rfl | hgl2
        · exact Or.inr ⟨rfl, rfl⟩
        · cases hgl2
      · cases hgl1
  alg
    | .left => leftDiamondSubalgebra
    | .right => rightDiamondSubalgebra
    | .global => ⊤
  isotone := by
    rintro R₁ R₂ (rfl | rfl)
    · exact le_rfl
    · exact le_top
  microcausal := by
    rintro R₁ R₂ A B (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) hA hB
    · rcases hA with ⟨A₀, rfl⟩
      rcases hB with ⟨B₀, rfl⟩
      simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, sub_self]
    · rcases hA with ⟨B₀, rfl⟩
      rcases hB with ⟨A₀, rfl⟩
      simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, sub_self]

/-- Left local Pauli-`X` bit-flip Kraus channel on `bipartiteDiamondNet`. -/
noncomputable def leftBitFlipChannel : KrausChannel Unit (Fin 2 × Fin 2) (Fin 2 × Fin 2) where
  kraus _ := bellPauliX ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
  tp := by
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    have hHerm : (bellPauliX ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ =
        bellPauliX ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [Matrix.conjTranspose_kronecker, bellPauliX_isHermitian.eq, Matrix.conjTranspose_one]
    rw [hHerm, ← Matrix.mul_kronecker_mul, bellPauliX_sq, Matrix.one_mul]
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [Matrix.kronecker_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]

/-- **Boundary Wall (i) — Entangled Bell Correlations Permitted Under Exact Spacelike No-Signaling:**
On `bipartiteDiamondNet`, `bellPhiPlus` violates the separable CHSH bound (`2 * √2 > 2`) across
spacelike regions `.left` and `.right`, while every local CPTP channel in `.left` (witnessed by
`leftBitFlipChannel`) preserves every observable expectation in `.right`. -/
theorem microcausality_entangled_bell_no_signaling_wall :
    bipartiteDiamondNet.Spacelike .left .right ∧
    (2 : ℝ) < (bellPhiPlus.mat * bellChshOp).trace.re ∧
    (∀ (ρ : DensityState (Fin 2 × Fin 2)) (B₀ : Matrix (Fin 2) (Fin 2) ℂ),
      ((leftBitFlipChannel.applyDensity ρ).mat * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ B₀)).trace =
        (ρ.mat * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ B₀)).trace) := by
  have hSpace : bipartiteDiamondNet.Spacelike .left .right := Or.inl ⟨rfl, rfl⟩
  have hLoc : IsLocalKrausChannel bipartiteDiamondNet .left leftBitFlipChannel :=
    fun _ => ⟨bellPauliX, rfl⟩
  refine ⟨hSpace, bell_chsh_eq_two_sqrt_two.2, fun ρ B₀ => ?_⟩
  exact microcausality_expectation_no_signaling bipartiteDiamondNet hSpace
    leftBitFlipChannel hLoc ρ ⟨B₀, rfl⟩

/-- **Boundary Wall (ii) — Firewall 1 Empirical Undetectability Window (`spatial_csl_undetectability_window`):**
For EVERY visibility-drop sensitivity `ε_v > 0` and bulk calorimetric heating sensitivity `ε_P > 0`
(at any `m, hbar, t > 0` and `dx`), there exist positive `(lam, rC)` forming a valid
`SpatialCSLParams` that fall simultaneously beneath BOTH experimental thresholds:
`1 - exp(-spatialCollapseRate p * t) < ε_v` and `spatialHeatingPower p < ε_P`. -/
theorem spatial_csl_undetectability_window
    (m : ℝ) (hm : 0 < m) (hbar : ℝ) (hhbar : 0 < hbar) (t : ℝ) (ht : 0 < t) (dx : ℝ)
    (ε_v : ℝ) (hεv : 0 < ε_v) (ε_P : ℝ) (hεP : 0 < ε_P) :
    ∃ (lam rC : ℝ) (hlam : 0 < lam) (hrC : 0 < rC),
      let p : SpatialCSLParams := ⟨lam, hlam, rC, hrC, m, hm, hbar, hhbar, dx⟩
      1 - Real.exp (-(spatialCollapseRate p * t)) < ε_v ∧
      spatialHeatingPower p < ε_P := by
  let lam₀ : ℝ := min (ε_v / t) (4 * m * ε_P / hbar ^ 2) / 2
  have h1 : 0 < ε_v / t := div_pos hεv ht
  have h2 : 0 < 4 * m * ε_P / hbar ^ 2 := by positivity
  have hlam₀ : 0 < lam₀ := half_pos (lt_min h1 h2)
  let p : SpatialCSLParams := ⟨lam₀, hlam₀, 1, one_pos, m, hm, hbar, hhbar, dx⟩
  have hlam_lt_v : lam₀ < ε_v / t := by
    have hmin_le : min (ε_v / t) (4 * m * ε_P / hbar ^ 2) ≤ ε_v / t := min_le_left _ _
    have hmin_pos : 0 < min (ε_v / t) (4 * m * ε_P / hbar ^ 2) := lt_min h1 h2
    dsimp [lam₀]
    linarith
  have hlam_lt_P : lam₀ < 4 * m * ε_P / hbar ^ 2 := by
    have hmin_le : min (ε_v / t) (4 * m * ε_P / hbar ^ 2) ≤ 4 * m * ε_P / hbar ^ 2 := min_le_right _ _
    have hmin_pos : 0 < min (ε_v / t) (4 * m * ε_P / hbar ^ 2) := lt_min h1 h2
    dsimp [lam₀]
    linarith
  have hvis_bound : 1 - Real.exp (-(spatialCollapseRate p * t)) < ε_v := by
    have hexp_bound : 1 - Real.exp (-(spatialCollapseRate p * t)) ≤ spatialCollapseRate p * t := by
      linarith [Real.add_one_le_exp (-(spatialCollapseRate p * t))]
    have hrate_le : spatialCollapseRate p ≤ lam₀ := (spatialCollapseRate_lt_lam p).le
    have hprod_le : spatialCollapseRate p * t ≤ lam₀ * t :=
      mul_le_mul_of_nonneg_right hrate_le ht.le
    have hlt_eps : lam₀ * t < ε_v := (lt_div_iff₀ ht).mp hlam_lt_v
    linarith
  have hheat_bound : spatialHeatingPower p < ε_P := by
    have hbar_sq : 0 < hbar ^ 2 := sq_pos_of_ne_zero hhbar.ne'
    have hmul : hbar ^ 2 * lam₀ < 4 * m * ε_P := by
      simpa [mul_comm] using (lt_div_iff₀ hbar_sq).mp hlam_lt_P
    have hden : 0 < 4 * m * (1 : ℝ) ^ 2 := by positivity
    change hbar ^ 2 * lam₀ / (4 * m * (1 : ℝ) ^ 2) < ε_P
    rw [div_lt_iff₀ hden]
    linarith
  exact ⟨lam₀, 1, hlam₀, one_pos, hvis_bound, hheat_bound⟩

end QuantumDeepFoundations
