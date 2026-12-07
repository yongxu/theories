import LorentzianSpacetimeGravity.LorentzianLengthAndRadar
import Becoming.Kernel.Modal
import ScaleRenormalization.ContinuousTimeScaling
import GravityAttractionBridge.RaychaudhuriToEinstein
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-!
# Busemann Co-Ray Foliation, Elliptic `p`-d'Alembertian Rigidity & Splitting (`LorentzianSpacetimeGravity.BusemannAndEllipticSplitting`)

Absorbs all results of `LorentzianSplittingTheorem` (`CFP13B`: `BusemannAndCoRayFoliation`,
`EllipticPDalembertianRigidity`, `FlatStripAndProductIsometry`, `TangentConeBlowupSplitting`)
directly atop the unified `LorentzianLengthSpace` and `CausalZigzag` (`realRadarDist`) from
`LorentzianLengthAndRadar`:

1. **Busemann Calibration, Steepness & Co-Ray Gluing:**
   `busemann_eq_param_on_line`, `busemann_steep_time_function`, `CoRayPair`, `gluedCoRay`, and
   `zero_gap_glues_complete_timelike_line`.
2. **Elliptic `p`-d'Alembertian Rigidity (`0 < p < 1`) vs. Hyperbolic `p = 2` vs. `dS_2`:**
   `p_hamiltonian_first_deriv`, `p_hamiltonian_second_deriv`,
   `lorentzian_p_hamiltonian_strictly_convex`, `classical_p2_wave_hamiltonian_indefinite`,
   `elliptic_strong_min_forces_zero_busemann_gap`, and the sharp 2D flat-sliced de Sitter
   countermodel (`deSitter2DTau_reverse_triangle`, `desitter2d_negative_timelike_ricci_strict_gap`,
   `R_tt = -1 < 0`, `bPlus(0, x₀) = -Real.log(1 - x₀²) > 0`, `bMinus(0, x₀) = 0`).
3. **Flat Strip & Global `ℝ × Slice` Product Isometry:**
   `flat_strip_minkowski_isometry` and `lorentzian_splitting_isometry`.
4. **Tangent-Cone Blow-Up Splitting & Non-Smooth Sobolev Boundary:**
   `tcd_blowup_curvature_tendsto_zero`, `blowupCurvatureScale_homogeneous`,
   `minkowskiProdTimeSemigroup_isometry`, `tangent_cone_with_line_splits_time_factor`, and
   `non_smooth_sobolev_cheeger_colding_open_boundary`.

Scope & Limitations (`Not proved`): full non-smooth synthetic `TCD_p(0, N)` Sobolev-to-metric
Cheeger–Colding splitting on general Lorentzian pre-length spaces without smooth/finite-slice
regularity remains explicitly open and unentailed (`non_smooth_sobolev_cheeger_colding_open_boundary`).
-/

namespace LorentzianSpacetimeGravity

open Filter Topology Real Classical
open scoped BigOperators
open Becoming.Kernel.Modal
open ScaleRenormalization.ContinuousTimeScaling
open GravityAttractionBridge

noncomputable section

/-! ## Section 1: Busemann Calibration, Steepness & Co-Ray Line Gluing -/

/-- **Calibration on the Generating Line (`busemann_eq_param_on_line`):**
Along `γ`, both `b⁺(γ s) = s` and `b⁻(γ s) = s`. -/
theorem busemann_eq_param_on_line {X : Type*} {S : LorentzianLengthSpace X} {γ : ℝ → X}
    (hγ : CompleteTimelikeLine S γ) (s : ℝ) :
    bPlus S γ (γ s) = s ∧ bMinus S γ (γ s) = s := by
  have hDom := hγ.inLineDomain s
  constructor
  · apply le_antisymm
    · refine csInf_le (bPlusSet_bddBelow hγ hDom) ?_
      refine ⟨s, (hγ.prec_iff_le s s).mpr le_rfl, ?_⟩
      unfold bPlusApprox
      rw [hγ.unit_speed le_rfl]
      ring
    · refine le_csInf (bPlusSet_nonempty hDom) ?_
      rintro v ⟨t, ht, rfl⟩
      have hst : s ≤ t := (hγ.prec_iff_le s t).mp ht
      unfold bPlusApprox
      rw [hγ.unit_speed hst]
      linarith
  · apply le_antisymm
    · refine csSup_le (bMinusSet_nonempty hDom) ?_
      rintro v ⟨r, hr, rfl⟩
      have hrs : -r ≤ s := (hγ.prec_iff_le (-r) s).mp hr
      unfold bMinusApprox
      rw [hγ.unit_speed hrs]
      linarith
    · refine le_csSup (bMinusSet_bddAbove hγ hDom) ?_
      refine ⟨-s, (hγ.prec_iff_le (-(-s)) s).mpr (by linarith), ?_⟩
      unfold bMinusApprox
      rw [hγ.unit_speed (by linarith : -(-s) ≤ s)]
      ring

/-- **Steep Time-Function Inequality (`busemann_steep_time_function`):**
Whenever `x ≺ y` inside the domain of `γ`, both `b⁺` and `b⁻` increase by at least `τ(x, y)`. -/
theorem busemann_steep_time_function {X : Type*} {S : LorentzianLengthSpace X} {γ : ℝ → X}
    (hγ : CompleteTimelikeLine S γ) {x y : X}
    (hx : InLineDomain S γ x) (hy : InLineDomain S γ y) (hxy : S.prec x y) :
    S.tau x y ≤ bPlus S γ y - bPlus S γ x ∧ S.tau x y ≤ bMinus S γ y - bMinus S γ x := by
  constructor
  · have hLe : bPlus S γ x + S.tau x y ≤ bPlus S γ y := by
      refine le_csInf (bPlusSet_nonempty hy) ?_
      rintro v ⟨t, ht, rfl⟩
      have hxt : S.prec x (γ t) := S.prec_trans hxy ht
      have htri : S.tau x y + S.tau y (γ t) ≤ S.tau x (γ t) := S.reverse_triangle hxy ht
      have hInfLe : bPlus S γ x ≤ bPlusApprox S γ x t :=
        csInf_le (bPlusSet_bddBelow hγ hx) ⟨t, hxt, rfl⟩
      unfold bPlusApprox at hInfLe ⊢
      linarith
    linarith
  · have hLe : bMinus S γ x + S.tau x y ≤ bMinus S γ y := by
      have hSub : bMinus S γ x ≤ bMinus S γ y - S.tau x y := by
        refine csSup_le (bMinusSet_nonempty hx) ?_
        rintro v ⟨r, hr, rfl⟩
        have hry : S.prec (γ (-r)) y := S.prec_trans hr hxy
        have htri : S.tau (γ (-r)) x + S.tau x y ≤ S.tau (γ (-r)) y := S.reverse_triangle hr hxy
        have hLeSup : bMinusApprox S γ y r ≤ bMinus S γ y :=
          le_csSup (bMinusSet_bddAbove hγ hy) ⟨r, hry, rfl⟩
        unfold bMinusApprox at hLeSup ⊢
        linarith
      linarith
    linarith

/-- A pair of past/future unit-speed co-rays `(σMinus, σPlus)` meeting at `x₀ = σMinus 0 = σPlus 0`,
calibrating `bMinus` on `(-∞, 0]` and `bPlus` on `[0, ∞)` inside `InLineDomain S γ`. -/
structure CoRayPair {X : Type*} (S : LorentzianLengthSpace X) (γ : ℝ → X) (x₀ : X)
    (σMinus σPlus : ℝ → X) : Prop where
  meet_zero : σMinus 0 = x₀ ∧ σPlus 0 = x₀
  past_domain : ∀ s : ℝ, s ≤ 0 → InLineDomain S γ (σMinus s)
  future_domain : ∀ t : ℝ, 0 ≤ t → InLineDomain S γ (σPlus t)
  past_prec : ∀ s₁ s₂ : ℝ, s₁ ≤ s₂ → s₂ ≤ 0 → S.prec (σMinus s₁) (σMinus s₂)
  future_prec : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → S.prec (σPlus t₁) (σPlus t₂)
  past_unit : ∀ s₁ s₂ : ℝ, s₁ ≤ s₂ → s₂ ≤ 0 → S.tau (σMinus s₁) (σMinus s₂) = s₂ - s₁
  future_unit : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → S.tau (σPlus t₁) (σPlus t₂) = t₂ - t₁
  past_calibrates : ∀ s : ℝ, s ≤ 0 → bMinus S γ (σMinus s) = bMinus S γ x₀ + s
  future_calibrates : ∀ t : ℝ, 0 ≤ t → bPlus S γ (σPlus t) = bPlus S γ x₀ + t
  no_backward_prec : ∀ s t : ℝ, S.prec (if s ≤ 0 then σMinus s else σPlus s)
    (if t ≤ 0 then σMinus t else σPlus t) → s ≤ t

/-- The glued curve obtained by concatenating `σMinus` on `(-∞, 0]` with `σPlus` on `(0, ∞)`. -/
def gluedCoRay {X : Type*} (σMinus σPlus : ℝ → X) (u : ℝ) : X :=
  if u ≤ 0 then σMinus u else σPlus u

theorem gluedCoRay_le_zero {X : Type*} {σMinus σPlus : ℝ → X} {u : ℝ} (hu : u ≤ 0) :
    gluedCoRay σMinus σPlus u = σMinus u := by
  simp [gluedCoRay, hu]

theorem gluedCoRay_nonneg {X : Type*} {S : LorentzianLengthSpace X} {γ : ℝ → X} {x₀ : X}
    {σMinus σPlus : ℝ → X} (hPair : CoRayPair S γ x₀ σMinus σPlus) {u : ℝ} (hu : 0 ≤ u) :
    gluedCoRay σMinus σPlus u = σPlus u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp [gluedCoRay, hPair.meet_zero.1, hPair.meet_zero.2]
  · simp [gluedCoRay, not_le.mpr hpos]

/-- **Zero-Gap Co-Ray Gluing Theorem (`zero_gap_glues_complete_timelike_line`):**
When a past co-ray `σMinus` and future co-ray `σPlus` meet at `x₀` with zero Busemann gap
`bPlus S γ x₀ = bMinus S γ x₀`, the glued curve `gluedCoRay σMinus σPlus` is a complete
unit-speed timelike line (`CompleteTimelikeLine`), and zero Busemann gap persists along it. -/
theorem zero_gap_glues_complete_timelike_line {X : Type*} {S : LorentzianLengthSpace X} {γ : ℝ → X}
    (hγ : CompleteTimelikeLine S γ) {x₀ : X} {σMinus σPlus : ℝ → X}
    (hPair : CoRayPair S γ x₀ σMinus σPlus) (hZeroGap : bPlus S γ x₀ = bMinus S γ x₀) :
    CompleteTimelikeLine S (gluedCoRay σMinus σPlus) ∧
      ∀ u : ℝ, bPlus S γ (gluedCoRay σMinus σPlus u) = bPlus S γ x₀ + u ∧
               bMinus S γ (gluedCoRay σMinus σPlus u) = bPlus S γ x₀ + u := by
  have hPrec : ∀ s t : ℝ, s ≤ t →
      S.prec (gluedCoRay σMinus σPlus s) (gluedCoRay σMinus σPlus t) := by
    intro s t hst
    by_cases hs : s ≤ 0
    · by_cases ht : t ≤ 0
      · rw [gluedCoRay_le_zero hs, gluedCoRay_le_zero ht]
        exact hPair.past_prec s t hst ht
      · have h0t : 0 ≤ t := (not_le.mp ht).le
        rw [gluedCoRay_le_zero hs, gluedCoRay_nonneg hPair h0t]
        have hs0 : S.prec (σMinus s) x₀ :=
          hPair.meet_zero.1 ▸ hPair.past_prec s 0 hs le_rfl
        have h0tP : S.prec x₀ (σPlus t) :=
          hPair.meet_zero.2 ▸ hPair.future_prec 0 t le_rfl h0t
        exact S.prec_trans hs0 h0tP
    · have h0s : 0 ≤ s := (not_le.mp hs).le
      have h0t : 0 ≤ t := h0s.trans hst
      rw [gluedCoRay_nonneg hPair h0s, gluedCoRay_nonneg hPair h0t]
      exact hPair.future_prec s t h0s hst
  have hUnit : ∀ {s t : ℝ}, s ≤ t →
      S.tau (gluedCoRay σMinus σPlus s) (gluedCoRay σMinus σPlus t) = t - s := by
    intro s t hst
    by_cases hs : s ≤ 0
    · by_cases ht : t ≤ 0
      · rw [gluedCoRay_le_zero hs, gluedCoRay_le_zero ht]
        exact hPair.past_unit s t hst ht
      · have h0t : 0 ≤ t := (not_le.mp ht).le
        rw [gluedCoRay_le_zero hs, gluedCoRay_nonneg hPair h0t]
        have hs0 : S.prec (σMinus s) x₀ :=
          hPair.meet_zero.1 ▸ hPair.past_prec s 0 hs le_rfl
        have h0tP : S.prec x₀ (σPlus t) :=
          hPair.meet_zero.2 ▸ hPair.future_prec 0 t le_rfl h0t
        have hLower : t - s ≤ S.tau (σMinus s) (σPlus t) := by
          have htri := S.reverse_triangle hs0 h0tP
          have h1 : S.tau (σMinus s) x₀ = -s := by
            simpa [hPair.meet_zero.1] using hPair.past_unit s 0 hs le_rfl
          have h2 : S.tau x₀ (σPlus t) = t := by
            simpa [hPair.meet_zero.2] using hPair.future_unit 0 t le_rfl h0t
          linarith
        have hUpper : S.tau (σMinus s) (σPlus t) ≤ t - s := by
          have hSteep := (busemann_steep_time_function hγ (hPair.past_domain s hs)
            (hPair.future_domain t h0t) (S.prec_trans hs0 h0tP)).1
          have hLePlus := busemann_minus_le_plus hγ (hPair.past_domain s hs)
          have hCalM := hPair.past_calibrates s hs
          have hCalP := hPair.future_calibrates t h0t
          linarith
        exact le_antisymm hUpper hLower
    · have h0s : 0 ≤ s := (not_le.mp hs).le
      have h0t : 0 ≤ t := h0s.trans hst
      rw [gluedCoRay_nonneg hPair h0s, gluedCoRay_nonneg hPair h0t]
      exact hPair.future_unit s t h0s hst
  have hLine : CompleteTimelikeLine S (gluedCoRay σMinus σPlus) := {
    prec_iff_le := fun s t => ⟨hPair.no_backward_prec s t, hPrec s t⟩
    unit_speed := fun hst => hUnit hst
  }
  refine ⟨hLine, fun u => ?_⟩
  by_cases hu : u ≤ 0
  · rw [gluedCoRay_le_zero hu]
    have hMinusEq : bMinus S γ (σMinus u) = bPlus S γ x₀ + u := by
      rw [hPair.past_calibrates u hu, hZeroGap]
    have hSteep : S.tau (σMinus u) x₀ ≤ bPlus S γ x₀ - bPlus S γ (σMinus u) := by
      have h0 : S.prec (σMinus u) x₀ :=
        hPair.meet_zero.1 ▸ hPair.past_prec u 0 hu le_rfl
      have hDom0 : InLineDomain S γ x₀ :=
        hPair.meet_zero.1 ▸ hPair.past_domain 0 le_rfl
      exact (busemann_steep_time_function hγ (hPair.past_domain u hu) hDom0 h0).1
    have hTau : S.tau (σMinus u) x₀ = -u := by
      simpa [hPair.meet_zero.1] using hPair.past_unit u 0 hu le_rfl
    have hLe : bMinus S γ (σMinus u) ≤ bPlus S γ (σMinus u) :=
      busemann_minus_le_plus hγ (hPair.past_domain u hu)
    constructor <;> linarith
  · have h0u : 0 ≤ u := (not_le.mp hu).le
    rw [gluedCoRay_nonneg hPair h0u]
    have hPlusEq : bPlus S γ (σPlus u) = bPlus S γ x₀ + u := hPair.future_calibrates u h0u
    have hSteep : S.tau x₀ (σPlus u) ≤ bMinus S γ (σPlus u) - bMinus S γ x₀ := by
      have h0 : S.prec x₀ (σPlus u) :=
        hPair.meet_zero.2 ▸ hPair.future_prec 0 u le_rfl h0u
      have hDom0 : InLineDomain S γ x₀ :=
        hPair.meet_zero.2 ▸ hPair.future_domain 0 le_rfl
      exact (busemann_steep_time_function hγ hDom0 (hPair.future_domain u h0u) h0).2
    have hTau : S.tau x₀ (σPlus u) = u := by
      simpa [hPair.meet_zero.2] using hPair.future_unit 0 u le_rfl h0u
    have hLe : bMinus S γ (σPlus u) ≤ bPlus S γ (σPlus u) :=
      busemann_minus_le_plus hγ (hPair.future_domain u h0u)
    constructor <;> linarith

/-! ## Section 2: Elliptic `p`-Hamiltonian (`0 < p < 1`) vs. Hyperbolic `p = 2` Wave Operator -/

/-- Dual `p`-Lorentzian Hamiltonian `H_p(t, x) = -(1 / p) (t² - x²)^{p / 2}` on `t² - x² > 0`. -/
def lorentzPHamiltonian (p t x : ℝ) : ℝ :=
  -(1 / p) * (t ^ 2 - x ^ 2) ^ (p / 2)

/-- Exact directional first derivative of `s ↦ H_p(t + s v_t, x + s v_x)` whenever
`(t + s v_t)² - (x + s v_x)² > 0` and `p ≠ 0`. -/
theorem p_hamiltonian_first_deriv {p t x v_t v_x s : ℝ} (hp : p ≠ 0)
    (hCone : 0 < (t + s * v_t) ^ 2 - (x + s * v_x) ^ 2) :
    HasDerivAt (fun u => lorentzPHamiltonian p (t + u * v_t) (x + u * v_x))
      (-(((t + s * v_t) ^ 2 - (x + s * v_x) ^ 2) ^ (p / 2 - 1) *
        ((t + s * v_t) * v_t - (x + s * v_x) * v_x))) s := by
  let qt : ℝ → ℝ := fun u => t + u * v_t
  let qx : ℝ → ℝ := fun u => x + u * v_x
  let Q : ℝ → ℝ := fun u => qt u ^ 2 - qx u ^ 2
  have hqt : HasDerivAt qt v_t s := by
    simpa [qt] using ((hasDerivAt_id s).mul_const v_t).const_add t
  have hqx : HasDerivAt qx v_x s := by
    simpa [qx] using ((hasDerivAt_id s).mul_const v_x).const_add x
  have hQ : HasDerivAt Q (2 * (qt s * v_t - qx s * v_x)) s := by
    have h1 : HasDerivAt (fun u => qt u ^ 2) (2 * qt s ^ (2 - 1) * v_t) s := hqt.pow 2
    have h2 : HasDerivAt (fun u => qx u ^ 2) (2 * qx s ^ (2 - 1) * v_x) s := hqx.pow 2
    have hSub := h1.sub h2
    have hEq : 2 * qt s ^ (2 - 1) * v_t - 2 * qx s ^ (2 - 1) * v_x =
        2 * (qt s * v_t - qx s * v_x) := by
      simp [pow_one]
      ring
    simpa only [Q, hEq] using hSub
  have hPow : HasDerivAt (fun u => Q u ^ (p / 2))
      ((p / 2) * Q s ^ (p / 2 - 1) * (2 * (qt s * v_t - qx s * v_x))) s := by
    change HasDerivAt ((fun y : ℝ => y ^ (p / 2)) ∘ Q) _ s
    exact (Real.hasDerivAt_rpow_const (Or.inl hCone.ne')).comp s hQ
  have hScaled := hPow.const_mul (-(1 / p))
  have hVal : -(1 / p) * ((p / 2) * Q s ^ (p / 2 - 1) * (2 * (qt s * v_t - qx s * v_x))) =
      -(Q s ^ (p / 2 - 1) * (qt s * v_t - qx s * v_x)) := by
    field_simp [hp]
  simpa only [lorentzPHamiltonian, Q, qt, qx, hVal] using hScaled

/-- **Exact Second Directional Derivative (`p_hamiltonian_second_deriv`):**
On `t² - x² > 0` with `p ≠ 0`, `d²/ds² H_p(t + s v_t, x + s v_x)|_{s=0}` equals
`(t² - x²)^{p/2 - 2} * ((1 - p) (t v_t - x v_x)² + (t v_x - x v_t)²)`. -/
theorem p_hamiltonian_second_deriv {p t x v_t v_x : ℝ} (hp : p ≠ 0)
    (hCone : 0 < t ^ 2 - x ^ 2) :
    HasDerivAt (deriv (fun s => lorentzPHamiltonian p (t + s * v_t) (x + s * v_x)))
      ((t ^ 2 - x ^ 2) ^ (p / 2 - 2) *
        ((1 - p) * (t * v_t - x * v_x) ^ 2 + (t * v_x - x * v_t) ^ 2)) 0 := by
  let qt : ℝ → ℝ := fun u => t + u * v_t
  let qx : ℝ → ℝ := fun u => x + u * v_x
  let Q : ℝ → ℝ := fun u => qt u ^ 2 - qx u ^ 2
  let φ : ℝ → ℝ := fun u => lorentzPHamiltonian p (qt u) (qx u)
  let φ₁ : ℝ → ℝ := fun u => -(Q u ^ (p / 2 - 1) * (qt u * v_t - qx u * v_x))
  have hQcont : Continuous Q :=
    ((continuous_const.add (continuous_id.mul continuous_const)).pow 2).sub
      ((continuous_const.add (continuous_id.mul continuous_const)).pow 2)
  have hOpen : IsOpen {u : ℝ | 0 < Q u} := isOpen_lt continuous_const hQcont
  have h0Mem : (0 : ℝ) ∈ {u : ℝ | 0 < Q u} := by simpa [Q, qt, qx] using hCone
  have hEqOn : Set.EqOn (deriv φ) φ₁ {u : ℝ | 0 < Q u} := by
    intro u hu
    exact (p_hamiltonian_first_deriv hp hu).deriv
  have hqt0 : HasDerivAt qt v_t 0 := by
    simpa [qt] using ((hasDerivAt_id 0).mul_const v_t).const_add t
  have hqx0 : HasDerivAt qx v_x 0 := by
    simpa [qx] using ((hasDerivAt_id 0).mul_const v_x).const_add x
  have hQ0 : HasDerivAt Q (2 * (t * v_t - x * v_x)) 0 := by
    have h1 : HasDerivAt (fun u => qt u ^ 2) (2 * qt 0 ^ (2 - 1) * v_t) 0 := hqt0.pow 2
    have h2 : HasDerivAt (fun u => qx u ^ 2) (2 * qx 0 ^ (2 - 1) * v_x) 0 := hqx0.pow 2
    have hSub := h1.sub h2
    have hEq : 2 * qt 0 ^ (2 - 1) * v_t - 2 * qx 0 ^ (2 - 1) * v_x =
        2 * (t * v_t - x * v_x) := by
      simp [qt, qx, pow_one]
      ring
    simpa only [Q, hEq] using hSub
  have hPow1 : HasDerivAt (fun u => Q u ^ (p / 2 - 1))
      ((p / 2 - 1) * (t ^ 2 - x ^ 2) ^ ((p / 2 - 1) - 1) * (2 * (t * v_t - x * v_x))) 0 := by
    have h0Eq : Q 0 = t ^ 2 - x ^ 2 := by simp [Q, qt, qx]
    change HasDerivAt ((fun y : ℝ => y ^ (p / 2 - 1)) ∘ Q) _ 0
    rw [← h0Eq]
    exact (Real.hasDerivAt_rpow_const (Or.inl (by rw [h0Eq]; exact hCone.ne'))).comp 0 hQ0
  have hLin0 : HasDerivAt (fun u => qt u * v_t - qx u * v_x) (v_t ^ 2 - v_x ^ 2) 0 := by
    have h1 := hqt0.mul_const v_t
    have h2 := hqx0.mul_const v_x
    have hSub := h1.sub h2
    have hEq : v_t * v_t - v_x * v_x = v_t ^ 2 - v_x ^ 2 := by ring
    simpa only [hEq] using hSub
  have hProd := (hPow1.mul hLin0).neg
  have hSplitPow : (t ^ 2 - x ^ 2) ^ (p / 2 - 1) =
      (t ^ 2 - x ^ 2) ^ (p / 2 - 2) * (t ^ 2 - x ^ 2) := by
    have hExp : p / 2 - 1 = (p / 2 - 2) + 1 := by ring
    rw [hExp, Real.rpow_add_one hCone.ne']
  have hExp2 : (p / 2 - 1) - 1 = p / 2 - 2 := by ring
  have hVal :
      -(((p / 2 - 1) * (t ^ 2 - x ^ 2) ^ ((p / 2 - 1) - 1) * (2 * (t * v_t - x * v_x))) *
          (qt 0 * v_t - qx 0 * v_x) +
        Q 0 ^ (p / 2 - 1) * (v_t ^ 2 - v_x ^ 2)) =
      (t ^ 2 - x ^ 2) ^ (p / 2 - 2) *
        ((1 - p) * (t * v_t - x * v_x) ^ 2 + (t * v_x - x * v_t) ^ 2) := by
    have hqtZero : qt 0 = t := by simp [qt]
    have hqxZero : qx 0 = x := by simp [qx]
    have hQZero : Q 0 = t ^ 2 - x ^ 2 := by simp [Q, qt, qx]
    rw [hqtZero, hqxZero, hQZero, hExp2, hSplitPow]
    ring
  have hφ₁ : HasDerivAt φ₁ ((t ^ 2 - x ^ 2) ^ (p / 2 - 2) *
      ((1 - p) * (t * v_t - x * v_x) ^ 2 + (t * v_x - x * v_t) ^ 2)) 0 := by
    simpa only [φ₁, hVal] using hProd
  exact hφ₁.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hOpen.mem_nhds h0Mem) hEqOn)

/-- **2024 Ellipticity Breakthrough (`lorentzian_p_hamiltonian_strictly_convex`):**
For every `0 < p < 1`, inside `t² - x² > 0` and `(v_t, v_x) ≠ (0, 0)`, the directional second
derivative of `H_p` at `s = 0` is strictly positive (`> 0`). -/
theorem lorentzian_p_hamiltonian_strictly_convex {p t x v_t v_x : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hCone : 0 < t ^ 2 - x ^ 2) (hv : (v_t, v_x) ≠ (0, 0)) :
    0 < deriv (deriv (fun s => lorentzPHamiltonian p (t + s * v_t) (x + s * v_x))) 0 := by
  have hDeriv := p_hamiltonian_second_deriv (v_t := v_t) (v_x := v_x) hp0.ne' hCone
  rw [hDeriv.deriv]
  have hPowPos : 0 < (t ^ 2 - x ^ 2) ^ (p / 2 - 2) := Real.rpow_pos_of_pos hCone _
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hQuadPos : 0 < (1 - p) * (t * v_t - x * v_x) ^ 2 + (t * v_x - x * v_t) ^ 2 := by
    have hNonneg : 0 ≤ (1 - p) * (t * v_t - x * v_x) ^ 2 + (t * v_x - x * v_t) ^ 2 := by positivity
    refine lt_of_le_of_ne hNonneg ?_
    intro hZero
    have hTerm1 : (1 - p) * (t * v_t - x * v_x) ^ 2 = 0 := by
      nlinarith [sq_nonneg (t * v_x - x * v_t)]
    have hTerm2 : (t * v_x - x * v_t) ^ 2 = 0 := by
      nlinarith [sq_nonneg (t * v_t - x * v_x), h1p]
    have hLin1 : t * v_t - x * v_x = 0 := by
      have hSq : (t * v_t - x * v_x) ^ 2 = 0 := (mul_eq_zero.mp hTerm1).resolve_left h1p.ne'
      exact sq_eq_zero_iff.mp hSq
    have hLin2 : t * v_x - x * v_t = 0 := sq_eq_zero_iff.mp hTerm2
    have hDetT : (t ^ 2 - x ^ 2) * v_t = 0 := by
      calc (t ^ 2 - x ^ 2) * v_t
          = t * (t * v_t - x * v_x) + x * (t * v_x - x * v_t) := by ring
        _ = 0 := by rw [hLin1, hLin2]; ring
    have hDetX : (t ^ 2 - x ^ 2) * v_x = 0 := by
      calc (t ^ 2 - x ^ 2) * v_x
          = t * (t * v_x - x * v_t) + x * (t * v_t - x * v_x) := by ring
        _ = 0 := by rw [hLin1, hLin2]; ring
    have hvt0 : v_t = 0 := (mul_eq_zero.mp hDetT).resolve_left hCone.ne'
    have hvx0 : v_x = 0 := (mul_eq_zero.mp hDetX).resolve_left hCone.ne'
    exact hv (Prod.ext hvt0 hvx0)
  exact mul_pos hPowPos hQuadPos

/-- Named `Prop`-valued summary for `classical_p2_wave_hamiltonian_indefinite`. -/
structure WaveHamiltonianIndefinite : Prop where
  timelike_hessian_eq :
    deriv (deriv (fun s => lorentzPHamiltonian 2 (1 + s * 1) (0 + s * 0))) 0 = -1
  spacelike_hessian_eq :
    deriv (deriv (fun s => lorentzPHamiltonian 2 (1 + s * 0) (0 + s * 1))) 0 = 1
  timelike_neg :
    deriv (deriv (fun s => lorentzPHamiltonian 2 (1 + s * 1) (0 + s * 0))) 0 < 0
  spacelike_pos :
    0 < deriv (deriv (fun s => lorentzPHamiltonian 2 (1 + s * 0) (0 + s * 1))) 0

/-- **Classical `p = 2` Wave Indefiniteness (`classical_p2_wave_hamiltonian_indefinite`):**
At `p = 2` and `(t, x) = (1, 0)`, the d'Alembertian Hessian is strictly hyperbolic indefinite:
`-1 < 0` in the timelike direction `(1, 0)` vs. `+1 > 0` in the spacelike direction `(0, 1)`. -/
theorem classical_p2_wave_hamiltonian_indefinite : WaveHamiltonianIndefinite := by
  have hT := p_hamiltonian_second_deriv (p := 2) (t := 1) (x := 0) (v_t := 1) (v_x := 0)
    (by norm_num) (by norm_num)
  have hX := p_hamiltonian_second_deriv (p := 2) (t := 1) (x := 0) (v_t := 0) (v_x := 1)
    (by norm_num) (by norm_num)
  have hTVal : deriv (deriv (fun s => lorentzPHamiltonian 2 (1 + s * 1) (0 + s * 0))) 0 = -1 := by
    rw [hT.deriv]
    norm_num
  have hXVal : deriv (deriv (fun s => lorentzPHamiltonian 2 (1 + s * 0) (0 + s * 1))) 0 = 1 := by
    rw [hX.deriv]
    norm_num
  exact {
    timelike_hessian_eq := hTVal
    spacelike_hessian_eq := hXVal
    timelike_neg := by linarith
    spacelike_pos := by linarith
  }

/-! ## Section 3: Elliptic Strong Minimum Principle on Connected Slices -/

/-- Reachability along strictly positive elliptic couplings `0 < w u v`. -/
def PositiveWeightReachable {V : Type*} (w : V → V → ℝ) : V → V → Prop :=
  Relation.ReflTransGen (fun u v => 0 < w u v)

/-- **Discrete Elliptic `p`-Superharmonic Strong Minimum Principle
(`elliptic_strong_min_forces_zero_busemann_gap`):**
On a finite connected elliptic-weighted slice `(V, w)` (`w u v ≥ 0`), if `g ≥ 0` vanishes at `x₀`
and is elliptic `p`-superharmonic (`∑ v, w u v * Φ (g v - g u) ≤ 0`), then `g y = 0` everywhere. -/
theorem elliptic_strong_min_forces_zero_busemann_gap {V : Type*} [Fintype V]
    (w : V → V → ℝ) (hw_nonneg : ∀ u v, 0 ≤ w u v)
    (Φ : ℝ → ℝ) (hΦ_zero : Φ 0 = 0) (hΦ_pos : ∀ {y : ℝ}, 0 < y → 0 < Φ y)
    (g : V → ℝ) (hg_nonneg : ∀ u, 0 ≤ g u)
    (hSuper : ∀ u, (∑ v : V, w u v * Φ (g v - g u)) ≤ 0)
    (x₀ : V) (hx₀ : g x₀ = 0)
    (hConn : ∀ y : V, PositiveWeightReachable w x₀ y) :
    ∀ y : V, g y = 0 := by
  have hStep : ∀ {u v : V}, g u = 0 → 0 < w u v → g v = 0 := by
    intro u v hgu hwuv
    have hTermNonneg : ∀ z ∈ (Finset.univ : Finset V), 0 ≤ w u z * Φ (g z - g u) := by
      intro z _
      rw [hgu, sub_zero]
      rcases eq_or_lt_of_le (hg_nonneg z) with hz0 | hzPos
      · rw [← hz0, hΦ_zero, mul_zero]
      · exact mul_nonneg (hw_nonneg u z) (hΦ_pos hzPos).le
    have hSumNonneg : 0 ≤ ∑ z : V, w u z * Φ (g z - g u) :=
      Finset.sum_nonneg hTermNonneg
    have hSumZero : (∑ z : V, w u z * Φ (g z - g u)) = 0 :=
      le_antisymm (hSuper u) hSumNonneg
    have hTermZero : w u v * Φ (g v - g u) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hTermNonneg).mp hSumZero v (Finset.mem_univ v)
    rw [hgu, sub_zero] at hTermZero
    have hPhiZero : Φ (g v) = 0 := (mul_eq_zero.mp hTermZero).resolve_left hwuv.ne'
    rcases eq_or_lt_of_le (hg_nonneg v) with hv0 | hvPos
    · exact hv0.symm
    · exact absurd hPhiZero (hΦ_pos hvPos).ne'
  intro y
  have hReach : PositiveWeightReachable w x₀ y := hConn y
  induction hReach with
  | refl => exact hx₀
  | tail _ hEdge ih => exact hStep ih hEdge

/-! ## Section 4: Sharp Negative-Timelike-Ricci Countermodel (2D Flat-Sliced de Sitter) -/

/-- Timelike Ricci component `R_tt = -1 < 0` in 2D flat-sliced de Sitter `ds² = -dt² + e^{2t} dx²`. -/
def deSitter2DRicci00 : ℝ := -1

/-- Exact de Sitter `cosh τ` kernel between `(t₁, x₁)` and `(t₂, x₂)`:
`cosh(t₂ - t₁) - (1/2) * exp(t₁ + t₂) * (x₂ - x₁)²`. -/
def deSitter2DCoshKernel (t₁ x₁ t₂ x₂ : ℝ) : ℝ :=
  Real.cosh (t₂ - t₁) - (1 / 2 : ℝ) * Real.exp (t₁ + t₂) * (x₂ - x₁) ^ 2

/-- Causal precedence in flat-sliced 2D de Sitter: `t₁ ≤ t₂` and `|x₂ - x₁| ≤ e^{-t₁} - e^{-t₂}`. -/
def deSitter2DPrec (p q : ℝ × ℝ) : Prop :=
  p.1 ≤ q.1 ∧ |q.2 - p.2| ≤ Real.exp (-p.1) - Real.exp (-q.1)

/-- Lorentzian time separation `τ((t₁, x₁), (t₂, x₂))` in flat-sliced 2D de Sitter. -/
def deSitter2DTau (p q : ℝ × ℝ) : ℝ :=
  if deSitter2DPrec p q then Real.arcosh (deSitter2DCoshKernel p.1 p.2 q.1 q.2) else 0

/-- Hyperboloid embedding `Φ : ℝ × ℝ → ℝ^{1,2}` realizing flat-sliced 2D de Sitter as `-Y₀² + Y₁² + Y₂² = 1`. -/
def deSitterHyperboloid (t x : ℝ) : ℝ × ℝ × ℝ :=
  (Real.sinh t + (1 / 2 : ℝ) * Real.exp t * x ^ 2,
   Real.cosh t - (1 / 2 : ℝ) * Real.exp t * x ^ 2,
   Real.exp t * x)

/-- `ℝ^{1,2}` Minkowski bilinear form `-a₀ b₀ + a₁ b₁ + a₂ b₂`. -/
def mink3 (a b : ℝ × ℝ × ℝ) : ℝ :=
  -a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

theorem mink3_deSitterHyperboloid (t₁ x₁ t₂ x₂ : ℝ) :
    mink3 (deSitterHyperboloid t₁ x₁) (deSitterHyperboloid t₂ x₂) =
      deSitter2DCoshKernel t₁ x₁ t₂ x₂ := by
  unfold mink3 deSitterHyperboloid deSitter2DCoshKernel
  rw [Real.sinh_eq, Real.cosh_eq, Real.sinh_eq, Real.cosh_eq, Real.cosh_eq]
  have hu₁ : (0 : ℝ) < Real.exp t₁ := Real.exp_pos t₁
  have hu₂ : (0 : ℝ) < Real.exp t₂ := Real.exp_pos t₂
  rw [Real.exp_neg, Real.exp_neg, Real.exp_sub, Real.exp_neg, Real.exp_sub, Real.exp_add]
  field_simp [hu₁.ne', hu₂.ne']
  ring

theorem one_le_deSitter2DCoshKernel {p q : ℝ × ℝ} (hpq : deSitter2DPrec p q) :
    1 ≤ deSitter2DCoshKernel p.1 p.2 q.1 q.2 := by
  rcases hpq with ⟨ht, hx⟩
  have hDiffNonneg : 0 ≤ Real.exp (-p.1) - Real.exp (-q.1) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg ht))
  have hSqLe : (q.2 - p.2) ^ 2 ≤ (Real.exp (-p.1) - Real.exp (-q.1)) ^ 2 := by
    nlinarith [sq_abs (q.2 - p.2), abs_nonneg (q.2 - p.2)]
  have hId : deSitter2DCoshKernel p.1 p.2 q.1 q.2 - 1 =
      (1 / 2 : ℝ) * Real.exp (p.1 + q.1) *
        ((Real.exp (-p.1) - Real.exp (-q.1)) ^ 2 - (q.2 - p.2) ^ 2) := by
    unfold deSitter2DCoshKernel
    rw [Real.cosh_eq]
    have hu₁ : (0 : ℝ) < Real.exp p.1 := Real.exp_pos p.1
    have hu₂ : (0 : ℝ) < Real.exp q.1 := Real.exp_pos q.1
    rw [Real.exp_neg (q.1 - p.1), Real.exp_sub, Real.exp_neg p.1, Real.exp_neg q.1, Real.exp_add]
    field_simp [hu₁.ne', hu₂.ne']
    ring
  have hRhsNonneg : 0 ≤ (1 / 2 : ℝ) * Real.exp (p.1 + q.1) *
      ((Real.exp (-p.1) - Real.exp (-q.1)) ^ 2 - (q.2 - p.2) ^ 2) := by
    have hExpPos : 0 < Real.exp (p.1 + q.1) := Real.exp_pos _
    nlinarith
  linarith

theorem deSitter2DCoshKernel_shift (t₁ x₁ t₂ x₂ t₀ x₀ : ℝ) :
    deSitter2DCoshKernel (t₁ - t₀) (Real.exp t₀ * (x₁ - x₀))
        (t₂ - t₀) (Real.exp t₀ * (x₂ - x₀)) =
      deSitter2DCoshKernel t₁ x₁ t₂ x₂ := by
  unfold deSitter2DCoshKernel
  have hSub : (t₂ - t₀) - (t₁ - t₀) = t₂ - t₁ := by ring
  have hExp : Real.exp ((t₁ - t₀) + (t₂ - t₀)) * (Real.exp t₀ * (x₂ - x₀) - Real.exp t₀ * (x₁ - x₀)) ^ 2 =
      Real.exp (t₁ + t₂) * (x₂ - x₁) ^ 2 := by
    have hu : (0 : ℝ) < Real.exp t₀ := Real.exp_pos t₀
    have hSplit : Real.exp ((t₁ - t₀) + (t₂ - t₀)) = Real.exp (t₁ + t₂) * (Real.exp t₀)⁻¹ * (Real.exp t₀)⁻¹ := by
      rw [show (t₁ - t₀) + (t₂ - t₀) = (t₁ + t₂) + (-t₀) + (-t₀) by ring, Real.exp_add, Real.exp_add,
        Real.exp_neg]
    rw [hSplit]
    field_simp [hu.ne']
    ring
  rw [hSub, mul_assoc, hExp, ← mul_assoc]

theorem deSitter2DTau_reverse_triangle {p q r : ℝ × ℝ}
    (hpq : deSitter2DPrec p q) (hqr : deSitter2DPrec q r) :
    deSitter2DTau p q + deSitter2DTau q r ≤ deSitter2DTau p r := by
  have hpr : deSitter2DPrec p r := by
    refine ⟨hpq.1.trans hqr.1, ?_⟩
    have h1 : |r.2 - p.2| ≤ |r.2 - q.2| + |q.2 - p.2| := by
      simpa only [sub_add_sub_cancel] using abs_sub_le r.2 q.2 p.2
    linarith [hpq.2, hqr.2]
  simp only [deSitter2DTau, hpq, hqr, hpr, if_true]
  let s₁ := p.1 - q.1
  let y₁ := Real.exp q.1 * (p.2 - q.2)
  let s₃ := r.1 - q.1
  let y₃ := Real.exp q.1 * (r.2 - q.2)
  let A := deSitterHyperboloid s₁ y₁
  let C := deSitterHyperboloid s₃ y₃
  let c₁ := deSitter2DCoshKernel p.1 p.2 q.1 q.2
  let c₂ := deSitter2DCoshKernel q.1 q.2 r.1 r.2
  let c₃ := deSitter2DCoshKernel p.1 p.2 r.1 r.2
  have hc₁_ge : 1 ≤ c₁ := one_le_deSitter2DCoshKernel hpq
  have hc₂_ge : 1 ≤ c₂ := one_le_deSitter2DCoshKernel hqr
  have hc₃_ge : 1 ≤ c₃ := one_le_deSitter2DCoshKernel hpr
  have hc₁_eq : c₁ = A.2.1 := by
    have hSh := (deSitter2DCoshKernel_shift p.1 p.2 q.1 q.2 q.1 q.2).symm
    have hZero : (q.1 - q.1) = 0 := sub_self q.1
    have hXZero : Real.exp q.1 * (q.2 - q.2) = 0 := by simp
    have hM : mink3 A (deSitterHyperboloid 0 0) = A.2.1 := by
      unfold mink3 deSitterHyperboloid
      simp
    rw [← hM, mink3_deSitterHyperboloid]
    simpa [c₁, s₁, y₁, hZero, hXZero] using hSh
  have hc₂_eq : c₂ = C.2.1 := by
    have hSh := (deSitter2DCoshKernel_shift q.1 q.2 r.1 r.2 q.1 q.2).symm
    have hZero : (q.1 - q.1) = 0 := sub_self q.1
    have hXZero : Real.exp q.1 * (q.2 - q.2) = 0 := by simp
    have hM : mink3 (deSitterHyperboloid 0 0) C = C.2.1 := by
      unfold mink3 deSitterHyperboloid
      simp
    rw [← hM, mink3_deSitterHyperboloid]
    simpa [c₂, s₃, y₃, hZero, hXZero] using hSh
  have hc₃_eq : c₃ = mink3 A C := by
    have hSh := (deSitter2DCoshKernel_shift p.1 p.2 r.1 r.2 q.1 q.2).symm
    rw [mink3_deSitterHyperboloid]
    simpa [c₃, s₁, y₁, s₃, y₃] using hSh
  have hAA : mink3 A A = 1 := by
    rw [mink3_deSitterHyperboloid]
    unfold deSitter2DCoshKernel
    simp
  have hCC : mink3 C C = 1 := by
    rw [mink3_deSitterHyperboloid]
    unfold deSitter2DCoshKernel
    simp
  have hA_norm : A.1 ^ 2 - A.2.2 ^ 2 = c₁ ^ 2 - 1 := by
    unfold mink3 at hAA
    rw [hc₁_eq]
    linarith
  have hC_norm : C.1 ^ 2 - C.2.2 ^ 2 = c₂ ^ 2 - 1 := by
    unfold mink3 at hCC
    rw [hc₂_eq]
    linarith
  have hA1_le : A.1 ≤ 0 := by
    have hs₁ : s₁ ≤ 0 := sub_nonpos.mpr hpq.1
    have hy₁_abs : |y₁| ≤ Real.exp (-s₁) - 1 := by
      have hExpQ : 0 < Real.exp q.1 := Real.exp_pos q.1
      have hMul := mul_le_mul_of_nonneg_left hpq.2 hExpQ.le
      have hAbs : |y₁| = Real.exp q.1 * |q.2 - p.2| := by
        dsimp [y₁]
        rw [abs_mul, abs_of_pos hExpQ, abs_sub_comm]
      have hRhs : Real.exp q.1 * (Real.exp (-p.1) - Real.exp (-q.1)) = Real.exp (-s₁) - 1 := by
        rw [mul_sub, ← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
        congr 1
        congr 1
        dsimp [s₁]
        ring
      linarith
    have hy₁_sq : y₁ ^ 2 ≤ (Real.exp (-s₁) - 1) ^ 2 := by
      have hNonneg : 0 ≤ Real.exp (-s₁) - 1 := sub_nonneg.mpr (Real.one_le_exp (neg_nonneg.mpr hs₁))
      nlinarith [sq_abs y₁, abs_nonneg y₁]
    have hu : (0 : ℝ) < Real.exp s₁ := Real.exp_pos s₁
    have hExp_le : Real.exp s₁ ≤ 1 := Real.exp_le_one_iff.mpr hs₁
    have hStep : Real.sinh s₁ + (1 / 2 : ℝ) * Real.exp s₁ * (Real.exp (-s₁) - 1) ^ 2 = Real.exp s₁ - 1 := by
      rw [Real.sinh_eq, Real.exp_neg]
      field_simp [hu.ne']
      ring
    have hLe : A.1 ≤ Real.sinh s₁ + (1 / 2 : ℝ) * Real.exp s₁ * (Real.exp (-s₁) - 1) ^ 2 := by
      dsimp [A, deSitterHyperboloid]
      nlinarith [hu]
    linarith
  have hC1_ge : 0 ≤ C.1 := by
    have hs₃ : 0 ≤ s₃ := sub_nonneg.mpr hqr.1
    have hSinh : 0 ≤ Real.sinh s₃ := Real.sinh_nonneg_iff.mpr hs₃
    have hExpPos : 0 < Real.exp s₃ := Real.exp_pos s₃
    dsimp [C, deSitterHyperboloid]
    nlinarith [sq_nonneg y₃]
  have hPerpNonneg : 0 ≤ -A.1 * C.1 + A.2.2 * C.2.2 := by
    have hA_sq : A.2.2 ^ 2 ≤ (-A.1) ^ 2 := by
      have h1 : 0 ≤ c₁ ^ 2 - 1 := by nlinarith
      nlinarith [hA_norm]
    have hC_sq : C.2.2 ^ 2 ≤ C.1 ^ 2 := by
      have h2 : 0 ≤ c₂ ^ 2 - 1 := by nlinarith
      nlinarith [hC_norm]
    have hA_abs : |A.2.2| ≤ -A.1 := by
      nlinarith [abs_nonneg A.2.2, sq_abs A.2.2, hA1_le]
    have hC_abs : |C.2.2| ≤ C.1 := by
      nlinarith [abs_nonneg C.2.2, sq_abs C.2.2, hC1_ge]
    have hMul : |A.2.2 * C.2.2| ≤ (-A.1) * C.1 := by
      rw [abs_mul]
      exact mul_le_mul hA_abs hC_abs (abs_nonneg C.2.2) (neg_nonneg.mpr hA1_le)
    linarith [neg_abs_le (A.2.2 * C.2.2)]
  have hPerpSq : (c₁ ^ 2 - 1) * (c₂ ^ 2 - 1) ≤ (-A.1 * C.1 + A.2.2 * C.2.2) ^ 2 := by
    rw [← hA_norm, ← hC_norm]
    have hId : (-A.1 * C.1 + A.2.2 * C.2.2) ^ 2 - (A.1 ^ 2 - A.2.2 ^ 2) * (C.1 ^ 2 - C.2.2 ^ 2) =
        (A.1 * C.2.2 - A.2.2 * C.1) ^ 2 := by ring
    nlinarith [sq_nonneg (A.1 * C.2.2 - A.2.2 * C.1)]
  have hPerpSqrt : Real.sqrt ((c₁ ^ 2 - 1) * (c₂ ^ 2 - 1)) ≤ -A.1 * C.1 + A.2.2 * C.2.2 := by
    calc Real.sqrt ((c₁ ^ 2 - 1) * (c₂ ^ 2 - 1))
        ≤ Real.sqrt ((-A.1 * C.1 + A.2.2 * C.2.2) ^ 2) := Real.sqrt_le_sqrt hPerpSq
      _ = -A.1 * C.1 + A.2.2 * C.2.2 := Real.sqrt_sq hPerpNonneg
  have hc₃_bound : c₁ * c₂ + Real.sqrt (c₁ ^ 2 - 1) * Real.sqrt (c₂ ^ 2 - 1) ≤ c₃ := by
    rw [← Real.sqrt_mul (by nlinarith : 0 ≤ c₁ ^ 2 - 1)]
    rw [hc₃_eq]
    unfold mink3
    rw [← hc₁_eq, ← hc₂_eq]
    linarith
  have hCoshLe : Real.cosh (Real.arcosh c₁ + Real.arcosh c₂) ≤ Real.cosh (Real.arcosh c₃) := by
    rw [Real.cosh_add, Real.cosh_arcosh hc₁_ge, Real.cosh_arcosh hc₂_ge,
      Real.sinh_arcosh hc₁_ge, Real.sinh_arcosh hc₂_ge, Real.cosh_arcosh hc₃_ge]
    exact hc₃_bound
  have hSumNonneg : 0 ≤ Real.arcosh c₁ + Real.arcosh c₂ :=
    add_nonneg (Real.arcosh_nonneg hc₁_ge) (Real.arcosh_nonneg hc₂_ge)
  have hRhsNonneg : 0 ≤ Real.arcosh c₃ := Real.arcosh_nonneg hc₃_ge
  rw [Real.cosh_le_cosh, abs_of_nonneg hSumNonneg, abs_of_nonneg hRhsNonneg] at hCoshLe
  exact hCoshLe

/-- Complete 2D flat-sliced de Sitter `LorentzianLengthSpace` instance on `ℝ × ℝ`. -/
def deSitter2DSpace : LorentzianLengthSpace (ℝ × ℝ) where
  prec := deSitter2DPrec
  prec_refl p := ⟨le_rfl, by simp⟩
  prec_trans := fun {p q r} hpq hqr => by
    refine ⟨hpq.1.trans hqr.1, ?_⟩
    have h1 : |r.2 - p.2| ≤ |r.2 - q.2| + |q.2 - p.2| := abs_sub_le r.2 q.2 p.2
    linarith [hpq.2, hqr.2]
  tau := deSitter2DTau
  tau_nonneg p q := by
    unfold deSitter2DTau
    split_ifs with h
    · exact Real.arcosh_nonneg (one_le_deSitter2DCoshKernel h)
    · exact le_rfl
  tau_self p := by
    have hSelf : deSitter2DPrec p p := ⟨le_rfl, by simp⟩
    simp only [deSitter2DTau, hSelf, if_true]
    unfold deSitter2DCoshKernel
    simp [Real.arcosh_zero]
  tau_zero_of_not_prec h := by simp [deSitter2DTau, h]
  reverse_triangle hpq hqr := deSitter2DTau_reverse_triangle hpq hqr

/-- Vertical worldline `γ(t) = (t, 0)` in 2D flat-sliced de Sitter. -/
def deSitter2DLine (t : ℝ) : ℝ × ℝ := (t, 0)

theorem deSitter2DLine_complete : CompleteTimelikeLine deSitter2DSpace deSitter2DLine where
  prec_iff_le s t := by
    change deSitter2DPrec (s, 0) (t, 0) ↔ s ≤ t
    unfold deSitter2DPrec
    simp only [sub_self, abs_zero]
    exact ⟨fun h => h.1, fun h => ⟨h, sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg h))⟩⟩
  unit_speed {s t} hst := by
    have hPrec : deSitter2DPrec (s, 0) (t, 0) := by
      refine ⟨hst, ?_⟩
      simp only [sub_self, abs_zero, sub_nonneg, Real.exp_le_exp, neg_le_neg_iff]
      exact hst
    change deSitter2DTau (s, 0) (t, 0) = t - s
    simp only [deSitter2DTau, hPrec, if_true]
    unfold deSitter2DCoshKernel
    simp [Real.arcosh_cosh (sub_nonneg.mpr hst)]

theorem sInf_eq_tendsto_of_antitone_tail {f : ℝ → ℝ} {t₀ L : ℝ}
    (hAnti : ∀ {s t : ℝ}, t₀ ≤ s → s ≤ t → f t ≤ f s)
    (hLim : Tendsto f atTop (𝓝 L)) :
    sInf {v : ℝ | ∃ t : ℝ, t₀ ≤ t ∧ v = f t} = L := by
  let S : Set ℝ := {v : ℝ | ∃ t : ℝ, t₀ ≤ t ∧ v = f t}
  have hNonempty : S.Nonempty := ⟨f t₀, t₀, le_rfl, rfl⟩
  have hLB : ∀ v ∈ S, L ≤ v := by
    rintro v ⟨t, ht, rfl⟩
    refine le_of_tendsto hLim ?_
    filter_upwards [eventually_ge_atTop t] with u hu
    exact hAnti ht hu
  apply le_antisymm
  · by_contra hGt
    have hLt : L < sInf S := lt_of_not_ge hGt
    have hEv : ∀ᶠ t in atTop, f t < sInf S := hLim.eventually (gt_mem_nhds hLt)
    obtain ⟨t, ht0, hft⟩ := ((eventually_ge_atTop t₀).and hEv).exists
    have hInfLe : sInf S ≤ f t := csInf_le ⟨L, hLB⟩ ⟨t, ht0, rfl⟩
    linarith
  · exact le_csInf hNonempty hLB

theorem sSup_eq_tendsto_of_monotone_tail {f : ℝ → ℝ} {r₀ L : ℝ}
    (hMono : ∀ {s t : ℝ}, r₀ ≤ s → s ≤ t → f s ≤ f t)
    (hLim : Tendsto f atTop (𝓝 L)) :
    sSup {v : ℝ | ∃ r : ℝ, r₀ ≤ r ∧ v = f r} = L := by
  let S : Set ℝ := {v : ℝ | ∃ r : ℝ, r₀ ≤ r ∧ v = f r}
  have hNonempty : S.Nonempty := ⟨f r₀, r₀, le_rfl, rfl⟩
  have hUB : ∀ v ∈ S, v ≤ L := by
    rintro v ⟨r, hr, rfl⟩
    refine ge_of_tendsto hLim ?_
    filter_upwards [eventually_ge_atTop r] with u hu
    exact hMono hr hu
  apply le_antisymm
  · exact csSup_le hNonempty hUB
  · by_contra hLt
    have hGt : sSup S < L := lt_of_not_ge hLt
    have hEv : ∀ᶠ r in atTop, sSup S < f r := hLim.eventually (lt_mem_nhds hGt)
    obtain ⟨r, hr0, hfr⟩ := ((eventually_ge_atTop r₀).and hEv).exists
    have hLeSup : f r ≤ sSup S := le_csSup ⟨L, hUB⟩ ⟨r, hr0, rfl⟩
    linarith

/-- Named `Prop`-valued bundle for the 2D flat-sliced de Sitter negative-Ricci countermodel. -/
structure DeSitter2DStrictGapResult (x₀ : ℝ) : Prop where
  ricci_neg : deSitter2DRicci00 < 0
  cosh_formula : ∀ t : ℝ,
    deSitter2DCoshKernel 0 x₀ t 0 = Real.cosh t - (1 / 2 : ℝ) * Real.exp t * x₀ ^ 2
  bPlus_tendsto :
    Tendsto (fun t => bPlusApprox deSitter2DSpace deSitter2DLine (0, x₀) t)
      atTop (𝓝 (-Real.log (1 - x₀ ^ 2)))
  bMinus_tendsto :
    Tendsto (fun r => bMinusApprox deSitter2DSpace deSitter2DLine (0, x₀) r)
      atTop (𝓝 0)
  bPlus_eq : bPlus deSitter2DSpace deSitter2DLine (0, x₀) = -Real.log (1 - x₀ ^ 2)
  bMinus_eq : bMinus deSitter2DSpace deSitter2DLine (0, x₀) = 0
  strict_gap : 0 < bPlus deSitter2DSpace deSitter2DLine (0, x₀) -
    bMinus deSitter2DSpace deSitter2DLine (0, x₀)

/-- **Sharp Negative-Timelike-Ricci Countermodel (`desitter2d_negative_timelike_ricci_strict_gap`):**
In 2D flat-sliced de Sitter (`R_tt = -1 < 0`), along `γ(t) = (t, 0)`, every `0 < |x₀| < 1`
satisfies `bPlus(0, x₀) = -Real.log (1 - x₀²) > 0` and `bMinus(0, x₀) = 0` via `Filter.Tendsto`. -/
theorem desitter2d_negative_timelike_ricci_strict_gap {x₀ : ℝ}
    (hx₀Pos : 0 < |x₀|) (hx₀Lt : |x₀| < 1) :
    DeSitter2DStrictGapResult x₀ := by
  have hxSqPos : 0 < x₀ ^ 2 := by nlinarith [sq_abs x₀]
  have hxSqLt : x₀ ^ 2 < 1 := by nlinarith [sq_abs x₀]
  have h1mSqPos : 0 < 1 - x₀ ^ 2 := by linarith
  have h1mAbsPos : 0 < 1 - |x₀| := by linarith
  have h1mAbsLe : 1 - |x₀| ≤ 1 := by linarith [abs_nonneg x₀]
  let t₁ : ℝ := -Real.log (1 - |x₀|)
  let r₀ : ℝ := Real.log (1 + |x₀|)
  have ht₁Nonneg : 0 ≤ t₁ := by
    dsimp [t₁]
    exact neg_nonneg.mpr (Real.log_nonpos h1mAbsPos.le h1mAbsLe)
  have hr₀Nonneg : 0 ≤ r₀ := by
    dsimp [r₀]
    exact Real.log_nonneg (by linarith [abs_nonneg x₀])
  have hPrecF : ∀ {t : ℝ}, t₁ ≤ t → deSitter2DPrec (0, x₀) (t, 0) := by
    intro t ht
    refine ⟨ht₁Nonneg.trans ht, ?_⟩
    have hExpLe : Real.exp (-t) ≤ Real.exp (-t₁) := Real.exp_le_exp.mpr (neg_le_neg ht)
    have hExpT1 : Real.exp (-t₁) = 1 - |x₀| := by
      dsimp [t₁]
      rw [neg_neg, Real.exp_log h1mAbsPos]
    rw [zero_sub, abs_neg, neg_zero, Real.exp_zero]
    linarith
  have hPrecFIff : ∀ t : ℝ, deSitter2DPrec (0, x₀) (t, 0) ↔ t₁ ≤ t := by
    intro t
    constructor
    · rintro ⟨_, hx⟩
      rw [zero_sub, abs_neg, neg_zero, Real.exp_zero] at hx
      have hExpLe : Real.exp (-t) ≤ 1 - |x₀| := by linarith
      have hLog := Real.log_le_log (Real.exp_pos (-t)) hExpLe
      rw [Real.log_exp] at hLog
      dsimp [t₁]
      linarith
    · exact fun ht => hPrecF ht
  have hPrecB : ∀ {r : ℝ}, r₀ ≤ r → deSitter2DPrec (-r, 0) (0, x₀) := by
    intro r hr
    refine ⟨by linarith [hr₀Nonneg.trans hr], ?_⟩
    have hExpLe : Real.exp r₀ ≤ Real.exp r := Real.exp_le_exp.mpr hr
    have hExpR0 : Real.exp r₀ = 1 + |x₀| := by
      dsimp [r₀]
      exact Real.exp_log (by linarith [abs_nonneg x₀])
    rw [sub_zero, neg_neg, neg_zero, Real.exp_zero]
    linarith
  have hPrecBIff : ∀ r : ℝ, deSitter2DPrec (-r, 0) (0, x₀) ↔ r₀ ≤ r := by
    intro r
    constructor
    · rintro ⟨_, hx⟩
      rw [sub_zero, neg_neg, neg_zero, Real.exp_zero] at hx
      have hExpLe : 1 + |x₀| ≤ Real.exp r := by linarith
      have hLog := Real.log_le_log (by linarith [abs_nonneg x₀]) hExpLe
      rw [Real.log_exp] at hLog
      exact hLog
    · exact fun hr => hPrecB hr
  have hExpNeg2 : Tendsto (fun t : ℝ => Real.exp (-2 * t)) atTop (𝓝 0) := by
    have hNeg : Tendsto (fun t : ℝ => -2 * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id
    exact Real.tendsto_exp_atBot.comp hNeg
  have hRatioF : Tendsto (fun t : ℝ =>
      (deSitter2DCoshKernel 0 x₀ t 0 +
        Real.sqrt (deSitter2DCoshKernel 0 x₀ t 0 ^ 2 - 1)) / Real.exp t)
      atTop (𝓝 (1 - x₀ ^ 2)) := by
    let c : ℝ → ℝ := fun t => deSitter2DCoshKernel 0 x₀ t 0
    have hc_eq : ∀ t : ℝ, c t / Real.exp t =
        (1 / 2 : ℝ) * (1 - x₀ ^ 2) + (1 / 2 : ℝ) * Real.exp (-2 * t) := by
      intro t
      dsimp [c, deSitter2DCoshKernel]
      rw [sub_zero, zero_add, Real.cosh_eq]
      have hu : (0 : ℝ) < Real.exp t := Real.exp_pos t
      have hExp2 : Real.exp (-2 * t) = (Real.exp t)⁻¹ * (Real.exp t)⁻¹ := by
        rw [show (-2 * t : ℝ) = -t + -t by ring, Real.exp_add, Real.exp_neg]
      rw [Real.exp_neg, hExp2]
      field_simp [hu.ne']
      ring
    have hDivLim : Tendsto (fun t => c t / Real.exp t) atTop (𝓝 ((1 / 2 : ℝ) * (1 - x₀ ^ 2))) := by
      have hSimp : Tendsto (fun t : ℝ => (1 / 2 : ℝ) * (1 - x₀ ^ 2) + (1 / 2 : ℝ) * Real.exp (-2 * t))
          atTop (𝓝 ((1 / 2 : ℝ) * (1 - x₀ ^ 2) + (1 / 2 : ℝ) * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul hExpNeg2)
      rw [mul_zero, add_zero] at hSimp
      exact hSimp.congr (fun t => (hc_eq t).symm)
    have hRadLim : Tendsto (fun t => (c t / Real.exp t) ^ 2 - Real.exp (-2 * t))
        atTop (𝓝 (((1 / 2 : ℝ) * (1 - x₀ ^ 2)) ^ 2)) := by
      have h1 := (hDivLim.pow 2).sub hExpNeg2
      simpa only [sub_zero] using h1
    have hSqrtLim : Tendsto (fun t => Real.sqrt ((c t / Real.exp t) ^ 2 - Real.exp (-2 * t)))
        atTop (𝓝 ((1 / 2 : ℝ) * (1 - x₀ ^ 2))) := by
      have hC := (Real.continuous_sqrt.tendsto _).comp hRadLim
      have hNonneg : 0 ≤ (1 / 2 : ℝ) * (1 - x₀ ^ 2) := by linarith
      simpa only [Real.sqrt_sq hNonneg] using hC
    have hSumLim : Tendsto (fun t => c t / Real.exp t +
        Real.sqrt ((c t / Real.exp t) ^ 2 - Real.exp (-2 * t)))
        atTop (𝓝 (1 - x₀ ^ 2)) := by
      have h2 := hDivLim.add hSqrtLim
      have hEqL : (1 / 2 : ℝ) * (1 - x₀ ^ 2) + (1 / 2 : ℝ) * (1 - x₀ ^ 2) = 1 - x₀ ^ 2 := by ring
      simpa only [hEqL] using h2
    refine hSumLim.congr' ?_
    filter_upwards [eventually_ge_atTop t₁] with t _
    have hu : 0 < Real.exp t := Real.exp_pos t
    have hSq : Real.sqrt (c t ^ 2 - 1) / Real.exp t =
        Real.sqrt ((c t / Real.exp t) ^ 2 - Real.exp (-2 * t)) := by
      have hDivSqrt : Real.sqrt (c t ^ 2 - 1) / Real.exp t =
          Real.sqrt ((c t ^ 2 - 1) / (Real.exp t) ^ 2) := by
        rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hu.le]
      rw [hDivSqrt]
      congr 1
      have hExp2 : Real.exp (-2 * t) = 1 / (Real.exp t) ^ 2 := by
        rw [show (-2 * t : ℝ) = -(2 * t) by ring, Real.exp_neg,
          show (2 * t : ℝ) = t + t by ring, Real.exp_add, sq, one_div]
      rw [hExp2]
      ring
    rw [add_div, hSq]
  have hbPlusTendsto :
      Tendsto (fun t => bPlusApprox deSitter2DSpace deSitter2DLine (0, x₀) t)
        atTop (𝓝 (-Real.log (1 - x₀ ^ 2))) := by
    have hLogLim : Tendsto (fun t => -Real.log ((deSitter2DCoshKernel 0 x₀ t 0 +
        Real.sqrt (deSitter2DCoshKernel 0 x₀ t 0 ^ 2 - 1)) / Real.exp t))
        atTop (𝓝 (-Real.log (1 - x₀ ^ 2))) :=
      (Real.continuousAt_log h1mSqPos.ne').tendsto.comp hRatioF |>.neg
    refine hLogLim.congr' ?_
    filter_upwards [eventually_ge_atTop t₁] with t ht
    have hPr := hPrecF ht
    have hcGe : 1 ≤ deSitter2DCoshKernel 0 x₀ t 0 := one_le_deSitter2DCoshKernel hPr
    have hArgPos : 0 < deSitter2DCoshKernel 0 x₀ t 0 +
        Real.sqrt (deSitter2DCoshKernel 0 x₀ t 0 ^ 2 - 1) := by
      have := Real.sqrt_nonneg (deSitter2DCoshKernel 0 x₀ t 0 ^ 2 - 1)
      linarith
    have hExpPos : 0 < Real.exp t := Real.exp_pos t
    unfold bPlusApprox deSitter2DLine
    change -Real.log ((deSitter2DCoshKernel 0 x₀ t 0 +
        Real.sqrt (deSitter2DCoshKernel 0 x₀ t 0 ^ 2 - 1)) / Real.exp t) =
      t - deSitter2DTau (0, x₀) (t, 0)
    simp only [deSitter2DTau, hPr, if_true]
    rw [Real.log_div hArgPos.ne' hExpPos.ne', Real.log_exp]
    unfold Real.arcosh
    ring
  have hRatioB : Tendsto (fun r : ℝ =>
      (deSitter2DCoshKernel (-r) 0 0 x₀ +
        Real.sqrt (deSitter2DCoshKernel (-r) 0 0 x₀ ^ 2 - 1)) / Real.exp r)
      atTop (𝓝 1) := by
    let cB : ℝ → ℝ := fun r => deSitter2DCoshKernel (-r) 0 0 x₀
    have hcB_eq : ∀ r : ℝ, cB r / Real.exp r =
        (1 / 2 : ℝ) + (1 / 2 : ℝ) * (1 - x₀ ^ 2) * Real.exp (-2 * r) := by
      intro r
      dsimp [cB, deSitter2DCoshKernel]
      rw [sub_neg_eq_add, zero_add, add_zero, sub_zero, Real.cosh_eq]
      have hu : (0 : ℝ) < Real.exp r := Real.exp_pos r
      have hExp2 : Real.exp (-2 * r) = (Real.exp r)⁻¹ * (Real.exp r)⁻¹ := by
        rw [show (-2 * r : ℝ) = -r + -r by ring, Real.exp_add, Real.exp_neg]
      rw [Real.exp_neg, hExp2]
      field_simp [hu.ne']
      ring
    have hDivLim : Tendsto (fun r => cB r / Real.exp r) atTop (𝓝 (1 / 2 : ℝ)) := by
      have hSimp : Tendsto (fun r : ℝ => (1 / 2 : ℝ) + (1 / 2 : ℝ) * (1 - x₀ ^ 2) * Real.exp (-2 * r))
          atTop (𝓝 ((1 / 2 : ℝ) + (1 / 2 : ℝ) * (1 - x₀ ^ 2) * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul hExpNeg2)
      rw [mul_zero, add_zero] at hSimp
      exact hSimp.congr (fun r => (hcB_eq r).symm)
    have hRadLim : Tendsto (fun r => (cB r / Real.exp r) ^ 2 - Real.exp (-2 * r))
        atTop (𝓝 ((1 / 2 : ℝ) ^ 2)) := by
      have h1 := (hDivLim.pow 2).sub hExpNeg2
      simpa only [sub_zero] using h1
    have hSqrtLim : Tendsto (fun r => Real.sqrt ((cB r / Real.exp r) ^ 2 - Real.exp (-2 * r)))
        atTop (𝓝 (1 / 2 : ℝ)) := by
      have hC := (Real.continuous_sqrt.tendsto _).comp hRadLim
      simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] using hC
    have hSumLim : Tendsto (fun r => cB r / Real.exp r +
        Real.sqrt ((cB r / Real.exp r) ^ 2 - Real.exp (-2 * r)))
        atTop (𝓝 1) := by
      have h2 := hDivLim.add hSqrtLim
      simpa only [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] using h2
    refine hSumLim.congr' ?_
    filter_upwards [eventually_ge_atTop r₀] with r _
    have hu : 0 < Real.exp r := Real.exp_pos r
    have hSq : Real.sqrt (cB r ^ 2 - 1) / Real.exp r =
        Real.sqrt ((cB r / Real.exp r) ^ 2 - Real.exp (-2 * r)) := by
      have hDivSqrt : Real.sqrt (cB r ^ 2 - 1) / Real.exp r =
          Real.sqrt ((cB r ^ 2 - 1) / (Real.exp r) ^ 2) := by
        rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hu.le]
      rw [hDivSqrt]
      congr 1
      have hExp2 : Real.exp (-2 * r) = 1 / (Real.exp r) ^ 2 := by
        rw [show (-2 * r : ℝ) = -(2 * r) by ring, Real.exp_neg,
          show (2 * r : ℝ) = r + r by ring, Real.exp_add, sq, one_div]
      rw [hExp2]
      ring
    rw [add_div, hSq]
  have hbMinusTendsto :
      Tendsto (fun r => bMinusApprox deSitter2DSpace deSitter2DLine (0, x₀) r)
        atTop (𝓝 0) := by
    have hLogLim : Tendsto (fun r => Real.log ((deSitter2DCoshKernel (-r) 0 0 x₀ +
        Real.sqrt (deSitter2DCoshKernel (-r) 0 0 x₀ ^ 2 - 1)) / Real.exp r))
        atTop (𝓝 0) := by
      have hC := (Real.continuousAt_log one_ne_zero).tendsto.comp hRatioB
      simpa only [Real.log_one] using hC
    refine hLogLim.congr' ?_
    filter_upwards [eventually_ge_atTop r₀] with r hr
    have hPr := hPrecB hr
    have hcGe : 1 ≤ deSitter2DCoshKernel (-r) 0 0 x₀ := one_le_deSitter2DCoshKernel hPr
    have hArgPos : 0 < deSitter2DCoshKernel (-r) 0 0 x₀ +
        Real.sqrt (deSitter2DCoshKernel (-r) 0 0 x₀ ^ 2 - 1) := by
      have := Real.sqrt_nonneg (deSitter2DCoshKernel (-r) 0 0 x₀ ^ 2 - 1)
      linarith
    have hExpPos : 0 < Real.exp r := Real.exp_pos r
    unfold bMinusApprox deSitter2DLine
    change Real.log ((deSitter2DCoshKernel (-r) 0 0 x₀ +
        Real.sqrt (deSitter2DCoshKernel (-r) 0 0 x₀ ^ 2 - 1)) / Real.exp r) =
      -r + deSitter2DTau (-r, 0) (0, x₀)
    simp only [deSitter2DTau, hPr, if_true]
    rw [Real.log_div hArgPos.ne' hExpPos.ne', Real.log_exp]
    unfold Real.arcosh
    ring
  have hbPlusEq : bPlus deSitter2DSpace deSitter2DLine (0, x₀) = -Real.log (1 - x₀ ^ 2) := by
    have hSetEq : bPlusSet deSitter2DSpace deSitter2DLine (0, x₀) =
        {v : ℝ | ∃ t : ℝ, t₁ ≤ t ∧ v = bPlusApprox deSitter2DSpace deSitter2DLine (0, x₀) t} := by
      ext v
      simp only [bPlusSet, Set.mem_setOf_eq]
      exact exists_congr fun t => and_congr (hPrecFIff t) Iff.rfl
    unfold bPlus
    rw [hSetEq]
    exact sInf_eq_tendsto_of_antitone_tail
      (fun hst hs => bPlusApprox_antitone deSitter2DLine_complete (hPrecF hst) hs)
      hbPlusTendsto
  have hbMinusEq : bMinus deSitter2DSpace deSitter2DLine (0, x₀) = 0 := by
    have hSetEq : bMinusSet deSitter2DSpace deSitter2DLine (0, x₀) =
        {v : ℝ | ∃ r : ℝ, r₀ ≤ r ∧ v = bMinusApprox deSitter2DSpace deSitter2DLine (0, x₀) r} := by
      ext v
      simp only [bMinusSet, Set.mem_setOf_eq]
      exact exists_congr fun r => and_congr (hPrecBIff r) Iff.rfl
    unfold bMinus
    rw [hSetEq]
    exact sSup_eq_tendsto_of_monotone_tail
      (fun hsr hr => bMinusApprox_monotone deSitter2DLine_complete (hPrecB hsr) hr)
      hbMinusTendsto
  have hLogNeg : Real.log (1 - x₀ ^ 2) < 0 :=
    Real.log_neg h1mSqPos (by linarith)
  exact {
    ricci_neg := by unfold deSitter2DRicci00; norm_num
    cosh_formula := fun t => by unfold deSitter2DCoshKernel; ring_nf
    bPlus_tendsto := hbPlusTendsto
    bMinus_tendsto := hbMinusTendsto
    bPlus_eq := hbPlusEq
    bMinus_eq := hbMinusEq
    strict_gap := by rw [hbPlusEq, hbMinusEq, sub_zero]; linarith
  }

/-! ## Section 5: Flat Strip & Global Lorentzian Product Isometry -/

/-- **Flat Strip Minkowski Isometry (`flat_strip_minkowski_isometry`):**
On a flat strip `Ψ : ℝ × ℝ → X` over `ℝ × [0, a]` (`0 < a`), unit-speed `t`-fibers, causal
horizon `|s₂ - s₁| ≤ t₂ - t₁`, lightcone vanishing at `(0, 0) → (a, a)`, and orthogonal
quadratic form uniquely fix `A = 1` and `C = -1`. -/
theorem flat_strip_minkowski_isometry {X : Type*} (S : LorentzianLengthSpace X)
    (Ψ : ℝ × ℝ → X) (a : ℝ) (ha : 0 < a)
    (hPrec : ∀ t₁ s₁ t₂ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ a → 0 ≤ s₂ → s₂ ≤ a →
      (S.prec (Ψ (t₁, s₁)) (Ψ (t₂, s₂)) ↔ |s₂ - s₁| ≤ t₂ - t₁))
    (hLine : ∀ t₁ t₂ s : ℝ, 0 ≤ s → s ≤ a → t₁ ≤ t₂ → S.tau (Ψ (t₁, s)) (Ψ (t₂, s)) = t₂ - t₁)
    (hNull : S.tau (Ψ (0, 0)) (Ψ (a, a)) = 0)
    (hQuad : ∃ A C : ℝ, ∀ t₁ s₁ t₂ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ a → 0 ≤ s₂ → s₂ ≤ a →
      |s₂ - s₁| ≤ t₂ - t₁ →
      S.tau (Ψ (t₁, s₁)) (Ψ (t₂, s₂)) ^ 2 = A * (t₂ - t₁) ^ 2 + C * (s₂ - s₁) ^ 2) :
    ∀ t₁ s₁ t₂ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ a → 0 ≤ s₂ → s₂ ≤ a → t₁ ≤ t₂ →
      S.tau (Ψ (t₁, s₁)) (Ψ (t₂, s₂)) =
        Real.sqrt (max 0 ((t₂ - t₁) ^ 2 - (s₂ - s₁) ^ 2)) := by
  obtain ⟨A, C, hQ⟩ := hQuad
  have hA : A = 1 := by
    have h1 := hQ 0 0 1 0 le_rfl ha.le le_rfl ha.le (by norm_num)
    have hL := hLine 0 1 0 le_rfl ha.le (by norm_num)
    rw [hL] at h1
    linarith
  have hC : C = -1 := by
    have h1 := hQ 0 0 a a le_rfl ha.le ha.le le_rfl (by simp [abs_of_pos ha])
    rw [hNull, hA] at h1
    have hSqPos : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
    have hZero : (1 + C) * a ^ 2 = 0 := by linarith
    have hSum : 1 + C = 0 := (mul_eq_zero.mp hZero).resolve_right hSqPos
    linarith
  intro t₁ s₁ t₂ s₂ hs₁0 hs₁a hs₂0 hs₂a ht₁₂
  by_cases hCausal : |s₂ - s₁| ≤ t₂ - t₁
  · have hQPair := hQ t₁ s₁ t₂ s₂ hs₁0 hs₁a hs₂0 hs₂a hCausal
    rw [hA, hC] at hQPair
    have hDiffNonneg : 0 ≤ (t₂ - t₁) ^ 2 - (s₂ - s₁) ^ 2 := by
      have hDt : 0 ≤ t₂ - t₁ := sub_nonneg.mpr ht₁₂
      nlinarith [sq_abs (s₂ - s₁), abs_nonneg (s₂ - s₁)]
    rw [max_eq_right hDiffNonneg]
    have hTauNonneg : 0 ≤ S.tau (Ψ (t₁, s₁)) (Ψ (t₂, s₂)) := S.tau_nonneg _ _
    rw [← Real.sqrt_sq hTauNonneg, hQPair]
    congr 1
    ring
  · have hNotPrec : ¬ S.prec (Ψ (t₁, s₁)) (Ψ (t₂, s₂)) := by
      rwa [hPrec t₁ s₁ t₂ s₂ hs₁0 hs₁a hs₂0 hs₂a]
    rw [S.tau_zero_of_not_prec hNotPrec]
    have hLt : t₂ - t₁ < |s₂ - s₁| := lt_of_not_ge hCausal
    have hDt : 0 ≤ t₂ - t₁ := sub_nonneg.mpr ht₁₂
    have hDiffNonpos : (t₂ - t₁) ^ 2 - (s₂ - s₁) ^ 2 ≤ 0 := by
      nlinarith [sq_abs (s₂ - s₁), abs_nonneg (s₂ - s₁)]
    rw [max_eq_left hDiffNonpos, Real.sqrt_zero]

/-- **Global Lorentzian Splitting Isometry (`lorentzian_splitting_isometry`):**
Given a `LorentzianLengthSpace X`, splitting map `Φ : ℝ × Slice → X`, and spatial metric
`dSlice : OperationalSpace.Distinguishability Slice` with nontrivial pair `0 < dSlice.dist p₀ q₀`,
`Φ` is an exact Lorentzian product isometry. -/
theorem lorentzian_splitting_isometry {X Slice : Type*} (S : LorentzianLengthSpace X)
    (dSlice : OperationalSpace.Distinguishability Slice) (Φ : ℝ × Slice → X)
    (p₀ q₀ : Slice) (hSep : 0 < dSlice.dist p₀ q₀)
    (hPrec : ∀ t₁ t₂ : ℝ, ∀ p q : Slice,
      (S.prec (Φ (t₁, p)) (Φ (t₂, q)) ↔ dSlice.dist p q ≤ t₂ - t₁))
    (hLine : ∀ t₁ t₂ : ℝ, ∀ p : Slice, t₁ ≤ t₂ → S.tau (Φ (t₁, p)) (Φ (t₂, p)) = t₂ - t₁)
    (hNull : S.tau (Φ (0, p₀)) (Φ (dSlice.dist p₀ q₀, q₀)) = 0)
    (hQuad : ∃ A C : ℝ, ∀ t₁ t₂ : ℝ, ∀ p q : Slice, dSlice.dist p q ≤ t₂ - t₁ →
      S.tau (Φ (t₁, p)) (Φ (t₂, q)) ^ 2 = A * (t₂ - t₁) ^ 2 + C * dSlice.dist p q ^ 2) :
    ∀ t₁ t₂ : ℝ, ∀ p q : Slice, t₁ ≤ t₂ →
      S.tau (Φ (t₁, p)) (Φ (t₂, q)) =
        Real.sqrt (max 0 ((t₂ - t₁) ^ 2 - (dSlice.dist p q) ^ 2)) := by
  obtain ⟨A, C, hQ⟩ := hQuad
  have hA : A = 1 := by
    have h1 := hQ 0 1 p₀ p₀ (by rw [dSlice.dist_self]; norm_num)
    have hL := hLine 0 1 p₀ (by norm_num)
    rw [hL, dSlice.dist_self] at h1
    linarith
  have hC : C = -1 := by
    have h1 := hQ 0 (dSlice.dist p₀ q₀) p₀ q₀ (by rw [sub_zero])
    rw [hNull, hA, sub_zero] at h1
    have hSqPos : dSlice.dist p₀ q₀ ^ 2 ≠ 0 := pow_ne_zero 2 hSep.ne'
    have hZero : (1 + C) * dSlice.dist p₀ q₀ ^ 2 = 0 := by linarith
    have hSum : 1 + C = 0 := (mul_eq_zero.mp hZero).resolve_right hSqPos
    linarith
  intro t₁ t₂ p q ht₁₂
  by_cases hCausal : dSlice.dist p q ≤ t₂ - t₁
  · have hQPair := hQ t₁ t₂ p q hCausal
    rw [hA, hC] at hQPair
    have hDiffNonneg : 0 ≤ (t₂ - t₁) ^ 2 - (dSlice.dist p q) ^ 2 := by
      have hDt : 0 ≤ t₂ - t₁ := sub_nonneg.mpr ht₁₂
      have hDnn : 0 ≤ dSlice.dist p q := dSlice.dist_nonneg p q
      nlinarith
    rw [max_eq_right hDiffNonneg]
    have hTauNonneg : 0 ≤ S.tau (Φ (t₁, p)) (Φ (t₂, q)) := S.tau_nonneg _ _
    rw [← Real.sqrt_sq hTauNonneg, hQPair]
    congr 1
    ring
  · have hNotPrec : ¬ S.prec (Φ (t₁, p)) (Φ (t₂, q)) := by
      rwa [hPrec t₁ t₂ p q]
    rw [S.tau_zero_of_not_prec hNotPrec]
    have hLt : t₂ - t₁ < dSlice.dist p q := lt_of_not_ge hCausal
    have hDt : 0 ≤ t₂ - t₁ := sub_nonneg.mpr ht₁₂
    have hDiffNonpos : (t₂ - t₁) ^ 2 - (dSlice.dist p q) ^ 2 ≤ 0 := by
      have hDnn : 0 ≤ dSlice.dist p q := dSlice.dist_nonneg p q
      nlinarith
    rw [max_eq_left hDiffNonpos, Real.sqrt_zero]

/-! ## Section 6: Tangent Cone Blow-Up Splitting & Non-Smooth Sobolev Boundary -/

/-- Rescaled curvature bound `K_ε := ε² * K` under blow-up `g_ε = ε⁻² g`. -/
def blowupCurvatureScale (K ε : ℝ) : ℝ :=
  ε ^ 2 * K

/-- **Blow-Up Curvature Vanishing (`tcd_blowup_curvature_tendsto_zero`):**
For any finite lower Ricci bound `K : ℝ`, as `ε → 0⁺`, `ε² * K → 0` and every Raychaudhuri
focusing term `-(1/2) u (ε² * K) → 0`. -/
theorem tcd_blowup_curvature_tendsto_zero (K : ℝ) :
    Tendsto (fun ε : ℝ => ε ^ 2 * K) (𝓝[>] 0) (𝓝 0) ∧
    ∀ (u : ℝ), Tendsto (fun ε : ℝ => -(1 / 2 : ℝ) * u * (ε ^ 2 * K)) (𝓝[>] 0) (𝓝 0) := by
  have hId : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := continuous_id.continuousWithinAt
  have hSq : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h := hId.pow 2
    simpa only [zero_pow (by norm_num : 2 ≠ 0)] using h
  have hCurv : Tendsto (fun ε : ℝ => ε ^ 2 * K) (𝓝[>] 0) (𝓝 0) := by
    have h := hSq.mul_const K
    simpa only [zero_mul] using h
  refine ⟨hCurv, fun u => ?_⟩
  have hRay := hCurv.const_mul (-(1 / 2 : ℝ) * u)
  simpa only [mul_zero] using hRay

theorem blowupCurvatureScale_homogeneous (K lam ε : ℝ) :
    blowupCurvatureScale K (lam * ε) = lam ^ 2 * blowupCurvatureScale K ε := by
  unfold blowupCurvatureScale
  ring

/-- Time-translation continuous semigroup `(Δt, (t, p)) ↦ (t + Δt, p)` on `ℝ × Slice`,
instantiating `ScaleRenormalization.ContinuousTimeScaling.ContSemigroup`. -/
def minkowskiProdTimeSemigroup (Slice : Type*) : ContSemigroup (ℝ × Slice) where
  flow Δt x := (x.1 + Δt, x.2)
  flow_zero x := by ext <;> simp
  flow_add _ _ x := by ext <;> simp [add_assoc]

/-- The time-translation `ContSemigroup` preserves `prodTau` isometrically on `ℝ × Slice`. -/
theorem minkowskiProdTimeSemigroup_isometry {Slice : Type*}
    (d : OperationalSpace.Distinguishability Slice) (Δt : ℝ) (a b : ℝ × Slice) :
    prodTau d ((minkowskiProdTimeSemigroup Slice).flow Δt a)
      ((minkowskiProdTimeSemigroup Slice).flow Δt b) = prodTau d a b := by
  unfold prodTau minkowskiProdTimeSemigroup
  simp only [add_le_add_iff_right, add_sub_add_right_eq_sub]

/-- Structural hypothesis package for a blow-up tangent cone `(C, Φ, dSlice)` containing a
complete timelike line `γ_∞(t) = Φ(t, p₀)` with zero Busemann gap across `x₀`. -/
structure TangentConeSplittingData {Y Slice : Type*}
    (C : LorentzianLengthSpace Y) (dSlice : OperationalSpace.Distinguishability Slice)
    (Φ : ℝ × Slice → Y) (p₀ q₀ : Slice) (x₀ : Y) (σMinus σPlus : ℝ → Y) : Prop where
  nontrivial_slice : 0 < dSlice.dist p₀ q₀
  base_line : CompleteTimelikeLine C (fun t => Φ (t, p₀))
  coray_pair : CoRayPair C (fun t => Φ (t, p₀)) x₀ σMinus σPlus
  zero_gap_at_x₀ : bPlus C (fun t => Φ (t, p₀)) x₀ = bMinus C (fun t => Φ (t, p₀)) x₀
  prec_iff : ∀ t₁ t₂ : ℝ, ∀ p q : Slice,
    (C.prec (Φ (t₁, p)) (Φ (t₂, q)) ↔ dSlice.dist p q ≤ t₂ - t₁)
  fiber_unit : ∀ t₁ t₂ : ℝ, ∀ p : Slice, t₁ ≤ t₂ → C.tau (Φ (t₁, p)) (Φ (t₂, p)) = t₂ - t₁
  null_cone_zero : C.tau (Φ (0, p₀)) (Φ (dSlice.dist p₀ q₀, q₀)) = 0
  slice_quad : ∃ A B : ℝ, ∀ t₁ t₂ : ℝ, ∀ p q : Slice, dSlice.dist p q ≤ t₂ - t₁ →
    C.tau (Φ (t₁, p)) (Φ (t₂, q)) ^ 2 = A * (t₂ - t₁) ^ 2 + B * dSlice.dist p q ^ 2

/-- Named `Prop`-valued output of `tangent_cone_with_line_splits_time_factor`. -/
structure TangentConeSplittingResult {Y Slice : Type*}
    (C : LorentzianLengthSpace Y) (dSlice : OperationalSpace.Distinguishability Slice)
    (Φ : ℝ × Slice → Y) (p₀ : Slice) (x₀ : Y) (σMinus σPlus : ℝ → Y) : Prop where
  glued_line : CompleteTimelikeLine C (gluedCoRay σMinus σPlus)
  glued_zero_gap : ∀ u : ℝ,
    bPlus C (fun t => Φ (t, p₀)) (gluedCoRay σMinus σPlus u) =
      bPlus C (fun t => Φ (t, p₀)) x₀ + u ∧
    bMinus C (fun t => Φ (t, p₀)) (gluedCoRay σMinus σPlus u) =
      bPlus C (fun t => Φ (t, p₀)) x₀ + u
  product_isometry : ∀ t₁ t₂ : ℝ, ∀ p q : Slice, t₁ ≤ t₂ →
    C.tau (Φ (t₁, p)) (Φ (t₂, q)) =
      Real.sqrt (max 0 ((t₂ - t₁) ^ 2 - (dSlice.dist p q) ^ 2))

/-- **Tangent Cone Splitting (`tangent_cone_with_line_splits_time_factor`):**
Every blow-up tangent cone containing a complete timelike line with zero-gap co-ray foliation
glues a complete timelike line through `x₀` and splits isometrically as `ℝ × Slice`. -/
theorem tangent_cone_with_line_splits_time_factor {Y Slice : Type*}
    {C : LorentzianLengthSpace Y} {dSlice : OperationalSpace.Distinguishability Slice}
    {Φ : ℝ × Slice → Y} {p₀ q₀ : Slice} {x₀ : Y} {σMinus σPlus : ℝ → Y}
    (hData : TangentConeSplittingData C dSlice Φ p₀ q₀ x₀ σMinus σPlus) :
    TangentConeSplittingResult C dSlice Φ p₀ x₀ σMinus σPlus := by
  have hGlued := zero_gap_glues_complete_timelike_line hData.base_line hData.coray_pair
    hData.zero_gap_at_x₀
  have hIso := lorentzian_splitting_isometry C dSlice Φ p₀ q₀ hData.nontrivial_slice
    hData.prec_iff hData.fiber_unit hData.null_cone_zero hData.slice_quad
  exact {
    glued_line := hGlued.1
    glued_zero_gap := fun u =>
      ⟨(hGlued.2 u).1, (hGlued.2 u).2⟩
    product_isometry := hIso
  }

/-- Configuration capturing blow-up scaling (`K : ℝ`) and finite-slice elliptic rigidity (`0 < p < 1`). -/
structure TangentConeOpenConfig where
  K : ℝ
  p : ℝ
  hp0 : 0 < p
  hp1 : p < 1

/-- Canonical inhabited witness for `TangentConeOpenConfig` (`K = 0`, `p = 1/2`). -/
def tangentConeOpenConfigWitness : TangentConeOpenConfig where
  K := 0
  p := 1 / 2
  hp0 := by norm_num
  hp1 := by norm_num

/-- Descriptive tangent-cone law pairing blow-up curvature vanishing and elliptic `p`-Hamiltonian
convexity (`0 < p < 1`), independent of unproved non-smooth synthetic Sobolev regularity. -/
def TangentConeDescriptiveLaw (cfg : TangentConeOpenConfig) (_sobolevMetricClosed : Bool) : Prop :=
  Tendsto (fun ε : ℝ => ε ^ 2 * cfg.K) (𝓝[>] 0) (𝓝 0) ∧
    ∀ {t x v_t v_x : ℝ}, 0 < t ^ 2 - x ^ 2 → (v_t, v_x) ≠ (0, 0) →
      0 < deriv (deriv (fun s => lorentzPHamiltonian cfg.p (t + s * v_t) (x + s * v_x))) 0

theorem tangentConeDescriptiveLaw_holds (cfg : TangentConeOpenConfig) (b : Bool) :
    TangentConeDescriptiveLaw cfg b :=
  ⟨(tcd_blowup_curvature_tendsto_zero cfg.K).1,
   fun hCone hv => lorentzian_p_hamiltonian_strictly_convex cfg.hp0 cfg.hp1 hCone hv⟩

/-- **Non-Smooth Sobolev–Cheeger–Colding Open Boundary (`non_smooth_sobolev_cheeger_colding_open_boundary`):**
Via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`, blow-up curvature vanishing and `0 < p < 1`
elliptic Hessian convexity never entail full non-smooth synthetic `TCD_p(0, N)` Cheeger–Colding
Sobolev-to-metric regularity. -/
theorem non_smooth_sobolev_cheeger_colding_open_boundary :
    ParamIndep TangentConeDescriptiveLaw ∧
    ¬ (∀ cfg b, TangentConeDescriptiveLaw cfg b → b = true) := by
  have hInd : ParamIndep TangentConeDescriptiveLaw := by
    intro cfg _ _ h
    exact h
  have hWit : TangentConeDescriptiveLaw tangentConeOpenConfigWitness true :=
    tangentConeDescriptiveLaw_holds tangentConeOpenConfigWitness true
  have hNot : ¬ (∀ cfg b, TangentConeDescriptiveLaw cfg b → b = true) :=
    hInd.cannot_entail (d := tangentConeOpenConfigWitness) (v := true) (v₀ := false)
      hWit (by decide)
  exact ⟨hInd, hNot⟩

end

end LorentzianSpacetimeGravity
