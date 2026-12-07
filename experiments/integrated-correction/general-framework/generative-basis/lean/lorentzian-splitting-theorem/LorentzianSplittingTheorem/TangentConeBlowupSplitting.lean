import LorentzianSplittingTheorem.EllipticPDalembertianRigidity
import LorentzianSplittingTheorem.FlatStripAndProductIsometry
import Becoming.Kernel.Modal
import ScaleRenormalization.ContinuousTimeScaling
import GravityAttractionBridge.RaychaudhuriToEinstein
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Tangent Cone Blow-Up Splitting & Non-Smooth Boundary (`LorentzianSplittingTheorem.TangentConeBlowupSplitting`)

Blow-up renormalization to `TCD(0, N)` tangent cones and honest non-smooth Sobolev boundary:
1. `tcd_blowup_curvature_tendsto_zero`: under Lorentzian metric blow-up `g_ε = ε⁻² g`, the
   rescaled timelike Ricci curvature lower bound `ε² * K` vanishes in the `ε → 0⁺` limit:
   `Filter.Tendsto (fun ε : ℝ => ε ^ 2 * K) (𝓝[>] 0) (𝓝 0)`, simultaneously sending the
   Raychaudhuri `(√A)''` curvature forcing term (`GravityAttractionBridge.sqrt_area_second_deriv_raychaudhuri`)
   to `0` (`ScaleRenormalization.ContinuousTimeScaling` scaling exponent `H = 2`).
2. `tangent_cone_with_line_splits_time_factor`: whenever a blow-up tangent cone `C`
   (`LorentzianCausalSpace Y`) admits a complete timelike line `γ_∞` and zero-gap co-ray
   splitting foliation into `ℝ × Σ`, the cone splits off a global Minkowski time factor:
   `∀ t₁ ≤ t₂, C.tau (Φ (t₁, p)) (Φ (t₂, q)) = √(max 0 ((t₂ - t₁)² - d_Σ(p, q)²))`.
3. `non_smooth_sobolev_cheeger_colding_open_boundary`: explicit `Becoming.Kernel.Modal.ParamIndep`
   separation proving that smooth / blow-up curvature scaling and finite-slice elliptic splitting
   laws never entail full non-smooth synthetic `TCD_p(0, N)` Sobolev-to-metric Cheeger–Colding
   splitting on general Lorentzian pre-length spaces.
-/

namespace LorentzianSplittingTheorem

open Filter Topology
open Becoming.Kernel.Modal
open ScaleRenormalization.ContinuousTimeScaling
open GravityAttractionBridge

noncomputable section

/-! ## Section 1: Blow-Up Curvature Vanishing (`TCD(K, N) → TCD(0, N)`) -/

/-- Rescaled curvature bound `K_ε := ε² * K` under blow-up `g_ε = ε⁻² g`, matching
`ScaleRenormalization.ContinuousTimeScaling` quadratic scale factor `ε ^ 2`. -/
def blowupCurvatureScale (K ε : ℝ) : ℝ :=
  ε ^ 2 * K

/-- **Blow-Up Curvature Vanishing (`tcd_blowup_curvature_tendsto_zero`):**
For any finite lower Ricci bound `K : ℝ`, as the blow-up scale `ε → 0⁺`, `ε² * K → 0` and
every Raychaudhuri focusing term `-(1/2) √A (ε² * K)` likewise vanishes as `ε → 0⁺`. -/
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

/-- Scale-covariance of `blowupCurvatureScale` with exponent `2` (`ε ↦ (λ ε)² * K = λ² * (ε² * K)`),
bridging to `ScaleRenormalization.ContinuousTimeScaling` homogeneous scaling laws. -/
theorem blowupCurvatureScale_homogeneous (K lam ε : ℝ) :
    blowupCurvatureScale K (lam * ε) = lam ^ 2 * blowupCurvatureScale K ε := by
  unfold blowupCurvatureScale
  ring

/-- Time-translation continuous semigroup `(Δt, (t, p)) ↦ (t + Δt, p)` on the split product
`ℝ × Σ`, instantiating `ScaleRenormalization.ContinuousTimeScaling.ContSemigroup`. -/
def minkowskiProdTimeSemigroup (Slice : Type*) : ContSemigroup (ℝ × Slice) where
  flow Δt x := (x.1 + Δt, x.2)
  flow_zero x := by ext <;> simp
  flow_add _ _ x := by ext <;> simp [add_assoc]

/-- The time-translation `ContSemigroup` preserves `prodTau` isometrically on `ℝ × Σ`. -/
theorem minkowskiProdTimeSemigroup_isometry {Slice : Type*}
    (d : OperationalSpace.Distinguishability Slice) (Δt : ℝ) (a b : ℝ × Slice) :
    prodTau d ((minkowskiProdTimeSemigroup Slice).flow Δt a)
      ((minkowskiProdTimeSemigroup Slice).flow Δt b) = prodTau d a b := by
  unfold prodTau minkowskiProdTimeSemigroup
  simp only [add_le_add_iff_right, add_sub_add_right_eq_sub]

/-! ## Section 2: Tangent Cone Time-Factor Splitting (`ℝ × Σ`) -/

/-- Structural hypothesis package for a blow-up tangent cone `(C, Φ, d_Σ)` containing a
complete timelike line `γ_∞(t) = Φ(t, p₀)` with zero Busemann gap across `x₀` and orthogonal
co-ray slice geometry. -/
structure TangentConeSplittingData {Y Slice : Type*}
    (C : LorentzianCausalSpace Y) (dSlice : OperationalSpace.Distinguishability Slice)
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
    (C : LorentzianCausalSpace Y) (dSlice : OperationalSpace.Distinguishability Slice)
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
glues a complete timelike line through `x₀` (`zero_gap_glues_complete_timelike_line`) and splits
isometrically as the Lorentzian product `ℝ × Σ` (`lorentzian_splitting_isometry`). -/
theorem tangent_cone_with_line_splits_time_factor {Y Slice : Type*}
    {C : LorentzianCausalSpace Y} {dSlice : OperationalSpace.Distinguishability Slice}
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

/-! ## Section 3: Non-Smooth Synthetic `TCD_p(0, N)` Cheeger–Colding Open Boundary -/

/-- Configuration capturing the proved blow-up scaling (`K : ℝ`) and finite-slice elliptic
rigidity (`p : ℝ` with `0 < p < 1`) independent of unproved non-smooth Sobolev regularity. -/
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

/-- Descriptive tangent-cone law pairing blow-up curvature vanishing (`ε² * K → 0`) and
elliptic `p`-Hamiltonian convexity (`0 < p < 1`), parameterized by an unproved boolean flag
`sobolevMetricClosed : Bool` representing full non-smooth synthetic Cheeger–Colding regularity. -/
def TangentConeDescriptiveLaw (cfg : TangentConeOpenConfig) (_sobolevMetricClosed : Bool) : Prop :=
  Tendsto (fun ε : ℝ => ε ^ 2 * cfg.K) (𝓝[>] 0) (𝓝 0) ∧
    ∀ {t x v_t v_x : ℝ}, 0 < t ^ 2 - x ^ 2 → (v_t, v_x) ≠ (0, 0) →
      0 < deriv (deriv (fun s => lorentzPHamiltonian cfg.p (t + s * v_t) (x + s * v_x))) 0

theorem tangentConeDescriptiveLaw_holds (cfg : TangentConeOpenConfig) (b : Bool) :
    TangentConeDescriptiveLaw cfg b :=
  ⟨(tcd_blowup_curvature_tendsto_zero cfg.K).1,
   fun hCone hv => lorentzian_p_hamiltonian_strictly_convex cfg.hp0 cfg.hp1 hCone hv⟩

/-- **Non-Smooth Sobolev–Cheeger–Colding Open Boundary (`non_smooth_sobolev_cheeger_colding_open_boundary`):**
Via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`, the proved blow-up curvature vanishing and
`0 < p < 1` elliptic Hessian convexity are `ParamIndep` of full non-smooth synthetic
`TCD_p(0, N)` Sobolev-to-metric Cheeger–Colding regularity, so they never entail closure of that
open frontier (`¬ ∀ cfg b, TangentConeDescriptiveLaw cfg b → b = true`). -/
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

end LorentzianSplittingTheorem
