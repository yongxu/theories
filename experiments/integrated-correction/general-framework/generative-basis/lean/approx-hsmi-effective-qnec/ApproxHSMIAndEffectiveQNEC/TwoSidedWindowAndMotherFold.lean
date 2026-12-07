import ApproxHSMIAndEffectiveQNEC.WeaklyCurvedApproxHSMI
import ApproxHSMIAndEffectiveQNEC.FiniteCapacityCoarseGrainedQNEC
import CFP9AnalyticFrontiers.UnifiedMotherLaw
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Two-Sided Effective Window, Mesoscopic Optimum & Rule-4 Mother Fold (`ApproxHSMIAndEffectiveQNEC.TwoSidedWindowAndMotherFold`)

Pillar 3 of `ApproxHSMIAndEffectiveQNEC` (`CFP14`), uniting Pillars 1 and 2 with
`CFP9AnalyticFrontiers.UnifiedMotherLaw`:

1. **Two-Sided Defect & Unique Mesoscopic Optimum (`totalWindowDefect`,
   `two_sided_effective_window_optimal_scale`):**
   Models the UV + IR effective window defect
   `totalWindowDefect cUV cIR ℓP Lcurv Δx := cUV * (ℓP / Δx)^2 + cIR * (Δx / Lcurv)^2`.
   Using both AM–GM square completion and Mathlib `HasDerivAt` stationary-point calculus, proves
   that the unique positive optimal scale `Δx_* = (cUV / cIR)^(1/4) * √(ℓP * Lcurv)` satisfies
   `deriv = 0` and achieves the global minimum `ε_min = 2 * √(cUV * cIR) * (ℓP / Lcurv)`.
2. **Exact Non-Emptiness Criterion (`two_sided_window_nonempty_iff`):**
   `∃ Δx > 0, totalWindowDefect cUV cIR ℓP Lcurv Δx ≤ τ ↔ 2 * √(cUV * cIR) * (ℓP / Lcurv) ≤ τ`.
3. **Dual Breakdown at UV & IR Walls (`breakdown_at_both_uv_and_ir_walls`):**
   Proves `totalWindowDefect → +∞` both as `Δx → 0⁺` (`𝓝[>] 0`, UV wall) and as `Δx → +∞`
   (`Filter.atTop`, IR curvature/shear wall).
4. **Rule-4 Mother Fold (`effectiveWindowMotherSystem`, `effectiveWindowMotherSystem_holds`):**
   Instantiates `CFP9AnalyticFrontiers.MotherSystem` and `MotherLawProperties`, uniting scale
   window projection `totalWindowDefect` with CLPW `typeIIRenormGenEntropy` difference
   invariance and `ParamIndep` clock-shift non-entailment.
-/

namespace ApproxHSMIAndEffectiveQNEC

open scoped Topology
open Filter Topology
open Becoming.Kernel.Modal
open QuantumFrontierFoundations
open CFP9AnalyticFrontiers

/-! ## Section 1: Two-Sided Defect, Optimal Mesoscopic Scale & Dual Walls -/

section TwoSidedWindow

/-- Total two-sided effective QNEC defect combining UV coarse-graining (`(ℓ_P / Δx)²`) and
IR curvature/shear (`(Δx / L_curv)²`) penalties. -/
noncomputable def totalWindowDefect (cUV cIR ℓP Lcurv Δx : ℝ) : ℝ :=
  cUV * (ℓP / Δx) ^ 2 + cIR * (Δx / Lcurv) ^ 2

/-- Unique optimal mesoscopic scale `Δx_* = (cUV / cIR)^(1/4) * √(ℓP * Lcurv)`. -/
noncomputable def optimalWindowScale (cUV cIR ℓP Lcurv : ℝ) : ℝ :=
  (cUV / cIR) ^ ((1 : ℝ) / 4) * Real.sqrt (ℓP * Lcurv)

/-- Minimal achievable two-sided window defect `ε_min = 2 * √(cUV * cIR) * (ℓP / Lcurv)`. -/
noncomputable def minWindowDefect (cUV cIR ℓP Lcurv : ℝ) : ℝ :=
  2 * Real.sqrt (cUV * cIR) * (ℓP / Lcurv)

theorem optimalWindowScale_pos {cUV cIR ℓP Lcurv : ℝ}
    (hcUV : 0 < cUV) (hcIR : 0 < cIR) (hℓ : 0 < ℓP) (hL : 0 < Lcurv) :
    0 < optimalWindowScale cUV cIR ℓP Lcurv := by
  unfold optimalWindowScale
  exact mul_pos (Real.rpow_pos_of_pos (div_pos hcUV hcIR) _) (Real.sqrt_pos.mpr (mul_pos hℓ hL))

theorem optimalWindowScale_pow_four {cUV cIR ℓP Lcurv : ℝ}
    (hcUV : 0 < cUV) (hcIR : 0 < cIR) (hℓ : 0 < ℓP) (hL : 0 < Lcurv) :
    (optimalWindowScale cUV cIR ℓP Lcurv) ^ 4 = (cUV / cIR) * (ℓP * Lcurv) ^ 2 := by
  unfold optimalWindowScale
  rw [mul_pow]
  have h1 : ((cUV / cIR) ^ ((1 : ℝ) / 4)) ^ 4 = cUV / cIR := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hcUV hcIR).le]
    norm_num
  have h2 : (Real.sqrt (ℓP * Lcurv)) ^ 4 = (ℓP * Lcurv) ^ 2 := by
    have hsq : (Real.sqrt (ℓP * Lcurv)) ^ 2 = ℓP * Lcurv :=
      Real.sq_sqrt (mul_pos hℓ hL).le
    calc
      (Real.sqrt (ℓP * Lcurv)) ^ 4 = ((Real.sqrt (ℓP * Lcurv)) ^ 2) ^ 2 := by ring
      _ = (ℓP * Lcurv) ^ 2 := by rw [hsq]
  rw [h1, h2]

/-- **Unique Optimal Mesoscopic Scale (`two_sided_effective_window_optimal_scale`):**
For `0 < cUV, cIR, ℓP, Lcurv`:
1. `Δx_* = optimalWindowScale cUV cIR ℓP Lcurv > 0` is an exact stationary point of
   `totalWindowDefect` (`HasDerivAt ... 0 Δx_*`) and achieves `minWindowDefect cUV cIR ℓP Lcurv`;
2. Every `Δx > 0` obeys `minWindowDefect cUV cIR ℓP Lcurv ≤ totalWindowDefect cUV cIR ℓP Lcurv Δx`,
   with equality if and only if `Δx = Δx_*`. -/
theorem two_sided_effective_window_optimal_scale
    (cUV cIR ℓP Lcurv : ℝ)
    (hcUV : 0 < cUV) (hcIR : 0 < cIR) (hℓ : 0 < ℓP) (hL : 0 < Lcurv) :
    let Δx_opt := optimalWindowScale cUV cIR ℓP Lcurv
    (0 < Δx_opt ∧
      HasDerivAt (totalWindowDefect cUV cIR ℓP Lcurv) 0 Δx_opt ∧
      totalWindowDefect cUV cIR ℓP Lcurv Δx_opt = minWindowDefect cUV cIR ℓP Lcurv) ∧
    (∀ Δx : ℝ, 0 < Δx →
      minWindowDefect cUV cIR ℓP Lcurv ≤ totalWindowDefect cUV cIR ℓP Lcurv Δx ∧
      (totalWindowDefect cUV cIR ℓP Lcurv Δx = minWindowDefect cUV cIR ℓP Lcurv ↔ Δx = Δx_opt)) := by
  dsimp only
  let Δx_opt := optimalWindowScale cUV cIR ℓP Lcurv
  have hOptPos : 0 < Δx_opt := optimalWindowScale_pos hcUV hcIR hℓ hL
  have hPow4 : Δx_opt ^ 4 = (cUV / cIR) * (ℓP * Lcurv) ^ 2 :=
    optimalWindowScale_pow_four hcUV hcIR hℓ hL
  have hDerivAt : ∀ x : ℝ, x ≠ 0 →
      HasDerivAt (totalWindowDefect cUV cIR ℓP Lcurv)
        (-2 * cUV * ℓP ^ 2 / x ^ 3 + 2 * cIR * x / Lcurv ^ 2) x := by
    intro x hx
    have hFun : totalWindowDefect cUV cIR ℓP Lcurv =
        fun y : ℝ => (cUV * ℓP ^ 2) * (y ^ 2)⁻¹ + (cIR / Lcurv ^ 2) * y ^ 2 := by
      funext y
      unfold totalWindowDefect
      ring
    rw [hFun]
    have hSq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      have h2 := (hasDerivAt_id x).pow 2
      convert h2 using 1
      dsimp only [id_eq]
      ring
    have hInv : HasDerivAt (fun y : ℝ => (y ^ 2)⁻¹) (-2 / x ^ 3) x := by
      have hI := hSq.inv (pow_ne_zero 2 hx)
      convert hI using 1
      field_simp [hx]
    have hT1 : HasDerivAt (fun y : ℝ => (cUV * ℓP ^ 2) * (y ^ 2)⁻¹)
        (-2 * cUV * ℓP ^ 2 / x ^ 3) x := by
      have hM := hInv.const_mul (cUV * ℓP ^ 2)
      convert hM using 1
      ring
    have hT2 : HasDerivAt (fun y : ℝ => (cIR / Lcurv ^ 2) * y ^ 2)
        (2 * cIR * x / Lcurv ^ 2) x := by
      have hM := hSq.const_mul (cIR / Lcurv ^ 2)
      convert hM using 1
      ring
    exact hT1.add hT2
  have hStat : HasDerivAt (totalWindowDefect cUV cIR ℓP Lcurv) 0 Δx_opt := by
    have hD := hDerivAt Δx_opt hOptPos.ne'
    have hZero : -2 * cUV * ℓP ^ 2 / Δx_opt ^ 3 + 2 * cIR * Δx_opt / Lcurv ^ 2 = 0 := by
      have hNum : -2 * cUV * ℓP ^ 2 * Lcurv ^ 2 + 2 * cIR * Δx_opt ^ 4 = 0 := by
        rw [hPow4]
        field_simp [hcIR.ne']
        ring
      have hEq : -2 * cUV * ℓP ^ 2 / Δx_opt ^ 3 + 2 * cIR * Δx_opt / Lcurv ^ 2 =
          (-2 * cUV * ℓP ^ 2 * Lcurv ^ 2 + 2 * cIR * Δx_opt ^ 4) / (Δx_opt ^ 3 * Lcurv ^ 2) := by
        field_simp [hOptPos.ne', hL.ne']
      rw [hEq, hNum, zero_div]
    exact hZero ▸ hD
  have hAMGM : ∀ Δx : ℝ, 0 < Δx →
      minWindowDefect cUV cIR ℓP Lcurv ≤ totalWindowDefect cUV cIR ℓP Lcurv Δx ∧
      (totalWindowDefect cUV cIR ℓP Lcurv Δx = minWindowDefect cUV cIR ℓP Lcurv ↔ Δx = Δx_opt) := by
    intro Δx hΔ
    let a : ℝ := Real.sqrt (cUV * (ℓP / Δx) ^ 2)
    let b : ℝ := Real.sqrt (cIR * (Δx / Lcurv) ^ 2)
    have hA_nn : 0 ≤ cUV * (ℓP / Δx) ^ 2 := by positivity
    have hB_nn : 0 ≤ cIR * (Δx / Lcurv) ^ 2 := by positivity
    have ha_sq : a ^ 2 = cUV * (ℓP / Δx) ^ 2 := Real.sq_sqrt hA_nn
    have hb_sq : b ^ 2 = cIR * (Δx / Lcurv) ^ 2 := Real.sq_sqrt hB_nn
    have hab_eq : a * b = Real.sqrt (cUV * cIR) * (ℓP / Lcurv) := by
      have hProd : (a * b) ^ 2 = (Real.sqrt (cUV * cIR) * (ℓP / Lcurv)) ^ 2 := by
        calc
          (a * b) ^ 2 = a ^ 2 * b ^ 2 := by ring
          _ = (cUV * (ℓP / Δx) ^ 2) * (cIR * (Δx / Lcurv) ^ 2) := by rw [ha_sq, hb_sq]
          _ = (cUV * cIR) * (ℓP / Lcurv) ^ 2 := by
              field_simp [hΔ.ne', hL.ne']
          _ = (Real.sqrt (cUV * cIR)) ^ 2 * (ℓP / Lcurv) ^ 2 := by
              rw [Real.sq_sqrt (mul_pos hcUV hcIR).le]
          _ = (Real.sqrt (cUV * cIR) * (ℓP / Lcurv)) ^ 2 := by ring
      have hab_nn : 0 ≤ a * b := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hrhs_nn : 0 ≤ Real.sqrt (cUV * cIR) * (ℓP / Lcurv) := by positivity
      nlinarith
    have hSum : totalWindowDefect cUV cIR ℓP Lcurv Δx - minWindowDefect cUV cIR ℓP Lcurv =
        (a - b) ^ 2 := by
      unfold totalWindowDefect minWindowDefect
      rw [← ha_sq, ← hb_sq, mul_assoc, ← hab_eq]
      ring
    have hGe : minWindowDefect cUV cIR ℓP Lcurv ≤ totalWindowDefect cUV cIR ℓP Lcurv Δx := by
      linarith [sq_nonneg (a - b), hSum]
    refine ⟨hGe, ?_⟩
    constructor
    · intro hEq
      have hSqZ : (a - b) ^ 2 = 0 := by linarith
      have hab : a = b := sub_eq_zero.mp (sq_eq_zero_iff.mp hSqZ)
      have hSqEq : cUV * (ℓP / Δx) ^ 2 = cIR * (Δx / Lcurv) ^ 2 := by
        rw [← ha_sq, ← hb_sq, hab]
      have h4 : Δx ^ 4 = Δx_opt ^ 4 := by
        rw [hPow4]
        have hCross : cUV * ℓP ^ 2 * Lcurv ^ 2 = cIR * Δx ^ 4 := by
          have h1 : (cUV * (ℓP / Δx) ^ 2) * (Δx ^ 2 * Lcurv ^ 2) =
              (cIR * (Δx / Lcurv) ^ 2) * (Δx ^ 2 * Lcurv ^ 2) :=
            congrArg (· * (Δx ^ 2 * Lcurv ^ 2)) hSqEq
          have hLhs : (cUV * (ℓP / Δx) ^ 2) * (Δx ^ 2 * Lcurv ^ 2) = cUV * ℓP ^ 2 * Lcurv ^ 2 := by
            field_simp [hΔ.ne']
          have hRhs : (cIR * (Δx / Lcurv) ^ 2) * (Δx ^ 2 * Lcurv ^ 2) = cIR * Δx ^ 4 := by
            field_simp [hL.ne']
          linarith
        field_simp [hcIR.ne']
        nlinarith [hCross]
      exact (pow_left_inj₀ hΔ.le hOptPos.le (by norm_num : 4 ≠ 0)).mp h4
    · intro hEqOpt
      subst hEqOpt
      have hEq4 : Δx_opt ^ 4 = (cUV / cIR) * (ℓP * Lcurv) ^ 2 := hPow4
      have hM : cIR * Δx_opt ^ 4 = cUV * (ℓP * Lcurv) ^ 2 := by
        calc
          cIR * Δx_opt ^ 4 = cIR * ((cUV / cIR) * (ℓP * Lcurv) ^ 2) := by rw [hEq4]
          _ = cUV * (ℓP * Lcurv) ^ 2 := by field_simp [hcIR.ne']
      have hCross : cUV * (ℓP / Δx_opt) ^ 2 = cIR * (Δx_opt / Lcurv) ^ 2 := by
        field_simp [hOptPos.ne', hL.ne']
        calc
          cUV * ℓP ^ 2 * Lcurv ^ 2 = cUV * (ℓP * Lcurv) ^ 2 := by ring
          _ = cIR * Δx_opt ^ 4 := hM.symm
          _ = Δx_opt ^ 4 * cIR := by ring
      have hab : a = b := by
        dsimp only [a, b]
        rw [hCross]
      have hSqZ : (a - b) ^ 2 = 0 := by rw [hab, sub_self, sq, mul_zero]
      linarith
  have hValOpt : totalWindowDefect cUV cIR ℓP Lcurv Δx_opt = minWindowDefect cUV cIR ℓP Lcurv :=
    ((hAMGM Δx_opt hOptPos).2).mpr rfl
  exact ⟨⟨hOptPos, hStat, hValOpt⟩, hAMGM⟩

/-- **Two-Sided Window Non-Emptiness Criterion (`two_sided_window_nonempty_iff`):**
A tolerance `τ` admits an effective mesoscopic scale `Δx > 0` with `totalWindowDefect ≤ τ`
if and only if `2 * √(cUV * cIR) * (ℓP / Lcurv) ≤ τ`. -/
theorem two_sided_window_nonempty_iff
    (cUV cIR ℓP Lcurv τ : ℝ)
    (hcUV : 0 < cUV) (hcIR : 0 < cIR) (hℓ : 0 < ℓP) (hL : 0 < Lcurv) :
    (∃ Δx : ℝ, 0 < Δx ∧ totalWindowDefect cUV cIR ℓP Lcurv Δx ≤ τ) ↔
      minWindowDefect cUV cIR ℓP Lcurv ≤ τ := by
  have hOpt := two_sided_effective_window_optimal_scale cUV cIR ℓP Lcurv hcUV hcIR hℓ hL
  constructor
  · rintro ⟨Δx, hΔ, hLe⟩
    exact le_trans (hOpt.2 Δx hΔ).1 hLe
  · intro hMinLe
    refine ⟨optimalWindowScale cUV cIR ℓP Lcurv, hOpt.1.1, ?_⟩
    rw [hOpt.1.2.2]
    exact hMinLe

/-- **Dual Breakdown at UV & IR Walls (`breakdown_at_both_uv_and_ir_walls`):**
`totalWindowDefect` diverges to `+∞` both at the UV Planck wall (`Δx → 0⁺`) and at the IR
curvature/shear wall (`Δx → +∞`). -/
theorem breakdown_at_both_uv_and_ir_walls
    (cUV cIR ℓP Lcurv : ℝ)
    (hcUV : 0 < cUV) (hcIR : 0 < cIR) (hℓ : 0 < ℓP) (hL : 0 < Lcurv) :
    Tendsto (totalWindowDefect cUV cIR ℓP Lcurv) (𝓝[>] 0) atTop ∧
    Tendsto (totalWindowDefect cUV cIR ℓP Lcurv) atTop atTop := by
  have hUV : Tendsto (totalWindowDefect cUV cIR ℓP Lcurv) (𝓝[>] 0) atTop := by
    have hInv : Tendsto (fun x : ℝ => x⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
    have hInvSq : Tendsto (fun x : ℝ => x⁻¹ * x⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
      hInv.atTop_mul_atTop₀ hInv
    have hLead : Tendsto (fun x : ℝ => cUV * (ℓP / x) ^ 2) (𝓝[>] (0 : ℝ)) atTop := by
      have hEq : (fun x : ℝ => cUV * (ℓP / x) ^ 2) =
          fun x : ℝ => (cUV * ℓP ^ 2) * (x⁻¹ * x⁻¹) := by
        funext x
        ring
      rw [hEq]
      exact hInvSq.const_mul_atTop (by positivity)
    refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hLead
    filter_upwards with x
    unfold totalWindowDefect
    have hnn : 0 ≤ cIR * (x / Lcurv) ^ 2 := by positivity
    linarith
  have hIR : Tendsto (totalWindowDefect cUV cIR ℓP Lcurv) atTop atTop := by
    have hSq : Tendsto (fun x : ℝ => x ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)
    have hLead : Tendsto (fun x : ℝ => cIR * (x / Lcurv) ^ 2) atTop atTop := by
      have hEq : (fun x : ℝ => cIR * (x / Lcurv) ^ 2) =
          fun x : ℝ => (cIR / Lcurv ^ 2) * x ^ 2 := by
        funext x
        ring
      rw [hEq]
      exact hSq.const_mul_atTop (by positivity)
    refine tendsto_atTop_mono' atTop ?_ hLead
    filter_upwards with x
    unfold totalWindowDefect
    have hnn : 0 ≤ cUV * (ℓP / x) ^ 2 := by positivity
    linarith
  exact ⟨hUV, hIR⟩

end TwoSidedWindow

/-! ## Section 2: Thin Rule-4 Fold into `CFP9AnalyticFrontiers.MotherSystem` -/

section MotherFold

set_option genSizeOfSpec false in
/-- State parameters for a mesoscopic effective QNEC window coupled to a CLPW Type II area and
clock sector. -/
structure EffectiveWindowState where
  cUV : ℝ
  cIR : ℝ
  ℓP : ℝ
  Lcurv : ℝ
  Δx : ℝ
  area : ℝ
  G : ℝ
  sOut : ℝ
  clockTerm : ℝ
  hcUV : 0 < cUV
  hcIR : 0 < cIR
  hℓP : 0 < ℓP
  hLcurv : 0 < Lcurv
  hΔx : 0 < Δx
  hG : 0 < G

/-- Canonical inhabited `EffectiveWindowState` at mesoscopic scale `Δx = 1`, `ℓP = 1/100`,
`Lcurv = 100`. -/
noncomputable def canonicalEffectiveWindowState : EffectiveWindowState where
  cUV := 1
  cIR := 1
  ℓP := 1 / 100
  Lcurv := 100
  Δx := 1
  area := 4
  G := 1
  sOut := 0
  clockTerm := 0
  hcUV := one_pos
  hcIR := one_pos
  hℓP := by norm_num
  hLcurv := by norm_num
  hΔx := one_pos
  hG := one_pos

/-- **Thin Rule-4 Mother Fold (`effectiveWindowMotherSystem`):**
Instantiates `CFP9AnalyticFrontiers.MotherSystem` by projecting `EffectiveWindowState` to its
total two-sided defect `totalWindowDefect s.cUV s.cIR s.ℓP s.Lcurv s.Δx`, preserving
CLPW `typeIIRenormGenEntropy` differences (`deltaInvariant`) identically across all clock shifts
`cShift : ℝ` (`anchorLaw` obeys `ParamIndep`). -/
noncomputable def effectiveWindowMotherSystem (τ : ℝ) : MotherSystem where
  State := EffectiveWindowState
  Summary := ℝ
  Anchor := ℝ
  proj := fun s => totalWindowDefect s.cUV s.cIR s.ℓP s.Lcurv s.Δx
  microStep := fun s t =>
    totalWindowDefect s.cUV s.cIR s.ℓP s.Lcurv s.Δx =
      totalWindowDefect t.cUV t.cIR t.ℓP t.Lcurv t.Δx
  macroStep := fun q₁ q₂ => q₁ = q₂
  live := fun s => totalWindowDefect s.cUV s.cIR s.ℓP s.Lcurv s.Δx ≤ τ
  forward_sound := fun _ _ h => h
  backward_lift := fun s _ h => ⟨s, rfl, h⟩
  deltaInvariant := fun s₁ s₂ c =>
    typeIIRenormGenEntropy s₂.area s₂.G s₂.sOut s₂.clockTerm c -
      typeIIRenormGenEntropy s₁.area s₁.G s₁.sOut s₁.clockTerm c
  anchor_invariant := fun s₁ s₂ c₁ c₂ => by
    simp only [typeIIRenormGenEntropy, QuantumFrontierFoundations.generalizedEntropy]
    ring
  anchorLaw := fun s c =>
    0 < Real.exp c ∧
    minWindowDefect s.cUV s.cIR s.ℓP s.Lcurv ≤
      totalWindowDefect s.cUV s.cIR s.ℓP s.Lcurv s.Δx
  anchor_law_indep := fun _ _ c' h => ⟨Real.exp_pos c', h.2⟩

/-- **Mother Law Verification for `effectiveWindowMotherSystem` (`effectiveWindowMotherSystem_holds`):**
Proves `MotherLawProperties (effectiveWindowMotherSystem τ)`, `anchorLaw s c₀` from
`two_sided_effective_window_optimal_scale`, and `ParamIndep` non-entailment of any privileged
CLPW clock-shift constant `c = c₀`. -/
theorem effectiveWindowMotherSystem_holds (τ : ℝ) (s : EffectiveWindowState) (c₀ : ℝ) :
    MotherLawProperties (effectiveWindowMotherSystem τ) ∧
    (effectiveWindowMotherSystem τ).anchorLaw s c₀ ∧
    ¬ (∀ st c, (effectiveWindowMotherSystem τ).anchorLaw st c → c = c₀) := by
  have hProp := motherLawProperties_holds (effectiveWindowMotherSystem τ)
  have hOpt := (two_sided_effective_window_optimal_scale s.cUV s.cIR s.ℓP s.Lcurv
    s.hcUV s.hcIR s.hℓP s.hLcurv).2 s.Δx s.hΔx
  have hLaw : (effectiveWindowMotherSystem τ).anchorLaw s c₀ :=
    ⟨Real.exp_pos c₀, hOpt.1⟩
  have hNonEntail := (mother_anchor_non_entails_target (effectiveWindowMotherSystem τ)
    hLaw (fun c : ℝ => c = c₀) (a₁ := c₀ + 1) (fun h => by
      have h' : c₀ + 1 - c₀ = c₀ - c₀ := congrArg (· - c₀) h
      rw [add_sub_cancel_left, sub_self] at h'
      exact one_ne_zero h')).2
  exact ⟨hProp, hLaw, hNonEntail⟩

end MotherFold

end ApproxHSMIAndEffectiveQNEC
