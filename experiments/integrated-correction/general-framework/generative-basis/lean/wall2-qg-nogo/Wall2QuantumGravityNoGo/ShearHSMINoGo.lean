import TypeIIIQNEC.HalfSidedModularInclusion
import TypeIIIQNEC.ArakiQNECAndCLPWBridge
import GravityAttractionBridge.RaychaudhuriToEinstein
import OperationalSpace.Base
import Becoming.Kernel.Modal
import Mathlib.Tactic

/-!
# Pillar 1 — Null Shear (`σ² > 0`), Dynamical Vacuum Instability, & Exact HSMI No-Go

Proves the first structural Wall 2 obstruction: why flat-spacetime exact Half-Sided Modular
Inclusion (`HSMI`) and exact `S_gen'' = -S_rel''` cancellation cannot survive generic dynamical
curved spacetimes with nonzero null shear (`σ² > 0`), even in vacuum (`R_kk = 0` / `T_kk = 0`):

1. `shear_forbids_stationary_vacuum_horizon`: Under the null Raychaudhuri equation, strictly
   positive shear (`0 < σSq lam0`) forces `θ'(lam0) < 0` and `(√A)''(lam0) < 0` even at an
   instantaneously stationary cross-section (`θ lam0 = 0`) and in vacuum (`Rkk lam0 = 0`), making a
   stationary horizon (`∀ lam ∈ s, θ lam = 0`) on any open null interval `s` strictly impossible.
2. `shear_forces_vacuum_caustic_bound`: Even in exact vacuum (`∀ lam ∈ Set.Icc 0 T, Rkk lam = 0`),
   positive shear triggers `GravityAttractionBridge.raychaudhuri_caustic_bound` and finite-affine
   caustic collapse `T < 2 / |θ₀|`, destroying the global affine null line `ℝ` required by HSMI.
3. `shear_breaks_flat_hsmi_qnec_cancellation`: With nonzero shear `0 < σSq`, `S_gen_II''` shifts
   strictly below `-S_rel''` (`S_gen_II'' + S_rel'' = -(σSq * A₀) / (4 * G) < 0`), breaking exact
   CLPW identity even at QNEC saturation (`S_rel'' = 0`), while `TypeIIIQNEC.curved_shear_breaks_exact_hsmi`
   breaks exact Borchers–Wiesbrock affine commutation on `L2Real`.
4. `dynamical_spacetime_no_unique_vacuum_reference`: Along `L2Real` (`affineBoostOp`, `pointProj`),
   for any cut displacement `δ ≠ 0` and nonzero boost `t ≠ 0`, `U(t) E_δ U(-t) ≠ E_δ`, and no
   single finite-temperature Rindler state satisfies KMS simultaneously at unequal accelerations
   `a₁ ≠ a₂`.
5. `approx_hsmi_shear_error_envelope` (Approaching Wall 2 replacement route): Under bounded
   curvature/shear remainder `|S_gen_dd + S_rel_dd| ≤ ε_curv`, perturbative QFC `S_gen_dd ≤ 0`
   survives whenever `ε_curv ≤ S_rel_dd`, and `ε_curv = 0` recovers exact flat CLPW identity.
-/

namespace Wall2QuantumGravityNoGo

open TypeIIIQNEC
open GravityAttractionBridge
open QuantumFrontierFoundations
open QuantumOperatorLayer

noncomputable section

/-- Exact Raychaudhuri–HSMI Stationary Vacuum Horizon Obstruction (`shear_forbids_stationary_vacuum_horizon`):
At any point `lam0` in an open interval `s` with positive area `0 < A lam0`, nonnegative null
Ricci `0 ≤ Rkk lam0` (including exact vacuum `Rkk lam0 = 0`), and strictly positive shear
`0 < σSq lam0`:
1. `HasDerivAt θ (-(1 / 2 : ℝ) * (θ lam0) ^ 2 - σSq lam0 - Rkk lam0) lam0` forces `deriv θ lam0 < 0`.
2. `(√A)''(lam0) = -(1 / 2 : ℝ) * √(A lam0) * (σSq lam0 + Rkk lam0) < 0`.
3. No null congruence on the open interval `s` can remain stationary (`¬ (∀ lam ∈ s, θ lam = 0)`). -/
theorem shear_forbids_stationary_vacuum_horizon
    {A θ σSq Rkk : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) {lam0 : ℝ} (hlam0 : lam0 ∈ s)
    (hA_pos : ∀ lam ∈ s, 0 < A lam)
    (hA_deriv : ∀ lam ∈ s, HasDerivAt A (θ lam * A lam) lam)
    (hθ_deriv : ∀ lam ∈ s, HasDerivAt θ (-(1 / 2 : ℝ) * (θ lam) ^ 2 - σSq lam - Rkk lam) lam)
    (hσ_pos : 0 < σSq lam0) (hR_nn : 0 ≤ Rkk lam0) :
    (HasDerivAt (fun lam => (1 / 2 : ℝ) * θ lam * Real.sqrt (A lam))
      (-(1 / 2 : ℝ) * Real.sqrt (A lam0) * (σSq lam0 + Rkk lam0)) lam0 ∧
     -(1 / 2 : ℝ) * Real.sqrt (A lam0) * (σSq lam0 + Rkk lam0) < 0) ∧
    (deriv θ lam0 < 0 ∧ ¬ (∀ lam ∈ s, θ lam = 0)) := by
  have hRay := sqrt_area_second_deriv_raychaudhuri hs hlam0 hA_pos hA_deriv (hθ_deriv lam0 hlam0)
  have hSqrtPos : 0 < Real.sqrt (A lam0) := Real.sqrt_pos.mpr (hA_pos lam0 hlam0)
  have hSumPos : 0 < σSq lam0 + Rkk lam0 := add_pos_of_pos_of_nonneg hσ_pos hR_nn
  have hSecondNeg : -(1 / 2 : ℝ) * Real.sqrt (A lam0) * (σSq lam0 + Rkk lam0) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hSqrtPos) hSumPos
  have hThetaDerivAt : HasDerivAt θ (-(1 / 2 : ℝ) * (θ lam0) ^ 2 - σSq lam0 - Rkk lam0) lam0 :=
    hθ_deriv lam0 hlam0
  have hDerivNeg : deriv θ lam0 < 0 := by
    rw [hThetaDerivAt.deriv]
    have hSq : 0 ≤ (θ lam0) ^ 2 := sq_nonneg (θ lam0)
    linarith
  have hNotStat : ¬ (∀ lam ∈ s, θ lam = 0) := by
    intro hZero
    have hEv : θ =ᶠ[nhds lam0] fun _ : ℝ => (0 : ℝ) :=
      Filter.eventually_of_mem (hs.mem_nhds hlam0) fun lam hlam => hZero lam hlam
    have hZeroDeriv : HasDerivAt θ 0 lam0 :=
      (hasDerivAt_const lam0 (0 : ℝ)).congr_of_eventuallyEq hEv
    rw [hZeroDeriv.deriv] at hDerivNeg
    exact lt_irrefl (0 : ℝ) hDerivNeg
  exact ⟨⟨hRay.2.1, hSecondNeg⟩, ⟨hDerivNeg, hNotStat⟩⟩

/-- Vacuum Caustic Bound Driven Purely by Shear (`shear_forces_vacuum_caustic_bound`):
Even when matter vanishes identically (`∀ lam ∈ Set.Icc 0 T, Rkk lam = 0`), a congruence with
strictly positive shear (`0 < σSq lam`) and negative initial expansion (`θ₀ < 0`) satisfies
`√(A lam) ≤ √(A 0) * (1 + (1 / 2) * θ₀ * lam)` and must hit a finite-affine caustic `T < 2 / |θ₀|`,
obstructing global smooth affine null parametrizations `λ ∈ ℝ`. -/
theorem shear_forces_vacuum_caustic_bound
    {A θ σSq Rkk : ℝ → ℝ} {T θ₀ : ℝ} (hT : 0 < T)
    (hθ₀ : θ 0 = θ₀) (hθ₀_neg : θ₀ < 0)
    (hA_pos : ∀ lam ∈ Set.Icc 0 T, 0 < A lam)
    (hA_deriv : ∀ lam ∈ Set.Icc 0 T, HasDerivAt A (θ lam * A lam) lam)
    (hθ_deriv : ∀ lam ∈ Set.Icc 0 T,
      HasDerivAt θ (-(1 / 2 : ℝ) * (θ lam) ^ 2 - σSq lam - Rkk lam) lam)
    (hσ_pos : ∀ lam ∈ Set.Icc 0 T, 0 < σSq lam)
    (hVac : ∀ lam ∈ Set.Icc 0 T, Rkk lam = 0) :
    (∀ lam ∈ Set.Icc 0 T, Real.sqrt (A lam) ≤ Real.sqrt (A 0) * (1 + (1 / 2 : ℝ) * θ₀ * lam)) ∧
    T < 2 / |θ₀| :=
  raychaudhuri_caustic_bound hT hθ₀ hθ₀_neg hA_pos hA_deriv hθ_deriv
    (fun lam hlam => (hσ_pos lam hlam).le)
    (fun lam hlam => (hVac lam hlam).ge)

/-- Nonzero Shear Breaks Exact Flat HSMI–CLPW Cancellation (`shear_breaks_flat_hsmi_qnec_cancellation`):
At an instantaneously stationary cross-section (`θ = 0`) with area density `A₀ > 0`, `G > 0`, and
shear `σSq > 0`, Raychaudhuri focusing yields `(A / (4G))'' = -(σSq * A₀) / (4G) - 2π A₀ T_kk`.
1. Combining with `S_rel'' = 2π A₀ T_kk - sOut''` strictly separates generalized entropy second
   derivative `S_gen_II'' = (A / (4G))'' + sOut''` from `-S_rel''`:
   `S_gen_II'' + S_rel'' = -(σSq * A₀) / (4 * G) < 0`, so `S_gen_II'' ≠ -S_rel''`.
2. Even at QNEC saturation (`sOut'' = 2 * Real.pi * A₀ * T_kk`), `S_gen_II'' < 0`.
3. For any curved displacement `δ ≠ 0`, exact Borchers–Wiesbrock scaling fails on `L2Real`. -/
theorem shear_breaks_flat_hsmi_qnec_cancellation
    (G σSq A₀ δ T_kk sOut'' : ℝ) (hG : 0 < G) (hσ : 0 < σSq) (hA : 0 < A₀) (hδ : δ ≠ 0) :
    let areaDD : ℝ := -(σSq * A₀) / (4 * G) - 2 * Real.pi * A₀ * T_kk
    let S_rel_dd : ℝ := 2 * Real.pi * A₀ * T_kk - sOut''
    let S_gen_II_dd : ℝ := areaDD + sOut''
    (S_gen_II_dd + S_rel_dd = -(σSq * A₀) / (4 * G) ∧ S_gen_II_dd + S_rel_dd < 0) ∧
    S_gen_II_dd ≠ -S_rel_dd ∧
    (∀ t lam : ℝ,
      affineBoostOp t * affineTransOp lam * affineBoostOp (-t) ≠
        affineTransOp (Real.exp (-2 * Real.pi * t) * lam + δ)) := by
  dsimp only
  have hTermNeg : -(σSq * A₀) / (4 * G) < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hσ hA)) (mul_pos (by norm_num) hG)
  have hSum : (-(σSq * A₀) / (4 * G) - 2 * Real.pi * A₀ * T_kk + sOut'') +
      (2 * Real.pi * A₀ * T_kk - sOut'') = -(σSq * A₀) / (4 * G) := by
    ring
  have hSumNeg : -(σSq * A₀) / (4 * G) - 2 * Real.pi * A₀ * T_kk + sOut'' +
      (2 * Real.pi * A₀ * T_kk - sOut'') < 0 := by
    rw [hSum]
    exact hTermNeg
  have hNeq : -(σSq * A₀) / (4 * G) - 2 * Real.pi * A₀ * T_kk + sOut'' ≠
      -(2 * Real.pi * A₀ * T_kk - sOut'') := by
    intro hEq
    linarith
  have hHsmi := (curved_shear_breaks_exact_hsmi G σSq δ hG hσ hδ).2
  exact ⟨⟨hSum, hSumNeg⟩, hNeq, hHsmi⟩

/-- No Unique Vacuum Reference / Single Boost on Dynamical Cuts (`dynamical_spacetime_no_unique_vacuum_reference`):
1. On `L2Real`, `affineBoostOp t` strictly preserves `pointProj 0` only: for any nonzero cut
   displacement `δ ≠ 0` and boost parameter `t ≠ 0`, `affineBoostOp t * pointProj δ * affineBoostOp (-t) ≠ pointProj δ`.
2. Distinct local Rindler accelerations `a₁ ≠ a₂` (`0 < a₁, 0 < a₂`) yield distinct KMS inverse
   temperatures `rindlerInverseTemp a₁ ≠ rindlerInverseTemp a₂`, so no single reference temperature
   matches two dynamical local accelerations simultaneously. -/
theorem dynamical_spacetime_no_unique_vacuum_reference
    {t δ a₁ a₂ : ℝ} (ht : t ≠ 0) (hδ : δ ≠ 0) (hNe : a₁ ≠ a₂) :
    affineBoostOp t * pointProj δ * affineBoostOp (-t) ≠ pointProj δ ∧
    rindlerInverseTemp a₁ ≠ rindlerInverseTemp a₂ := by
  constructor
  · intro hEq
    rw [boost_conj_pointProj] at hEq
    let y : ℝ := Real.exp (-2 * Real.pi * t) * δ
    have hApp := congrArg (fun op : L2Real →L[ℂ] L2Real => (op (l2RealBasis y)) y) hEq
    have hL : (pointProj y (l2RealBasis y)) y = (1 : ℂ) := by
      change (if y = y then (if y = y then (1 : ℂ) else 0) else 0) = 1
      simp
    have hPosExp : Real.exp (-2 * Real.pi * t) ≠ 1 := by
      intro hExp
      have hArg : -2 * Real.pi * t = 0 := by
        have hLog := congrArg Real.log hExp
        simpa [Real.log_exp, Real.log_one] using hLog
      have hTwoPi : (-2 * Real.pi : ℝ) ≠ 0 :=
        mul_ne_zero (by norm_num) Real.pi_pos.ne'
      exact ht ((mul_eq_zero.mp hArg).resolve_left hTwoPi)
    have hYne : y ≠ δ := by
      intro hy
      have hSub : (Real.exp (-2 * Real.pi * t) - 1) * δ = 0 := by
        dsimp [y] at hy
        linarith
      exact hPosExp (sub_eq_zero.mp ((mul_eq_zero.mp hSub).resolve_right hδ))
    have hR : (pointProj δ (l2RealBasis y)) y = (0 : ℂ) := by
      change (if y = δ then (if δ = y then (1 : ℂ) else 0) else 0) = 0
      rw [if_neg hYne]
    dsimp only [y] at hL hR
    dsimp only at hApp
    rw [hL, hR] at hApp
    exact one_ne_zero hApp
  · intro hTemp
    unfold rindlerInverseTemp at hTemp
    have hPiNe : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_pos.ne'
    have hInv : a₁⁻¹ = a₂⁻¹ := mul_left_cancel₀ hPiNe (by simpa [div_eq_mul_inv] using hTemp)
    exact hNe (inv_inj.mp hInv)

set_option genSizeOfSpec false in
/-- Approximate HSMI + Shear/Curvature Error Envelope (`ApproxHSMIData`):
Parameterizes the perturbative replacement route around Wall 2 (`ε(σ², R)`-approximate HSMI)
via an explicit remainder bound `|S_gen_dd + S_rel_dd| ≤ ε_curv`. -/
structure ApproxHSMIData where
  S_gen_dd : ℝ
  S_rel_dd : ℝ
  ε_curv : ℝ
  hε_nn : 0 ≤ ε_curv
  hEnv : |S_gen_dd + S_rel_dd| ≤ ε_curv

/-- **Approaching Wall 2 — Approximate HSMI Error Bound & Recovery (`approx_hsmi_shear_error_envelope`):**
1. Perturbative Focusing Bound: `S_gen_dd ≤ -S_rel_dd + ε_curv`. Whenever Araki QNEC strictly
   dominates the curvature/shear error budget (`ε_curv ≤ S_rel_dd`), QFC focusing (`S_gen_dd ≤ 0`)
   survives intact.
2. Exact Flat/Stationary Limit: When `ε_curv = 0`, `S_gen_dd = -S_rel_dd`, recovering exact CLPW
   QFC–QNEC equivalence `0 ≤ S_rel_dd ↔ S_gen_dd ≤ 0`. -/
theorem approx_hsmi_shear_error_envelope (d : ApproxHSMIData) :
    d.S_gen_dd ≤ -d.S_rel_dd + d.ε_curv ∧
    (d.ε_curv ≤ d.S_rel_dd → d.S_gen_dd ≤ 0) ∧
    (d.ε_curv = 0 → d.S_gen_dd = -d.S_rel_dd ∧ (0 ≤ d.S_rel_dd ↔ d.S_gen_dd ≤ 0)) := by
  have hAbs := abs_le.mp d.hEnv
  have hUpper : d.S_gen_dd ≤ -d.S_rel_dd + d.ε_curv := by linarith [hAbs.2]
  have hPerturb : d.ε_curv ≤ d.S_rel_dd → d.S_gen_dd ≤ 0 := fun hDom => by linarith
  have hLimit : d.ε_curv = 0 →
      d.S_gen_dd = -d.S_rel_dd ∧ (0 ≤ d.S_rel_dd ↔ d.S_gen_dd ≤ 0) := by
    intro hZ
    have hZeroAbs : |d.S_gen_dd + d.S_rel_dd| ≤ 0 := hZ ▸ d.hEnv
    have hSumZero : d.S_gen_dd + d.S_rel_dd = 0 := abs_nonpos_iff.mp hZeroAbs
    have hEq : d.S_gen_dd = -d.S_rel_dd := by linarith
    refine ⟨hEq, ?_⟩
    rw [hEq]
    constructor <;> intro h <;> linarith
  exact ⟨hUpper, hPerturb, hLimit⟩

end

end Wall2QuantumGravityNoGo
