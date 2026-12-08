import InevitableLaws.HorizonThermodynamicsAndGravity
import LorentzianSpacetimeGravity.FourDimAndSyntheticTCD
import CFP9AnalyticFrontiers.PowersTypeIIIFactors
import TypeIIIQNEC.ArakiQNECAndCLPWBridge
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Finite-Capacity Coarse-Grained QNEC & UV Breakdown (`ApproxHSMIAndEffectiveQNEC.FiniteCapacityCoarseGrainedQNEC`)

Pillar 2 of `ApproxHSMIAndEffectiveQNEC` (`CFP14`), building downward on
`InevitableLaws.HorizonThermodynamicsAndGravity`, `LorentzianContinuumEmergence.KRPhaseSuppression`,
`CFP9AnalyticFrontiers.PowersTypeIIIFactors`, `TypeIIIQNEC.ArakiQNECAndCLPWBridge`, and Mathlib
calculus (`HasDerivAt`, `monotoneOn_of_deriv_nonneg`).

1. **Planck Length from Finite Entropy Capacity (`planck_length_from_finite_entropy_capacity`):**
   Proves `(planckLength hbar (horizonNewtonConstant hbar η_S) c) ^ 2 = 1 / (4 * η_S * c ^ 3)`
   for finite entropy density `η_S > 0` and proves both `ℓ_P² → 0` and `ℓ_P → 0` as `η_S → ∞`.
2. **Taylor/MVT Discrete Second-Difference Remainder (`discreteSecondDiff`,
   `discreteSecondDiff_ge_of_deriv4_bound`):**
   Via Mathlib `HasDerivAt` and `monotoneOn_of_deriv_nonneg`, proves the exact 4th-order Taylor
   lower bound `discreteSecondDiff f lam h ≥ f'' lam - (1 / 12) * M₄ * h ^ 2` whenever
   `|f'''' x| ≤ M₄` on `[lam - h, lam + h]`.
3. **Coarse-Grained UV Bound Above Critical `β_c` (`finite_capacity_coarse_qnec_uv_bound`):**
   Bridges `LorentzianContinuumEmergence.kr_exponential_suppression_above_critical_beta` (`β > β_c`)
   and `CFP9AnalyticFrontiers.arakiRelEnt_localPerturb_eq` to prove
   `discreteSecondDiff f lam h ≥ -uvDefect c_UV c_KR γ ℓ_P Δx` where
   `uvDefect = c_UV * (ℓ_P / Δx)² + c_KR * exp (-γ * (Δx / ℓ_P)²)`, tending to `0` as
   `Δx → ∞` at fixed finite `ℓ_P > 0` (without `a → 0`).
4. **Two Sharp UV Countermodels:**
   - `sub_planck_uv_window_breaks_effective_qnec`: joins `InevitableLaws.planck_length_localization_wall`
     for `0 < Δx < ℓ_P`, showing both horizon localization trapping and `uvDefect → +∞` as `Δx → 0⁺`.
   - `subcritical_kr_phase_destroys_coarse_window`: joins `kr_dominates_below_critical_beta`
     (`β < β_c`), showing KR contamination exceeds every finite defect tolerance `τ`.
-/

namespace ApproxHSMIAndEffectiveQNEC

open scoped BigOperators
open Filter Topology
open InevitableLaws
open LorentzianSpacetimeGravity
open CFP9AnalyticFrontiers
open QuantumOperatorLayer
open UmegakiDPI

/-! ## Section 1: Planck Length from Finite Horizon Entropy Capacity -/

section PlanckFromCapacity

/-- **Planck Length from Finite Entropy Capacity (`planck_length_from_finite_entropy_capacity`):**
Under Jacobson's calibrated Newton constant `G = horizonNewtonConstant hbar η_S = 1 / (4 * hbar * η_S)`:
1. `(planckLength hbar G c) ^ 2 = 1 / (4 * η_S * c ^ 3)` (`> 0` for any finite `0 < η_S`), and
2. As entropy capacity `η_S → +∞`, both `ℓ_P² → 0` and `ℓ_P → 0` along `Filter.atTop`. -/
theorem planck_length_from_finite_entropy_capacity
    (hbar c : ℝ) (hhbar : 0 < hbar) (hc : 0 < c) :
    (∀ η_S : ℝ, 0 < η_S →
      (planckLength hbar (horizonNewtonConstant hbar η_S) c) ^ 2 = 1 / (4 * η_S * c ^ 3) ∧
      0 < planckLength hbar (horizonNewtonConstant hbar η_S) c) ∧
    Tendsto (fun η_S : ℝ => (planckLength hbar (horizonNewtonConstant hbar η_S) c) ^ 2)
      atTop (𝓝 0) ∧
    Tendsto (fun η_S : ℝ => planckLength hbar (horizonNewtonConstant hbar η_S) c)
      atTop (𝓝 0) := by
  have hFormula : ∀ η_S : ℝ, 0 < η_S →
      hbar * horizonNewtonConstant hbar η_S / c ^ 3 = 1 / (4 * η_S * c ^ 3) := by
    intro η_S hη
    unfold horizonNewtonConstant
    field_simp [hhbar.ne', hη.ne', hc.ne']
  have hPoint : ∀ η_S : ℝ, 0 < η_S →
      (planckLength hbar (horizonNewtonConstant hbar η_S) c) ^ 2 = 1 / (4 * η_S * c ^ 3) ∧
      0 < planckLength hbar (horizonNewtonConstant hbar η_S) c := by
    intro η_S hη
    unfold planckLength
    rw [hFormula η_S hη]
    have hPos : 0 < 1 / (4 * η_S * c ^ 3) := by positivity
    exact ⟨Real.sq_sqrt hPos.le, Real.sqrt_pos.mpr hPos⟩
  have hLimBase : Tendsto (fun η_S : ℝ => 1 / (4 * η_S * c ^ 3)) atTop (𝓝 0) := by
    have hEq : (fun η_S : ℝ => 1 / (4 * η_S * c ^ 3)) =
        fun η_S : ℝ => (4 * c ^ 3)⁻¹ * η_S⁻¹ := by
      funext η_S
      ring
    rw [hEq]
    have hM := tendsto_inv_atTop_zero.const_mul (4 * c ^ 3)⁻¹
    rw [mul_zero] at hM
    exact hM
  have hLimSq : Tendsto
      (fun η_S : ℝ => (planckLength hbar (horizonNewtonConstant hbar η_S) c) ^ 2)
      atTop (𝓝 0) := by
    refine hLimBase.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with η_S hη
    exact (hPoint η_S hη).1.symm
  have hLimSqrtBase : Tendsto (fun η_S : ℝ => Real.sqrt (1 / (4 * η_S * c ^ 3))) atTop (𝓝 0) := by
    have hCont : Tendsto Real.sqrt (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto (0 : ℝ))
    exact hCont.comp hLimBase
  have hLimLen : Tendsto
      (fun η_S : ℝ => planckLength hbar (horizonNewtonConstant hbar η_S) c)
      atTop (𝓝 0) := by
    refine hLimSqrtBase.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with η_S hη
    unfold planckLength
    rw [hFormula η_S hη]
  exact ⟨hPoint, hLimSq, hLimLen⟩

end PlanckFromCapacity

/-! ## Section 2: Taylor/MVT Discrete Second-Difference Bound & Coarse-Grained QNEC -/

section CoarseGrainedQNEC

/-- Symmetric discrete second difference `Δ_h² f(λ) = (f(λ + h) - 2 f(λ) + f(λ - h)) / h²`. -/
noncomputable def discreteSecondDiff (f : ℝ → ℝ) (lam h : ℝ) : ℝ :=
  (f (lam + h) - 2 * f lam + f (lam - h)) / h ^ 2

/-- Combined UV coarse-graining defect: discrete finite-difference remainder `c_UV (ℓ_P / Δx)²`
plus Loomis–Carlip Kleitman–Rothschild pancake suppression `c_KR exp(-γ (Δx / ℓ_P)²)`. -/
noncomputable def uvDefect (c_UV c_KR γ ℓ_P Δx : ℝ) : ℝ :=
  c_UV * (ℓ_P / Δx) ^ 2 + c_KR * Real.exp (-γ * (Δx / ℓ_P) ^ 2)

/-- **Taylor/MVT 4th-Order Discrete Second-Difference Lower Bound
(`discreteSecondDiff_ge_of_deriv4_bound`):**
Using Mathlib `HasDerivAt` and `monotoneOn_of_deriv_nonneg`, any 4-times differentiable
profile `f` on `ℝ` with `|f'''' x| ≤ M₄` on `[λ - h, λ + h]` (`h > 0`) obeys
`discreteSecondDiff f lam h ≥ f'' lam - (1 / 12) * M₄ * h ^ 2`. -/
theorem discreteSecondDiff_ge_of_deriv4_bound
    (f f' f'' f''' f'''' : ℝ → ℝ) (lam h M₄ : ℝ) (hh : 0 < h)
    (hf1 : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hf2 : ∀ x : ℝ, HasDerivAt f' (f'' x) x)
    (hf3 : ∀ x : ℝ, HasDerivAt f'' (f''' x) x)
    (hf4 : ∀ x : ℝ, HasDerivAt f''' (f'''' x) x)
    (hM4 : ∀ x ∈ Set.Icc (lam - h) (lam + h), |f'''' x| ≤ M₄) :
    f'' lam - (1 / 12 : ℝ) * M₄ * h ^ 2 ≤ discreteSecondDiff f lam h := by
  let φ : ℝ → ℝ := fun t =>
    f (lam + t) + f (lam - t) - 2 * f lam - f'' lam * t ^ 2 + (1 / 12 : ℝ) * M₄ * t ^ 4
  let φ' : ℝ → ℝ := fun t =>
    f' (lam + t) - f' (lam - t) - 2 * f'' lam * t + (1 / 3 : ℝ) * M₄ * t ^ 3
  let φ'' : ℝ → ℝ := fun t =>
    f'' (lam + t) + f'' (lam - t) - 2 * f'' lam + M₄ * t ^ 2
  let φ''' : ℝ → ℝ := fun t =>
    f''' (lam + t) - f''' (lam - t) + 2 * M₄ * t
  let φ'''' : ℝ → ℝ := fun t =>
    f'''' (lam + t) + f'''' (lam - t) + 2 * M₄
  have hAddDeriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => lam + s) 1 t := fun t => by
    simpa using (hasDerivAt_id t).const_add lam
  have hSubDeriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => lam - s) (-1) t := fun t => by
    simpa using (hasDerivAt_const t lam).sub (hasDerivAt_id t)
  have hφ1 : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
    intro t
    have hP := (hf1 (lam + t)).comp t (hAddDeriv t)
    have hM := (hf1 (lam - t)).comp t (hSubDeriv t)
    have hSq : HasDerivAt (fun s : ℝ => f'' lam * s ^ 2) (2 * f'' lam * t) t := by
      have h2 := ((hasDerivAt_id t).pow 2).const_mul (f'' lam)
      convert h2 using 1
      dsimp only [id_eq]
      ring
    have hQu : HasDerivAt (fun s : ℝ => (1 / 12 : ℝ) * M₄ * s ^ 4) ((1 / 3 : ℝ) * M₄ * t ^ 3) t := by
      have h4 := ((hasDerivAt_id t).pow 4).const_mul ((1 / 12 : ℝ) * M₄)
      convert h4 using 1
      dsimp only [id_eq]
      ring
    have hSum := (((hP.add hM).sub_const (2 * f lam)).sub hSq).add hQu
    convert hSum using 1
    dsimp only [φ']
    ring
  have hφ2 : ∀ t : ℝ, HasDerivAt φ' (φ'' t) t := by
    intro t
    have hP := (hf2 (lam + t)).comp t (hAddDeriv t)
    have hM := (hf2 (lam - t)).comp t (hSubDeriv t)
    have hLin : HasDerivAt (fun s : ℝ => 2 * f'' lam * s) (2 * f'' lam) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * f'' lam)
    have hCu : HasDerivAt (fun s : ℝ => (1 / 3 : ℝ) * M₄ * s ^ 3) (M₄ * t ^ 2) t := by
      have h3 := ((hasDerivAt_id t).pow 3).const_mul ((1 / 3 : ℝ) * M₄)
      convert h3 using 1
      dsimp only [id_eq]
      ring
    have hSum := ((hP.sub hM).sub hLin).add hCu
    convert hSum using 1
    dsimp only [φ'']
    ring
  have hφ3 : ∀ t : ℝ, HasDerivAt φ'' (φ''' t) t := by
    intro t
    have hP := (hf3 (lam + t)).comp t (hAddDeriv t)
    have hM := (hf3 (lam - t)).comp t (hSubDeriv t)
    have hSq : HasDerivAt (fun s : ℝ => M₄ * s ^ 2) (2 * M₄ * t) t := by
      have h2 := ((hasDerivAt_id t).pow 2).const_mul M₄
      convert h2 using 1
      dsimp only [id_eq]
      ring
    have hSum := ((hP.add hM).sub_const (2 * f'' lam)).add hSq
    convert hSum using 1
    dsimp only [φ''']
    ring
  have hφ4 : ∀ t : ℝ, HasDerivAt φ''' (φ'''' t) t := by
    intro t
    have hP := (hf4 (lam + t)).comp t (hAddDeriv t)
    have hM := (hf4 (lam - t)).comp t (hSubDeriv t)
    have hLin : HasDerivAt (fun s : ℝ => 2 * M₄ * s) (2 * M₄) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * M₄)
    have hSum := (hP.sub hM).add hLin
    convert hSum using 1
    dsimp only [φ'''']
    ring
  have hNonneg4 : ∀ t ∈ Set.Icc 0 h, 0 ≤ φ'''' t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have hth : t ≤ h := ht.2
    have hpMem : lam + t ∈ Set.Icc (lam - h) (lam + h) := ⟨by linarith, by linarith⟩
    have hmMem : lam - t ∈ Set.Icc (lam - h) (lam + h) := ⟨by linarith, by linarith⟩
    have hp := neg_le_of_abs_le (hM4 (lam + t) hpMem)
    have hm := neg_le_of_abs_le (hM4 (lam - t) hmMem)
    dsimp only [φ'''']
    linarith
  have hMono3 : MonotoneOn φ''' (Set.Icc 0 h) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 h)
      (fun t _ => (hφ4 t).continuousAt.continuousWithinAt)
      (fun t _ => (hφ4 t).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hφ4 t).deriv]; exact hNonneg4 t (interior_subset ht))
  have h0mem : (0 : ℝ) ∈ Set.Icc 0 h := ⟨le_rfl, hh.le⟩
  have hφ'''_0 : φ''' 0 = 0 := by simp [φ''']
  have hNonneg3 : ∀ t ∈ Set.Icc 0 h, 0 ≤ φ''' t := by
    intro t ht
    have hle := hMono3 h0mem ht ht.1
    linarith [hφ'''_0]
  have hMono2 : MonotoneOn φ'' (Set.Icc 0 h) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 h)
      (fun t _ => (hφ3 t).continuousAt.continuousWithinAt)
      (fun t _ => (hφ3 t).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hφ3 t).deriv]; exact hNonneg3 t (interior_subset ht))
  have hφ''_0 : φ'' 0 = 0 := by dsimp [φ'']; simp; ring
  have hNonneg2 : ∀ t ∈ Set.Icc 0 h, 0 ≤ φ'' t := by
    intro t ht
    have hle := hMono2 h0mem ht ht.1
    linarith [hφ''_0]
  have hMono1 : MonotoneOn φ' (Set.Icc 0 h) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 h)
      (fun t _ => (hφ2 t).continuousAt.continuousWithinAt)
      (fun t _ => (hφ2 t).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hφ2 t).deriv]; exact hNonneg2 t (interior_subset ht))
  have hφ'_0 : φ' 0 = 0 := by simp [φ']
  have hNonneg1 : ∀ t ∈ Set.Icc 0 h, 0 ≤ φ' t := by
    intro t ht
    have hle := hMono1 h0mem ht ht.1
    linarith [hφ'_0]
  have hMono0 : MonotoneOn φ (Set.Icc 0 h) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 h)
      (fun t _ => (hφ1 t).continuousAt.continuousWithinAt)
      (fun t _ => (hφ1 t).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hφ1 t).deriv]; exact hNonneg1 t (interior_subset ht))
  have hφ_0 : φ 0 = 0 := by dsimp [φ]; simp; ring
  have hhmem : h ∈ Set.Icc 0 h := ⟨hh.le, le_rfl⟩
  have hφ_h : 0 ≤ φ h := by
    have hle := hMono0 h0mem hhmem hh.le
    linarith [hφ_0]
  have hSqPos : 0 < h ^ 2 := sq_pos_of_pos hh
  unfold discreteSecondDiff
  rw [le_div_iff₀ hSqPos]
  dsimp only [φ] at hφ_h
  have hExpand :
      (f'' lam - (1 / 12 : ℝ) * M₄ * h ^ 2) * h ^ 2 ≤ f (lam + h) - 2 * f lam + f (lam - h) := by
    have hAlg : (1 / 12 : ℝ) * M₄ * h ^ 4 = ((1 / 12 : ℝ) * M₄ * h ^ 2) * h ^ 2 := by ring
    linarith
  exact hExpand

/-- **Finite-Capacity Coarse-Grained QNEC UV Bound (`finite_capacity_coarse_qnec_uv_bound`):**
For any `β > β_c = (log 2) / (4 c_act)` (`KRPhaseSuppression`), finite-cylinder stability
(`CFP9AnalyticFrontiers.arakiRelEnt_localPerturb_eq`), and 4th-order differentiable Araki profile
evaluated at coarse-grained step `h = ℓ_P / Δx` with `|f''''| ≤ 12 * c_UV` and KR contamination
`-c_KR * krToManifoldRatio ... n ≤ f'' lam`:
1. There exist `γ > 0` and `N₀ ≥ 1` such that whenever `N₀ ≤ n` and `(Δx / ℓ_P)² ≤ n²`,
   `discreteSecondDiff f lam (ℓ_P / Δx) ≥ -uvDefect c_UV c_KR γ ℓ_P Δx`,
2. Finite-cylinder Araki relative entropy stays `k`-site exact and `N`-independent at every
   cutoff `m ≥ k`, and
3. `uvDefect c_UV c_KR γ ℓ_P Δx → 0` as `Δx → +∞` at fixed finite Planck length `ℓ_P > 0`
   (without `a → 0`). -/
theorem finite_capacity_coarse_qnec_uv_bound
    (f f' f'' f''' f'''' : ℝ → ℝ) (lam : ℝ)
    (c_UV c_KR ℓ_P Δx β c_act C_kr c_m0 C_m : ℝ)
    (hℓ : 0 < ℓ_P) (hΔ : 0 < Δx) (hcKR : 0 ≤ c_KR)
    (hc_act : 0 < c_act) (hβ : criticalBetaKR c_act < β)
    (hf1 : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hf2 : ∀ x : ℝ, HasDerivAt f' (f'' x) x)
    (hf3 : ∀ x : ℝ, HasDerivAt f'' (f''' x) x)
    (hf4 : ∀ x : ℝ, HasDerivAt f''' (f'''' x) x)
    (hM4 : ∀ x ∈ Set.Icc (lam - ℓ_P / Δx) (lam + ℓ_P / Δx), |f'''' x| ≤ 12 * c_UV)
    {lamP : ℝ} (h0P : 0 < lamP) (k : ℕ) (φk : DensityState (QubitConfig k)) :
    (∃ (γ : ℝ) (N₀ : ℕ), 0 < γ ∧ 1 ≤ N₀ ∧
      (∀ n : ℕ, N₀ ≤ n → (Δx / ℓ_P) ^ 2 ≤ (n : ℝ) ^ 2 →
        -c_KR * krToManifoldRatio β c_act C_kr c_m0 C_m n ≤ f'' lam →
        -uvDefect c_UV c_KR γ ℓ_P Δx ≤ discreteSecondDiff f lam (ℓ_P / Δx)) ∧
      Tendsto (uvDefect c_UV c_KR γ ℓ_P) atTop (𝓝 0)) ∧
    (∀ m : ℕ, k ≤ m →
      umegakiRelEnt ((localPerturbSeq lamP h0P k φk).state m) (powersCylinderState lamP h0P m) =
        umegakiRelEnt φk (powersCylinderState lamP h0P k)) := by
  obtain ⟨γ, N₀, hγ, hN₀, hKR, _⟩ :=
    kr_exponential_suppression_above_critical_beta hc_act hβ C_kr c_m0 C_m
  have hhPos : 0 < ℓ_P / Δx := div_pos hℓ hΔ
  have hTaylor := discreteSecondDiff_ge_of_deriv4_bound f f' f'' f''' f'''' lam (ℓ_P / Δx)
    (12 * c_UV) hhPos hf1 hf2 hf3 hf4 hM4
  have hUV_eq : (1 / 12 : ℝ) * (12 * c_UV) * (ℓ_P / Δx) ^ 2 = c_UV * (ℓ_P / Δx) ^ 2 := by ring
  refine ⟨⟨γ, N₀, hγ, hN₀, ?_, ?_⟩, fun m hkm => localPerturb_relEnt_eq_const h0P k φk hkm⟩
  · intro n hn hScale hKRLower
    have hExpLe : Real.exp (-γ * (n : ℝ) ^ 2) ≤ Real.exp (-γ * (Δx / ℓ_P) ^ 2) := by
      rw [Real.exp_le_exp]
      nlinarith
    have hRatioLe : krToManifoldRatio β c_act C_kr c_m0 C_m n ≤ Real.exp (-γ * (Δx / ℓ_P) ^ 2) :=
      (hKR n hn).trans hExpLe
    have hMulLe : -c_KR * Real.exp (-γ * (Δx / ℓ_P) ^ 2) ≤
        -c_KR * krToManifoldRatio β c_act C_kr c_m0 C_m n := by
      have hMul := mul_le_mul_of_nonneg_left hRatioLe hcKR
      linarith
    unfold uvDefect
    linarith [hTaylor, hUV_eq, hKRLower, hMulLe]
  · have hTerm1 : Tendsto (fun x : ℝ => c_UV * (ℓ_P / x) ^ 2) atTop (𝓝 0) := by
      have hEq : (fun x : ℝ => c_UV * (ℓ_P / x) ^ 2) =
          fun x : ℝ => (c_UV * ℓ_P ^ 2) * (x⁻¹ * x⁻¹) := by
        funext x
        ring
      rw [hEq]
      simpa only [mul_zero] using
        ((tendsto_inv_atTop_zero.mul tendsto_inv_atTop_zero).const_mul (c_UV * ℓ_P ^ 2))
    have hArg : Tendsto (fun x : ℝ => γ * (x / ℓ_P) ^ 2) atTop atTop := by
      have hDiv : Tendsto (fun x : ℝ => x / ℓ_P) atTop atTop := by
        have hEq : (fun x : ℝ => x / ℓ_P) = fun x : ℝ => ℓ_P⁻¹ * x := by funext x; ring
        rw [hEq]
        exact tendsto_id.const_mul_atTop (inv_pos.mpr hℓ)
      have hSq : Tendsto (fun x : ℝ => (x / ℓ_P) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hDiv
      exact hSq.const_mul_atTop hγ
    have hTerm2 : Tendsto (fun x : ℝ => c_KR * Real.exp (-γ * (x / ℓ_P) ^ 2)) atTop (𝓝 0) := by
      have hNeg : (fun x : ℝ => c_KR * Real.exp (-γ * (x / ℓ_P) ^ 2)) =
          fun x : ℝ => c_KR * Real.exp (-(γ * (x / ℓ_P) ^ 2)) := by
        funext x
        congr 2
        ring
      rw [hNeg]
      simpa only [mul_zero] using
        ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hArg).const_mul c_KR)
    unfold uvDefect
    simpa only [add_zero] using hTerm1.add hTerm2

end CoarseGrainedQNEC

/-! ## Section 3: Sharp UV Countermodels -/

section UVWalls

/-- **UV Countermodel 1 (`sub_planck_uv_window_breaks_effective_qnec`):**
Joins `InevitableLaws.planck_length_localization_wall`:
1. Any probe localized below `ℓ_P = planckLength hbar (horizonNewtonConstant hbar η_S) c`
   with `locEnergyMin hbar c Δx ≤ E` is trapped inside its Schwarzschild radius
   (`Δx < schwarzschildRadius G c E`);
2. `c_UV < uvDefect c_UV c_KR γ ℓ_P Δx` whenever `0 < Δx < ℓ_P` (`0 < c_UV`, `0 ≤ c_KR`); and
3. `uvDefect c_UV c_KR γ ℓ_P Δx → +∞` as `Δx → 0⁺`. -/
theorem sub_planck_uv_window_breaks_effective_qnec
    (hbar η_S c Δx E c_UV c_KR γ : ℝ)
    (hh : 0 < hbar) (hη : 0 < η_S) (hc : 0 < c) (hx : 0 < Δx)
    (hcUV : 0 < c_UV) (hcKR : 0 ≤ c_KR)
    (hEnergy : locEnergyMin hbar c Δx ≤ E)
    (hSubPlanck : Δx < planckLength hbar (horizonNewtonConstant hbar η_S) c) :
    let G := horizonNewtonConstant hbar η_S
    let ℓ_P := planckLength hbar G c
    Δx < schwarzschildRadius G c E ∧
    c_UV < uvDefect c_UV c_KR γ ℓ_P Δx ∧
    Tendsto (uvDefect c_UV c_KR γ ℓ_P) (𝓝[>] 0) atTop := by
  dsimp only
  let G := horizonNewtonConstant hbar η_S
  let ℓ_P := planckLength hbar G c
  have hG : 0 < G := by unfold G horizonNewtonConstant; positivity
  have hWall := (planck_length_localization_wall hh hG hc hx hEnergy).2 hSubPlanck
  have hℓPos : 0 < ℓ_P := lt_trans hx hSubPlanck
  have hRatioGt : 1 < ℓ_P / Δx := (one_lt_div hx).mpr hSubPlanck
  have hSqGt : 1 < (ℓ_P / Δx) ^ 2 := by nlinarith
  have hTerm2NN : 0 ≤ c_KR * Real.exp (-γ * (Δx / ℓ_P) ^ 2) :=
    mul_nonneg hcKR (Real.exp_pos _).le
  have hDefGt : c_UV < uvDefect c_UV c_KR γ ℓ_P Δx := by
    unfold uvDefect
    nlinarith
  have hInv : Tendsto (fun x : ℝ => x⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
  have hInvSq : Tendsto (fun x : ℝ => x⁻¹ * x⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    hInv.atTop_mul_atTop₀ hInv
  have hLead : Tendsto (fun x : ℝ => c_UV * (ℓ_P / x) ^ 2) (𝓝[>] (0 : ℝ)) atTop := by
    have hEq : (fun x : ℝ => c_UV * (ℓ_P / x) ^ 2) =
        fun x : ℝ => (c_UV * ℓ_P ^ 2) * (x⁻¹ * x⁻¹) := by
      funext x
      ring
    rw [hEq]
    exact hInvSq.const_mul_atTop (by positivity)
  have hTend : Tendsto (uvDefect c_UV c_KR γ ℓ_P) (𝓝[>] 0) atTop := by
    refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hLead
    filter_upwards with x
    unfold uvDefect
    have hnn : 0 ≤ c_KR * Real.exp (-γ * (x / ℓ_P) ^ 2) :=
      mul_nonneg hcKR (Real.exp_pos _).le
    linarith
  exact ⟨hWall, hDefGt, hTend⟩

/-- **UV Countermodel 2 (`subcritical_kr_phase_destroys_coarse_window`):**
Bridges `LorentzianContinuumEmergence.kr_dominates_below_critical_beta`: for `β < criticalBetaKR c_act`
(`0 < c_act`), the KR-to-manifold partition ratio grows faster than `exp (γ * n²)` and diverges
to `+∞`, so for any `0 < c_KR` and tolerance `τ : ℝ`, the KR defect exceeds `τ` for all
sufficiently large `n`. -/
theorem subcritical_kr_phase_destroys_coarse_window
    (β c_act C_kr c_m0 C_m c_KR τ : ℝ)
    (hc : 0 < c_act) (hβ_lt : β < criticalBetaKR c_act) (hcKR : 0 < c_KR) :
    (∃ (γ : ℝ) (N₀ : ℕ), 0 < γ ∧ 1 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n →
        Real.exp (γ * (n : ℝ) ^ 2) ≤ krToManifoldRatio β c_act C_kr c_m0 C_m n) ∧
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → τ < c_KR * krToManifoldRatio β c_act C_kr c_m0 C_m n) := by
  obtain ⟨γ, N₀, hγ, hN₀, hExp, hTend⟩ :=
    kr_dominates_below_critical_beta hc hβ_lt C_kr c_m0 C_m
  have hScaled : Tendsto (fun n : ℕ => c_KR * krToManifoldRatio β c_act C_kr c_m0 C_m n)
      atTop atTop :=
    hTend.const_mul_atTop hcKR
  have hEv := hScaled.eventually_gt_atTop τ
  rw [eventually_atTop] at hEv
  exact ⟨⟨γ, N₀, hγ, hN₀, hExp⟩, hEv⟩

end UVWalls

end ApproxHSMIAndEffectiveQNEC
