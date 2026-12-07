import LorentzianSpacetimeGravity.LorentzianLengthAndRadar
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import Becoming.Kernel.Modal
import ScaleRenormalization.ContinuousTimeScaling
import InevitableLaws.HorizonThermodynamicsAndGravity

/-!
# KR Phase Suppression, Synthetic `TCD(K, N)` & 4D Viability Selection (`LorentzianSpacetimeGravity.FourDimAndSyntheticTCD`)

Absorbs all results of `LorentzianContinuumEmergence` (`KRPhaseSuppression`,
`SyntheticTCDAndManifoldRegularity`, `FourDimViabilitySelection`) directly atop the unified
`LorentzianLengthSpace` and `CausalZigzag` (`realRadarDist`) from `LorentzianLengthAndRadar`:

1. **Loomis–Carlip Kleitman–Rothschild Phase Suppression:**
   `criticalBetaKR_pos`, `krToManifoldRatio_pos`, `krToManifoldRatio_eq_exp`,
   `kr_exponential_suppression_above_critical_beta`, `kr_dominates_below_critical_beta`, and
   `kr_suppressed_with_horizon_area_law`.
2. **Synthetic `TCD(K, N)`, Sturm Bonnet–Myers & Alexandrov Curvature:**
   Boltzmann density `u(s) = exp (-H(s)/N)` (`tcd_entropic_convexity_iff_raychaudhuri_concavity`),
   `TCD(0, N)` Brunn–Minkowski concavity, Wronskian Bishop–Gromov monotonicity, timelike
   Bonnet–Myers bound `τ ≤ π √(N/K)`, Alexandrov scalar curvature extraction, conditional
   `ConnectedLorentzianTimeSpace` local chart extraction via `realRadarDist`, plus sharp
   countermodels (`conical_singularity_breaks_smooth_manifold_chart`,
   `sub_ballistic_fractal_breaks_tangent_smoothness`, and
   `unconditional_lorentzian_cheeger_colding_open_boundary`).
3. **Weyl Degrees of Freedom, Keplerian Stability & Conditional `D = 3 + 1` Uniqueness:**
   `twelve_dvd_weyl_numerator`, `weylComponents_three_eq_zero`, `weylComponents_four_eq_ten`,
   `weylComponents_pos_iff_ge_four`, `effective_potential_first_deriv`,
   `effective_potential_second_deriv`, `effective_potential_second_deriv_at_orbit`,
   `stable_bound_orbit_iff_spatial_dim_three`, `spacetime_4d_unique_viable_gravity_dimension`, and
   `dimension_selection_conditional_not_absolute`.

Scope & Limitations (`Not proved`): proves conditional `D = 3 + 1` selection (given Weyl
propagation + stable circular Keplerian orbits) and conditional chart extraction; unconditional
Lorentzian Cheeger–Colding and non-perturbative 4D causal-set measure existence remain open.
-/

namespace LorentzianSpacetimeGravity

open Filter Topology Real

noncomputable section

/-! ## Section 1: Loomis–Carlip Kleitman–Rothschild Phase Suppression -/

/-- Critical inverse temperature `β_c = (log 2) / (4 * c_act)` separating the KR
combinatorial-entropy phase from the action-suppressed manifold phase. -/
def criticalBetaKR (c_act : ℝ) : ℝ :=
  Real.log 2 / (4 * c_act)

theorem criticalBetaKR_pos {c_act : ℝ} (hc : 0 < c_act) :
    0 < criticalBetaKR c_act := by
  unfold criticalBetaKR
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

/-- KR pancake combinatorial entropy `S_KR(n) = (log 2 / 4) * n^2 + C_kr * n^(3/2)`. -/
def krCombinatorialEntropy (C_kr : ℝ) (n : ℕ) : ℝ :=
  (Real.log 2 / 4) * (n : ℝ) ^ 2 + C_kr * (n : ℝ) ^ ((3 : ℝ) / 2)

/-- KR pancake quadratic action penalty `β * A_KR(n) = β * c_act * n^2`. -/
def krQuadraticAction (β c_act : ℝ) (n : ℕ) : ℝ :=
  β * c_act * (n : ℝ) ^ 2

/-- Effective free-entropy exponent of the KR sector: `S_KR(n) - β * A_KR(n)`. -/
def krEffectiveExponent (β c_act C_kr : ℝ) (n : ℕ) : ℝ :=
  krCombinatorialEntropy C_kr n - krQuadraticAction β c_act n

/-- KR sector partition weight `exp (S_KR(n) - β * A_KR(n))`. -/
def krPartitionWeight (β c_act C_kr : ℝ) (n : ℕ) : ℝ :=
  Real.exp (krEffectiveExponent β c_act C_kr n)

/-- Manifold-like causal set sub-quadratic combinatorial entropy `C_m * n * log n`. -/
def manifoldEntropy (C_m : ℝ) (n : ℕ) : ℝ :=
  C_m * (n : ℝ) * Real.log (n : ℝ)

/-- Manifold-like causal set linear action `β * c_m0 * n`. -/
def manifoldAction (β c_m0 : ℝ) (n : ℕ) : ℝ :=
  β * c_m0 * (n : ℝ)

/-- Manifold sector partition weight `exp (S_m(n) - β * A_m(n))`. -/
def manifoldPartitionWeight (β c_m0 C_m : ℝ) (n : ℕ) : ℝ :=
  Real.exp (manifoldEntropy C_m n - manifoldAction β c_m0 n)

/-- KR-to-manifold partition ratio `Z_KR(n) / Z_manifold(n)`. -/
def krToManifoldRatio (β c_act C_kr c_m0 C_m : ℝ) (n : ℕ) : ℝ :=
  krPartitionWeight β c_act C_kr n / manifoldPartitionWeight β c_m0 C_m n

theorem krToManifoldRatio_pos (β c_act C_kr c_m0 C_m : ℝ) (n : ℕ) :
    0 < krToManifoldRatio β c_act C_kr c_m0 C_m n := by
  unfold krToManifoldRatio krPartitionWeight manifoldPartitionWeight
  exact div_pos (Real.exp_pos _) (Real.exp_pos _)

theorem krToManifoldRatio_eq_exp (β c_act C_kr c_m0 C_m : ℝ) (n : ℕ) :
    krToManifoldRatio β c_act C_kr c_m0 C_m n =
      Real.exp ((Real.log 2 / 4 - β * c_act) * (n : ℝ) ^ 2 +
        (C_kr * (n : ℝ) ^ ((3 : ℝ) / 2) - C_m * (n : ℝ) * Real.log (n : ℝ) +
          β * c_m0 * (n : ℝ))) := by
  unfold krToManifoldRatio krPartitionWeight manifoldPartitionWeight
    krEffectiveExponent krCombinatorialEntropy krQuadraticAction
    manifoldEntropy manifoldAction
  rw [← Real.exp_sub]
  congr 1
  ring

theorem nat_mul_log_le_two_rpow_three_halves {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (n : ℝ) * Real.log (n : ℝ) ∧
      (n : ℝ) * Real.log (n : ℝ) ≤ 2 * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge_one
  refine ⟨mul_nonneg hn_pos.le hlog_nn, ?_⟩
  have hsqrt_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  have hlog_sqrt : Real.log ((n : ℝ) ^ ((1 : ℝ) / 2)) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) :=
    (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
  have hlog_eq : Real.log (n : ℝ) = 2 * Real.log ((n : ℝ) ^ ((1 : ℝ) / 2)) := by
    rw [Real.log_rpow hn_pos]
    ring
  have hlog_le : Real.log (n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [hlog_eq]
    linarith
  have hmul : (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * (2 * (n : ℝ) ^ ((1 : ℝ) / 2)) :=
    mul_le_mul_of_nonneg_left hlog_le hn_pos.le
  have hpow : (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) ^ ((3 : ℝ) / 2) := by
    calc (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2)
        = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ ((1 : ℝ) + (1 : ℝ) / 2) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ ((3 : ℝ) / 2) := by norm_num
  linarith [hmul, hpow]

theorem subleading_abs_bound (C_kr C_m β c_m0 : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    |C_kr * (n : ℝ) ^ ((3 : ℝ) / 2) - C_m * (n : ℝ) * Real.log (n : ℝ) + β * c_m0 * (n : ℝ)| ≤
      (|C_kr| + 2 * |C_m| + |β * c_m0|) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hrpow_nn : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hn_pos.le _
  have h1 : (n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := by
    conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn_ge_one (by norm_num)
  have hlog := nat_mul_log_le_two_rpow_three_halves hn
  have t1 : |C_kr * (n : ℝ) ^ ((3 : ℝ) / 2)| ≤ |C_kr| * (n : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [abs_mul, abs_of_nonneg hrpow_nn]
  have t2 : |C_m * (n : ℝ) * Real.log (n : ℝ)| ≤ 2 * |C_m| * (n : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [mul_assoc, abs_mul, abs_of_nonneg hlog.1]
    have := mul_le_mul_of_nonneg_left hlog.2 (abs_nonneg C_m)
    linarith
  have t3 : |β * c_m0 * (n : ℝ)| ≤ |β * c_m0| * (n : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [abs_mul, abs_of_nonneg hn_pos.le]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg (β * c_m0))
  have tri1 :
      |C_kr * (n : ℝ) ^ ((3 : ℝ) / 2) - C_m * (n : ℝ) * Real.log (n : ℝ) + β * c_m0 * (n : ℝ)| ≤
        |C_kr * (n : ℝ) ^ ((3 : ℝ) / 2) - C_m * (n : ℝ) * Real.log (n : ℝ)| +
          |β * c_m0 * (n : ℝ)| := abs_add_le _ _
  have tri2 :
      |C_kr * (n : ℝ) ^ ((3 : ℝ) / 2) - C_m * (n : ℝ) * Real.log (n : ℝ)| ≤
        |C_kr * (n : ℝ) ^ ((3 : ℝ) / 2)| + |C_m * (n : ℝ) * Real.log (n : ℝ)| := abs_sub _ _
  linarith

theorem subleading_dominated_by_quadratic (K γ : ℝ) (hγ : 0 < γ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → K * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ γ * (n : ℝ) ^ 2 := by
  let M : ℕ := Nat.ceil ((K / γ) ^ 2) + 1
  refine ⟨M, by omega, ?_⟩
  intro n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hM_le : (K / γ) ^ 2 ≤ (n : ℝ) := by
    have hc : (K / γ) ^ 2 ≤ (Nat.ceil ((K / γ) ^ 2) : ℝ) := Nat.le_ceil _
    have hMn : (Nat.ceil ((K / γ) ^ 2) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil ((K / γ) ^ 2) ≤ n)
    linarith
  have hsqrt_le : K / γ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have hsq : (K / γ) ^ 2 ≤ ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by
      calc (K / γ) ^ 2 ≤ (n : ℝ) := hM_le
        _ = (n : ℝ) ^ ((1 : ℝ) / 2 * 2) := by norm_num
        _ = ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by rw [Real.rpow_mul hn_pos.le, Real.rpow_two]
    have h12_nn : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hn_pos.le _
    exact (abs_le_of_sq_le_sq' hsq h12_nn).2
  have hK_le : K ≤ γ * (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have := (div_le_iff₀ hγ).mp hsqrt_le
    linarith
  have hrpow32_nn : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hn_pos.le _
  have hmul := mul_le_mul_of_nonneg_right hK_le hrpow32_nn
  have hpow2 : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) ^ 2 := by
    rw [← Real.rpow_add hn_pos]
    norm_num
  calc K * (n : ℝ) ^ ((3 : ℝ) / 2)
      ≤ (γ * (n : ℝ) ^ ((1 : ℝ) / 2)) * (n : ℝ) ^ ((3 : ℝ) / 2) := hmul
    _ = γ * ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2)) := by ring
    _ = γ * (n : ℝ) ^ 2 := by rw [hpow2]

/-- **Loomis–Carlip Exponential Suppression Above Critical `β` (`kr_exponential_suppression_above_critical_beta`):**
For any positive action coupling `c_act > 0` and inverse temperature `β > (Real.log 2) / (4 * c_act)`,
there exist `γ > 0` and `N₀ ≥ 1` such that `krToManifoldRatio ≤ exp (-γ * n^2)` for all `n ≥ N₀`
and `krToManifoldRatio → 0` along `Filter.atTop`. -/
theorem kr_exponential_suppression_above_critical_beta
    {β c_act : ℝ} (hc : 0 < c_act) (hβ : criticalBetaKR c_act < β)
    (C_kr c_m0 C_m : ℝ) :
    ∃ (γ : ℝ) (N₀ : ℕ), 0 < γ ∧ 1 ≤ N₀ ∧
      (∀ n : ℕ, N₀ ≤ n →
        krToManifoldRatio β c_act C_kr c_m0 C_m n ≤ Real.exp (-γ * (n : ℝ) ^ 2)) ∧
      Tendsto (krToManifoldRatio β c_act C_kr c_m0 C_m) atTop (𝓝 0) := by
  have hβ_mul : Real.log 2 / 4 < β * c_act := by
    have hdiv : Real.log 2 / (4 * c_act) < β := hβ
    have h1 : Real.log 2 / 4 / c_act < β := by
      simpa only [div_div] using hdiv
    exact (div_lt_iff₀ hc).mp h1
  let δ : ℝ := β * c_act - Real.log 2 / 4
  have hδ : 0 < δ := sub_pos.mpr hβ_mul
  let γ : ℝ := δ / 2
  have hγ : 0 < γ := half_pos hδ
  let K : ℝ := |C_kr| + 2 * |C_m| + |β * c_m0|
  obtain ⟨N₀, hN₀_ge, hdom⟩ := subleading_dominated_by_quadratic K γ hγ
  have hbound : ∀ n : ℕ, N₀ ≤ n →
      krToManifoldRatio β c_act C_kr c_m0 C_m n ≤ Real.exp (-γ * (n : ℝ) ^ 2) := by
    intro n hn
    have hn1 : 1 ≤ n := hN₀_ge.trans hn
    rw [krToManifoldRatio_eq_exp, Real.exp_le_exp]
    have hsub := le_trans (le_abs_self _) (subleading_abs_bound C_kr C_m β c_m0 hn1)
    have hdom_n := hdom n hn
    have hlead : Real.log 2 / 4 - β * c_act = -2 * γ := by
      dsimp [γ, δ]
      ring
    rw [hlead]
    linarith
  refine ⟨γ, N₀, hγ, hN₀_ge, hbound, ?_⟩
  have hexp_tend : Tendsto (fun n : ℕ => Real.exp (-(γ * (n : ℝ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hγ)
  refine squeeze_zero' (.of_forall fun n => (krToManifoldRatio_pos β c_act C_kr c_m0 C_m n).le)
    ?_ hexp_tend
  filter_upwards [eventually_ge_atTop N₀] with n hn
  have hn1 : 1 ≤ n := hN₀_ge.trans hn
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hexp_le : Real.exp (-γ * (n : ℝ) ^ 2) ≤ Real.exp (-(γ * (n : ℝ))) := by
    rw [Real.exp_le_exp]
    nlinarith
  exact (hbound n hn).trans hexp_le

/-- **KR Combinatorial-Entropy Dominance Below Critical `β` (`kr_dominates_below_critical_beta`):**
For `0 ≤ β < (Real.log 2) / (4 * c_act)` with `c_act > 0`, there exist `γ > 0` and `N₀ ≥ 1`
such that `Real.exp (γ * (n : ℝ) ^ 2) ≤ krToManifoldRatio β c_act C_kr c_m0 C_m n` for all
`n ≥ N₀`, and the KR-to-manifold partition ratio diverges to `+∞`. -/
theorem kr_dominates_below_critical_beta
    {β c_act : ℝ} (hc : 0 < c_act) (hβ_lt : β < criticalBetaKR c_act)
    (C_kr c_m0 C_m : ℝ) :
    ∃ (γ : ℝ) (N₀ : ℕ), 0 < γ ∧ 1 ≤ N₀ ∧
      (∀ n : ℕ, N₀ ≤ n →
        Real.exp (γ * (n : ℝ) ^ 2) ≤ krToManifoldRatio β c_act C_kr c_m0 C_m n) ∧
      Tendsto (krToManifoldRatio β c_act C_kr c_m0 C_m) atTop atTop := by
  have hβ_mul : β * c_act < Real.log 2 / 4 := by
    have hdiv : β < Real.log 2 / (4 * c_act) := hβ_lt
    have h1 : β < Real.log 2 / 4 / c_act := by
      simpa only [div_div] using hdiv
    exact (lt_div_iff₀ hc).mp h1
  let δ : ℝ := Real.log 2 / 4 - β * c_act
  have hδ : 0 < δ := sub_pos.mpr hβ_mul
  let γ : ℝ := δ / 2
  have hγ : 0 < γ := half_pos hδ
  let K : ℝ := |C_kr| + 2 * |C_m| + |β * c_m0|
  obtain ⟨N₀, hN₀_ge, hdom⟩ := subleading_dominated_by_quadratic K γ hγ
  have hbound : ∀ n : ℕ, N₀ ≤ n →
      Real.exp (γ * (n : ℝ) ^ 2) ≤ krToManifoldRatio β c_act C_kr c_m0 C_m n := by
    intro n hn
    have hn1 : 1 ≤ n := hN₀_ge.trans hn
    rw [krToManifoldRatio_eq_exp, Real.exp_le_exp]
    have hsub := le_trans (neg_le_abs _) (subleading_abs_bound C_kr C_m β c_m0 hn1)
    have hdom_n := hdom n hn
    have hlead : Real.log 2 / 4 - β * c_act = 2 * γ := by
      dsimp [γ, δ]
      ring
    rw [hlead]
    linarith
  refine ⟨γ, N₀, hγ, hN₀_ge, hbound, ?_⟩
  have hexp_tend : Tendsto (fun n : ℕ => Real.exp (γ * (n : ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hγ)
  refine tendsto_atTop_mono' atTop ?_ hexp_tend
  filter_upwards [eventually_ge_atTop N₀] with n hn
  have hn1 : 1 ≤ n := hN₀_ge.trans hn
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hexp_le : Real.exp (γ * (n : ℝ)) ≤ Real.exp (γ * (n : ℝ) ^ 2) := by
    rw [Real.exp_le_exp]
    nlinarith
  exact hexp_le.trans (hbound n hn)

/-- **Bridge to `InevitableLaws.horizon_area_law_scales_below_volume` (`kr_suppressed_with_horizon_area_law`):**
Above `β_c`, the super-extensive `O(n^2)` KR pancake phase is exponentially suppressed while
surviving 3D spatial-horizon cuts obey the sub-volumetric area-entropy law `6 L^2 < L^3` and
`S_area(L) / (L^3 log 2) → 0`. -/
theorem kr_suppressed_with_horizon_area_law
    {β c_act : ℝ} (hc : 0 < c_act) (hβ : criticalBetaKR c_act < β)
    (C_kr c_m0 C_m : ℝ) :
    Tendsto (krToManifoldRatio β c_act C_kr c_m0 C_m) atTop (𝓝 0) ∧
      (∀ L : ℕ, 7 ≤ L → InevitableLaws.cubeBoundaryArea L < InevitableLaws.cubeVolume L) ∧
      Tendsto (fun L : ℕ => InevitableLaws.boundaryBellEntropy (InevitableLaws.cubeBoundaryArea L) /
        ((InevitableLaws.cubeVolume L : ℝ) * Real.log 2)) atTop (𝓝 0) := by
  obtain ⟨_, _, _, _, _, hTend⟩ := kr_exponential_suppression_above_critical_beta hc hβ C_kr c_m0 C_m
  exact ⟨hTend, InevitableLaws.horizon_area_law_scales_below_volume⟩

/-! ## Section 2: Boltzmann Density `u(s) = exp(-H(s)/N)` & Synthetic `TCD(K, N)` -/

/-- Boltzmann / Jacobi density `u(s) = exp (-H(s) / N)` along normalized geodesic parameter `s`. -/
def boltzmannDensity (H : ℝ → ℝ) (N s : ℝ) : ℝ :=
  Real.exp (-H s / N)

/-- First derivative of `u(s) = exp (-H(s) / N)`: `u'(s) = -(H'(s) / N) * u(s)`. -/
def boltzmannDensityDeriv1 (H H' : ℝ → ℝ) (N s : ℝ) : ℝ :=
  -(H' s / N) * boltzmannDensity H N s

/-- Second derivative of `u(s) = exp (-H(s) / N)`:
`u''(s) = (-H''(s) / N + (H'(s))^2 / N^2) * u(s)`. -/
def boltzmannDensityDeriv2 (H H' H'' : ℝ → ℝ) (N s : ℝ) : ℝ :=
  (-(H'' s / N) + (H' s) ^ 2 / N ^ 2) * boltzmannDensity H N s

theorem boltzmannDensity_pos (H : ℝ → ℝ) (N s : ℝ) :
    0 < boltzmannDensity H N s :=
  Real.exp_pos _

theorem boltzmannDensity_hasDerivAt {H H' : ℝ → ℝ} {N s : ℝ}
    (h1 : HasDerivAt H (H' s) s) :
    HasDerivAt (boltzmannDensity H N) (boltzmannDensityDeriv1 H H' N s) s := by
  have hneg : HasDerivAt (fun x => -H x / N) (-(H' s / N)) s := by
    have := (h1.neg).div_const N
    convert this using 1
    ring
  have hexp := hneg.exp
  convert hexp using 1
  unfold boltzmannDensityDeriv1 boltzmannDensity
  ring

theorem boltzmannDensityDeriv1_hasDerivAt {H H' H'' : ℝ → ℝ} {N s : ℝ}
    (h1 : HasDerivAt H (H' s) s) (h2 : HasDerivAt H' (H'' s) s) :
    HasDerivAt (boltzmannDensityDeriv1 H H' N) (boltzmannDensityDeriv2 H H' H'' N s) s := by
  have hu := boltzmannDensity_hasDerivAt (N := N) h1
  have hf : HasDerivAt (fun x => -(H' x / N)) (-(H'' s / N)) s := (h2.div_const N).neg
  have hmul := hf.mul hu
  convert hmul using 1
  unfold boltzmannDensityDeriv2 boltzmannDensityDeriv1
  ring

/-- **Synthetic `TCD(K, N)` Entropic–Raychaudhuri Equivalence (`tcd_entropic_convexity_iff_raychaudhuri_concavity`):**
Via Mathlib `HasDerivAt`, `u(s) = exp (-H(s)/N)` has first and second derivatives `u'`, `u''`,
and `H''(s) ≥ K * τ^2 + (H'(s))^2 / N ↔ u''(s) ≤ -(K / N) * τ^2 * u(s)`. -/
theorem tcd_entropic_convexity_iff_raychaudhuri_concavity
    {H H' H'' : ℝ → ℝ} {K N τ s : ℝ} (hN : 0 < N)
    (h1 : HasDerivAt H (H' s) s) (h2 : HasDerivAt H' (H'' s) s) :
    HasDerivAt (boltzmannDensity H N) (boltzmannDensityDeriv1 H H' N s) s ∧
      HasDerivAt (boltzmannDensityDeriv1 H H' N) (boltzmannDensityDeriv2 H H' H'' N s) s ∧
      (H'' s ≥ K * τ ^ 2 + (H' s) ^ 2 / N ↔
        boltzmannDensityDeriv2 H H' H'' N s ≤ -(K / N) * τ ^ 2 * boltzmannDensity H N s) := by
  refine ⟨boltzmannDensity_hasDerivAt (N := N) h1,
    boltzmannDensityDeriv1_hasDerivAt (N := N) h1 h2, ?_⟩
  have hu : 0 < boltzmannDensity H N s := boltzmannDensity_pos H N s
  unfold boltzmannDensityDeriv2
  have hdiv : -(H'' s / N) + (H' s) ^ 2 / N ^ 2 ≤ -(K / N) * τ ^ 2 ↔
      K * τ ^ 2 + (H' s) ^ 2 / N ≤ H'' s := by
    have hlhs : N * (-(H'' s / N) + (H' s) ^ 2 / N ^ 2) = -H'' s + (H' s) ^ 2 / N := by
      field_simp [hN.ne']
    have hrhs : N * (-(K / N) * τ ^ 2) = -(K * τ ^ 2) := by
      field_simp [hN.ne']
    have hlhs' : (-H'' s + (H' s) ^ 2 / N) / N = -(H'' s / N) + (H' s) ^ 2 / N ^ 2 := by
      field_simp [hN.ne']
    have hrhs' : -(K * τ ^ 2) / N = -(K / N) * τ ^ 2 := by
      field_simp [hN.ne']
    constructor
    · intro h
      have hmul := mul_le_mul_of_nonneg_left h hN.le
      linarith
    · intro h
      have h1' : -H'' s + (H' s) ^ 2 / N ≤ -(K * τ ^ 2) := by linarith
      have hdiv' := div_le_div_of_nonneg_right h1' hN.le
      linarith
  constructor
  · intro h
    have hmul := mul_le_mul_of_nonneg_right (hdiv.mpr h) hu.le
    linarith
  · intro h
    have hle : -(H'' s / N) + (H' s) ^ 2 / N ^ 2 ≤ -(K / N) * τ ^ 2 :=
      le_of_mul_le_mul_right h hu
    exact hdiv.mp hle

/-- **`TCD(0, N)` Implies Brunn–Minkowski Concavity (`tcd_zero_implies_brunn_minkowski_concavity`):**
When `K = 0` (`H''(s) ≥ (H'(s))^2 / N` on `(0, 1)`), `u(s) = exp (-H(s)/N)` is concave on `[0, 1]`
and satisfies `(1 - s) * u 0 + s * u 1 ≤ u s` for all `s ∈ [0, 1]`. -/
theorem tcd_zero_implies_brunn_minkowski_concavity
    {H H' H'' : ℝ → ℝ} {N : ℝ} (hN : 0 < N)
    (hCont : ContinuousOn H (Set.Icc 0 1))
    (h1 : ∀ s ∈ interior (Set.Icc (0 : ℝ) 1), HasDerivAt H (H' s) s)
    (h2 : ∀ s ∈ interior (Set.Icc (0 : ℝ) 1), HasDerivAt H' (H'' s) s)
    (hTCD0 : ∀ s ∈ interior (Set.Icc (0 : ℝ) 1), (H' s) ^ 2 / N ≤ H'' s) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (boltzmannDensity H N) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (1 - s) * boltzmannDensity H N 0 + s * boltzmannDensity H N 1 ≤
          boltzmannDensity H N s := by
  have huCont : ContinuousOn (boltzmannDensity H N) (Set.Icc 0 1) := by
    unfold boltzmannDensity
    exact Real.continuous_exp.comp_continuousOn ((hCont.neg).div_const N)
  have huConcave : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (boltzmannDensity H N) := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos
      (f' := boltzmannDensityDeriv1 H H' N) (f'' := boltzmannDensityDeriv2 H H' H'' N)
      (convex_Icc 0 1) huCont ?_ ?_ ?_
    · intro s hs
      exact (boltzmannDensity_hasDerivAt (N := N) (h1 s hs)).hasDerivWithinAt
    · intro s hs
      exact (boltzmannDensityDeriv1_hasDerivAt (N := N) (h1 s hs) (h2 s hs)).hasDerivWithinAt
    · intro s hs
      have heq := (tcd_entropic_convexity_iff_raychaudhuri_concavity (K := 0) (τ := 1) hN
        (h1 s hs) (h2 s hs)).2.2
      have h0 : 0 * (1 : ℝ) ^ 2 + (H' s) ^ 2 / N ≤ H'' s := by simpa using hTCD0 s hs
      simpa using heq.mp h0
  refine ⟨huConcave, fun s hs => ?_⟩
  have hmem0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hmem1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  have hs0 : 0 ≤ s := hs.1
  have hcomb := huConcave.2 hmem0 hmem1 h1s hs0 (by ring)
  simpa only [smul_eq_mul, mul_zero, mul_one, zero_add] using hcomb

/-- **Synthetic Bishop–Gromov Volume-Ratio Monotonicity (`tcd_bishop_gromov_volume_ratio_nonincreasing`):**
Via the Sturm–Liouville Wronskian `W(r) = u'(r) * s(r) - u(r) * s'(r)`, whenever `u(0) = s(0) = 0`,
`s > 0` on `(0, R]`, and `u'' * s ≤ u * s''` on `(0, R)`, the volume-element ratio
`(u r / s r) ^ N` (and `u r / s r`) is `AntitoneOn` on `Set.Ioc 0 R`. -/
theorem tcd_bishop_gromov_volume_ratio_nonincreasing
    {u u' u'' s s' s'' : ℝ → ℝ} {R N : ℝ} (hR : 0 < R) (hN : 0 ≤ N)
    (hu0 : u 0 = 0) (hs0 : s 0 = 0)
    (hu_nn : ∀ r ∈ Set.Ioc 0 R, 0 ≤ u r)
    (hs_pos : ∀ r ∈ Set.Ioc 0 R, 0 < s r)
    (hContU : ContinuousOn u (Set.Icc 0 R)) (hContU' : ContinuousOn u' (Set.Icc 0 R))
    (hContS : ContinuousOn s (Set.Icc 0 R)) (hContS' : ContinuousOn s' (Set.Icc 0 R))
    (hu1 : ∀ r ∈ Set.Ioo 0 R, HasDerivAt u (u' r) r)
    (hu2 : ∀ r ∈ Set.Ioo 0 R, HasDerivAt u' (u'' r) r)
    (hs1 : ∀ r ∈ Set.Ioo 0 R, HasDerivAt s (s' r) r)
    (hs2 : ∀ r ∈ Set.Ioo 0 R, HasDerivAt s' (s'' r) r)
    (hComp : ∀ r ∈ Set.Ioo 0 R, u'' r * s r ≤ u r * s'' r) :
    AntitoneOn (fun r => u r / s r) (Set.Ioc 0 R) ∧
      AntitoneOn (fun r => (u r / s r) ^ N) (Set.Ioc 0 R) := by
  let W : ℝ → ℝ := fun r => u' r * s r - u r * s' r
  have hW_cont : ContinuousOn W (Set.Icc 0 R) :=
    (hContU'.mul hContS).sub (hContU.mul hContS')
  have hW_deriv : ∀ r ∈ interior (Set.Icc 0 R),
      HasDerivWithinAt W (u'' r * s r - u r * s'' r) (interior (Set.Icc 0 R)) r := by
    intro r hr
    rw [interior_Icc] at hr
    have h1 := ((hu2 r hr).mul (hs1 r hr)).sub ((hu1 r hr).mul (hs2 r hr))
    have hEq : (u'' r * s r + u' r * s' r) - (u' r * s' r + u r * s'' r) =
        u'' r * s r - u r * s'' r := by ring
    rw [hEq] at h1
    exact h1.hasDerivWithinAt
  have hW_anti : AntitoneOn W (Set.Icc 0 R) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 R) hW_cont hW_deriv ?_
    intro r hr
    rw [interior_Icc] at hr
    exact sub_nonpos.mpr (hComp r hr)
  have hW0 : W 0 = 0 := by simp [W, hu0, hs0]
  have hW_nonpos : ∀ r ∈ Set.Ioc 0 R, W r ≤ 0 := by
    intro r hr
    have hmem : r ∈ Set.Icc 0 R := ⟨hr.1.le, hr.2⟩
    have hmem0 : (0 : ℝ) ∈ Set.Icc 0 R := ⟨le_rfl, hR.le⟩
    calc W r ≤ W 0 := hW_anti hmem0 hmem hr.1.le
      _ = 0 := hW0
  have hq_cont : ContinuousOn (fun r => u r / s r) (Set.Ioc 0 R) :=
    (hContU.mono Set.Ioc_subset_Icc_self).div (hContS.mono Set.Ioc_subset_Icc_self)
      fun r hr => (hs_pos r hr).ne'
  have hq_anti : AntitoneOn (fun r => u r / s r) (Set.Ioc 0 R) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun r => W r / (s r) ^ 2)
      (convex_Ioc 0 R) hq_cont ?_ ?_
    · intro r hr
      rw [interior_Ioc] at hr
      have hsr : s r ≠ 0 := (hs_pos r ⟨hr.1, hr.2.le⟩).ne'
      have hd := (hu1 r hr).div (hs1 r hr) hsr
      exact hd.hasDerivWithinAt
    · intro r hr
      rw [interior_Ioc] at hr
      have hW_le := hW_nonpos r ⟨hr.1, hr.2.le⟩
      have hden : 0 < (s r) ^ 2 := sq_pos_of_pos (hs_pos r ⟨hr.1, hr.2.le⟩)
      exact div_nonpos_of_nonpos_of_nonneg hW_le hden.le
  refine ⟨hq_anti, ?_⟩
  intro r₁ hr₁ r₂ hr₂ hle
  have hratio_le : u r₂ / s r₂ ≤ u r₁ / s r₁ := hq_anti hr₁ hr₂ hle
  have hratio_nn : 0 ≤ u r₂ / s r₂ := div_nonneg (hu_nn r₂ hr₂) (hs_pos r₂ hr₂).le
  exact Real.rpow_le_rpow hratio_nn hratio_le hN

/-- Flat `K = 0` specialization of Bishop–Gromov (`s(r) = r`): `u'' ≤ 0` implies
`r ↦ (u r / r) ^ N` is `AntitoneOn` on `(0, R]`. -/
theorem tcd_zero_bishop_gromov_euclidean_ratio
    {u u' u'' : ℝ → ℝ} {R N : ℝ} (hR : 0 < R) (hN : 0 ≤ N)
    (hu0 : u 0 = 0) (hu_nn : ∀ r ∈ Set.Ioc 0 R, 0 ≤ u r)
    (hContU : ContinuousOn u (Set.Icc 0 R)) (hContU' : ContinuousOn u' (Set.Icc 0 R))
    (hu1 : ∀ r ∈ Set.Ioo 0 R, HasDerivAt u (u' r) r)
    (hu2 : ∀ r ∈ Set.Ioo 0 R, HasDerivAt u' (u'' r) r)
    (hConc : ∀ r ∈ Set.Ioo 0 R, u'' r ≤ 0) :
    AntitoneOn (fun r => (u r / r) ^ N) (Set.Ioc 0 R) :=
  (tcd_bishop_gromov_volume_ratio_nonincreasing (s := id) (s' := fun _ => 1) (s'' := fun _ => 0)
    hR hN hu0 rfl hu_nn (fun _ hr => hr.1) hContU hContU' continuous_id.continuousOn
    continuous_const.continuousOn hu1 hu2 (fun r _ => hasDerivAt_id r)
    (fun r _ => hasDerivAt_const r (1 : ℝ)) (fun r hr => by
      simpa using mul_nonpos_of_nonpos_of_nonneg (hConc r hr) hr.1.le)).2

/-- **Timelike Bonnet–Myers Diameter Bound (`tcd_positive_implies_timelike_bonnet_myers_bound`):**
Under positive synthetic `TCD(K, N)` (`K > 0, N > 0`) along `[0, 1]` of duration `τ > 0`,
`τ ≤ Real.pi * Real.sqrt (N / K)` via elementary `Real.sin`–`Real.cos` Sturm comparison. -/
theorem tcd_positive_implies_timelike_bonnet_myers_bound
    {H H' H'' : ℝ → ℝ} {K N τ : ℝ} (hK : 0 < K) (hN : 0 < N)
    (h1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt H (H' s) s)
    (h2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt H' (H'' s) s)
    (hTCD : ∀ s ∈ Set.Icc (0 : ℝ) 1, H'' s ≥ K * τ ^ 2 + (H' s) ^ 2 / N) :
    τ ≤ Real.pi * Real.sqrt (N / K) := by
  by_contra hGt
  have hLt : Real.pi * Real.sqrt (N / K) < τ := lt_of_not_ge hGt
  let κ : ℝ := Real.sqrt (K / N)
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr (div_pos hK hN)
  have hκ_prod : κ * Real.sqrt (N / K) = 1 := by
    dsimp [κ]
    rw [← Real.sqrt_mul (div_pos hK hN).le]
    have h1eq : K / N * (N / K) = 1 := by field_simp [hK.ne', hN.ne']
    rw [h1eq, Real.sqrt_one]
  let ω : ℝ := κ * τ
  have hω_pi : Real.pi < ω := by
    have hmul := mul_lt_mul_of_pos_left hLt hκ_pos
    calc Real.pi = κ * (Real.pi * Real.sqrt (N / K)) := by
          rw [← mul_assoc, mul_comm κ Real.pi, mul_assoc, hκ_prod, mul_one]
      _ < κ * τ := hmul
  have hω_pos : 0 < ω := Real.pi_pos.trans hω_pi
  have hω_sq : ω ^ 2 = (K / N) * τ ^ 2 := by
    dsimp [ω, κ]
    rw [mul_pow, Real.sq_sqrt (div_pos hK hN).le]
  let b : ℝ := Real.pi / ω
  have hb_pos : 0 < b := div_pos Real.pi_pos hω_pos
  have hb_lt : b < 1 := (div_lt_one hω_pos).mpr hω_pi
  have hb_sub : Set.Icc 0 b ⊆ Set.Icc 0 1 := fun s hs => ⟨hs.1, hs.2.trans hb_lt.le⟩
  let u : ℝ → ℝ := boltzmannDensity H N
  let u' : ℝ → ℝ := boltzmannDensityDeriv1 H H' N
  let u'' : ℝ → ℝ := boltzmannDensityDeriv2 H H' H'' N
  let v : ℝ → ℝ := fun s => Real.sin (ω * s)
  let v' : ℝ → ℝ := fun s => ω * Real.cos (ω * s)
  let v'' : ℝ → ℝ := fun s => -(ω ^ 2) * Real.sin (ω * s)
  let W : ℝ → ℝ := fun s => u' s * v s - u s * v' s
  have hv1 : ∀ s : ℝ, HasDerivAt v (v' s) s := fun s => by
    have harg : HasDerivAt (fun x : ℝ => ω * x) ω s := by
      simpa using (hasDerivAt_id s).const_mul ω
    have hsin := (Real.hasDerivAt_sin (ω * s)).comp s harg
    convert hsin using 1
    dsimp [v']
    ring
  have hv2 : ∀ s : ℝ, HasDerivAt v' (v'' s) s := fun s => by
    have harg : HasDerivAt (fun x : ℝ => ω * x) ω s := by
      simpa using (hasDerivAt_id s).const_mul ω
    have hcos := ((Real.hasDerivAt_cos (ω * s)).comp s harg).const_mul ω
    convert hcos using 1
    dsimp [v'']
    ring
  have hW_deriv : ∀ s ∈ Set.Icc 0 b,
      HasDerivAt W (u'' s * v s - u s * v'' s) s := by
    intro s hs
    have hs01 := hb_sub hs
    have heq := tcd_entropic_convexity_iff_raychaudhuri_concavity (K := K) (τ := τ) hN
      (h1 s hs01) (h2 s hs01)
    have hprod := (heq.2.1.mul (hv1 s)).sub (heq.1.mul (hv2 s))
    convert hprod using 1
    ring
  have hW_cont : ContinuousOn W (Set.Icc 0 b) := fun s hs =>
    (hW_deriv s hs).continuousAt.continuousWithinAt
  have hW_anti : AntitoneOn W (Set.Icc 0 b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun s => u'' s * v s - u s * v'' s) (convex_Icc 0 b) hW_cont ?_ ?_
    · intro s hs
      exact (hW_deriv s (interior_subset hs)).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := hb_sub ⟨hs.1.le, hs.2.le⟩
      have heq := (tcd_entropic_convexity_iff_raychaudhuri_concavity (K := K) (τ := τ) hN
        (h1 s hs01) (h2 s hs01)).2.2
      have hu2_le : u'' s ≤ -(K / N) * τ ^ 2 * u s := heq.mp (hTCD s hs01)
      have hωs_nn : 0 ≤ ω * s := mul_nonneg hω_pos.le hs.1.le
      have hωs_le_pi : ω * s ≤ Real.pi := by
        have hmul := mul_le_mul_of_nonneg_left hs.2.le hω_pos.le
        have hωb : ω * b = Real.pi := mul_div_cancel₀ Real.pi hω_pos.ne'
        linarith
      have hv_nn : 0 ≤ v s := Real.sin_nonneg_of_nonneg_of_le_pi hωs_nn hωs_le_pi
      have hfactor : u'' s + (K / N) * τ ^ 2 * u s ≤ 0 := by linarith
      have hrewrite : u'' s * v s - u s * v'' s =
          (u'' s + (K / N) * τ ^ 2 * u s) * v s := by
        dsimp [v, v'']
        rw [hω_sq]
        ring
      dsimp only
      rw [hrewrite]
      exact mul_nonpos_of_nonpos_of_nonneg hfactor hv_nn
  have hW_le : W b ≤ W 0 := hW_anti ⟨le_rfl, hb_pos.le⟩ ⟨hb_pos.le, le_rfl⟩ hb_pos.le
  have hW0 : W 0 = -ω * u 0 := by
    simp [W, v, v']
    ring
  have hWb : W b = ω * u b := by
    have hωb : ω * b = Real.pi := mul_div_cancel₀ Real.pi hω_pos.ne'
    simp [W, v, v', hωb, Real.sin_pi, Real.cos_pi]
    ring
  have hu0_pos : 0 < u 0 := boltzmannDensity_pos H N 0
  have hub_pos : 0 < u b := boltzmannDensity_pos H N b
  have h0_lt : 0 < W b := by rw [hWb]; exact mul_pos hω_pos hub_pos
  have h_lt0 : W 0 < 0 := by rw [hW0]; nlinarith
  linarith

/-! ## Section 3: Alexandrov Curvature, Unified `realRadarDist` Chart Selection & Countermodels -/

/-- **Alexandrov Volume Extracts Scalar Curvature (`alexandrov_volume_extracts_scalar_curvature`):**
Given flat reference volume `V_flat τ = α * τ ^ D` (`α > 0`) and curved Alexandrov interval
volume `V τ = V_flat τ * (1 - c_D * R * τ^2 + τ^2 * eps τ)` with `c_D ≠ 0` and
`eps τ → 0` as `τ → 0⁺`, `(1 - V τ / V_flat τ) / (c_D * τ ^ 2) → R` uniquely. -/
theorem alexandrov_volume_extracts_scalar_curvature
    {V eps : ℝ → ℝ} {D : ℕ} {α c_D R : ℝ} (hα : 0 < α) (hcD : c_D ≠ 0)
    (hEps : Tendsto eps (𝓝[>] 0) (𝓝 0))
    (hExp : ∀ τ : ℝ, 0 < τ →
      V τ = (α * τ ^ D) * (1 - c_D * R * τ ^ 2 + τ ^ 2 * eps τ)) :
    Tendsto (fun τ : ℝ => (1 - V τ / (α * τ ^ D)) / (c_D * τ ^ 2)) (𝓝[>] 0) (𝓝 R) ∧
      ∀ R' : ℝ,
        Tendsto (fun τ : ℝ => (1 - V τ / (α * τ ^ D)) / (c_D * τ ^ 2)) (𝓝[>] 0) (𝓝 R') →
          R = R' := by
  have htend :
      Tendsto (fun τ : ℝ => (1 - V τ / (α * τ ^ D)) / (c_D * τ ^ 2)) (𝓝[>] 0) (𝓝 R) := by
    have hSub : Tendsto (fun τ : ℝ => R - eps τ / c_D) (𝓝[>] 0) (𝓝 R) := by
      simpa using tendsto_const_nhds.sub (hEps.div_const c_D)
    refine hSub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτ_pos : 0 < τ := hτ
    have hV_flat : α * τ ^ D ≠ 0 := (mul_pos hα (pow_pos hτ_pos D)).ne'
    rw [hExp τ hτ_pos]
    field_simp [hV_flat, hcD, hτ_pos.ne']
    ring
  refine ⟨htend, fun R' htend' => tendsto_nhds_unique htend htend'⟩

set_option genSizeOfSpec false in
/-- Hypothesis bundle for conditional Lorentzian Cheeger–Colding local chart extraction directly
atop `ConnectedLorentzianTimeSpace` (using unified Sormani–Vega `realRadarDist` over
`CausalZigzag` on `LorentzianLengthSpace`). -/
structure TCDWithTangentConeUniqueness (X : Type*) (D : ℕ) where
  conn : ConnectedLorentzianTimeSpace X
  minkDist : (Fin D → ℝ) → (Fin D → ℝ) → ℝ
  vol : ℝ → ℝ
  c_low : ℝ
  c_low_pos : 0 < c_low
  noncollapsing : ∀ τ : ℝ, 0 < τ → c_low * τ ^ D ≤ vol τ
  tangentConeUnique : ∀ ε : ℝ, 0 < ε →
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
      ∃ chart : X → (Fin D → ℝ),
        ∀ x y : X,
          (1 - ε) * realRadarDist conn.space conn.timeFn x y ≤ minkDist (chart x) (chart y) ∧
            minkDist (chart x) (chart y) ≤ (1 + ε) * realRadarDist conn.space conn.timeFn x y

/-- **Conditional Local Manifold Chart Extraction (`tcd_plus_tangent_cone_uniqueness_gives_local_chart`):**
Under `TCD` non-collapsing plus Minkowski tangent-cone uniqueness on `ConnectedLorentzianTimeSpace`,
every tolerance `ε > 0` admits a scale `r₀ > 0` and a `(1 ± ε)` bi-Lipschitz local metric chart
for `realRadarDist` onto `Fin D → ℝ`. -/
theorem tcd_plus_tangent_cone_uniqueness_gives_local_chart {X : Type*} {D : ℕ}
    (T : TCDWithTangentConeUniqueness X D) {ε : ℝ} (hε : 0 < ε) :
    0 < T.c_low ∧
      ∃ r₀ : ℝ, 0 < r₀ ∧
        ∃ chart : X → (Fin D → ℝ),
          ∀ x y : X,
            (1 - ε) * realRadarDist T.conn.space T.conn.timeFn x y ≤
                T.minkDist (chart x) (chart y) ∧
              T.minkDist (chart x) (chart y) ≤
                (1 + ε) * realRadarDist T.conn.space T.conn.timeFn x y := by
  obtain ⟨r₀, hr₀, hchart⟩ := T.tangentConeUnique ε hε
  obtain ⟨chart, hbilip⟩ := hchart (r₀ / 2) (half_pos hr₀) (half_lt_self hr₀)
  exact ⟨T.c_low_pos, r₀, hr₀, chart, hbilip⟩

/-- **Countermodel 1 (`conical_singularity_breaks_smooth_manifold_chart`):**
A 2D conical singularity with deficit factor `α ≠ 1` (`0 < α`) satisfies non-collapsing while its
rescaled volume ratio converges to `α ≠ 1`, breaking unit Minkowski tangent normalization. -/
theorem conical_singularity_breaks_smooth_manifold_chart
    {α c_flat : ℝ} (hα_pos : 0 < α) (hα_ne : α ≠ 1) (hc : 0 < c_flat) :
    let V_cone : ℝ → ℝ := fun τ => α * c_flat * τ ^ 2
    (∀ τ : ℝ, 0 < τ → 0 < V_cone τ) ∧
      Tendsto (fun τ : ℝ => V_cone τ / (c_flat * τ ^ 2)) (𝓝[>] 0) (𝓝 α) ∧
      ¬ Tendsto (fun τ : ℝ => V_cone τ / (c_flat * τ ^ 2)) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
  intro V_cone
  have hpos : ∀ τ : ℝ, 0 < τ → 0 < V_cone τ := fun τ hτ => by
    dsimp [V_cone]
    positivity
  have htend : Tendsto (fun τ : ℝ => V_cone τ / (c_flat * τ ^ 2)) (𝓝[>] 0) (𝓝 α) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτ_pos : 0 < τ := hτ
    dsimp [V_cone]
    field_simp [hc.ne', hτ_pos.ne']
  refine ⟨hpos, htend, fun h1 => hα_ne (tendsto_nhds_unique htend h1)⟩

/-- **Countermodel 2 (`sub_ballistic_fractal_breaks_tangent_smoothness`):**
Directly joins `ScaleRenormalization.ContinuousTimeScaling.fbm_sub_ballistic_breaks_smoothness_wall`:
for `H < 1`, `h^{2H} / h^2 → +∞` as `h → 0⁺`. -/
theorem sub_ballistic_fractal_breaks_tangent_smoothness {H : ℝ} (hH1 : H < 1) :
    Tendsto (fun h : ℝ => h ^ (2 * H) / h ^ 2) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
  ScaleRenormalization.ContinuousTimeScaling.fbm_sub_ballistic_breaks_smoothness_wall hH1

set_option genSizeOfSpec false in
/-- Descriptive synthetic `TCD(K, N)` configuration pairing `K, N, τ` with Bonnet–Myers bounds
without fixing tangent regularity. -/
structure SyntheticTCDData where
  K : ℝ
  N : ℝ
  τ : ℝ
  N_pos : 0 < N
  τ_pos : 0 < τ

/-- Descriptive predicate asserting a `SyntheticTCDData` obeys `TCD(K, N)` diameter bounds when
`K > 0`, independent of whether a smooth manifold chart exists (`hasSmoothChart : Bool`). -/
def SyntheticTCDHolds (d : SyntheticTCDData) (_hasSmoothChart : Bool) : Prop :=
  0 < d.K → d.τ ≤ Real.pi * Real.sqrt (d.N / d.K)

theorem syntheticTCDHolds_paramIndep : Becoming.Kernel.Modal.ParamIndep SyntheticTCDHolds :=
  fun _ _ _ h => h

/-- **Countermodel 3 / Open Boundary (`unconditional_lorentzian_cheeger_colding_open_boundary`):**
Via `Becoming.Kernel.Modal.ParamIndep`, synthetic `TCD(K, N)` laws alone are parameter-independent
of smooth-chart regularity (`hasSmoothChart : Bool`), never unconditionally entailing charts. -/
theorem unconditional_lorentzian_cheeger_colding_open_boundary :
    Becoming.Kernel.Modal.ParamIndep SyntheticTCDHolds ∧
      ¬ (∀ d b, SyntheticTCDHolds d b → b = true) := by
  let d0 : SyntheticTCDData := ⟨1, 4, 1, by norm_num, by norm_num⟩
  have hHolds : SyntheticTCDHolds d0 true := by
    intro _
    have hsqrt : Real.sqrt ((4 : ℝ) / 1) = 2 := by norm_num
    rw [hsqrt]
    linarith [Real.two_le_pi]
  refine ⟨syntheticTCDHolds_paramIndep, ?_⟩
  exact syntheticTCDHolds_paramIndep.cannot_entail hHolds (v₀ := false) (by decide)

/-! ## Section 4: Weyl Degrees of Freedom, Keplerian Stability & `D = 3 + 1` Uniqueness -/

/-- Number of independent algebraic components of the Weyl curvature tensor in `D` spacetime
dimensions: `D * (D + 1) * (D + 2) * (D - 3) / 12` (valid for `D ≥ 3`; `0` for `D < 3`). -/
def weylComponents (D : ℕ) : ℕ :=
  D * (D + 1) * (D + 2) * (D - 3) / 12

theorem twelve_dvd_weyl_numerator (D : ℕ) :
    12 ∣ D * (D + 1) * (D + 2) * (D - 3) := by
  by_cases hD : D < 3
  · have hsub : D - 3 = 0 := Nat.sub_eq_zero_of_le (by omega)
    simp [hsub]
  · rw [Nat.dvd_iff_mod_eq_zero]
    have hD3 : 3 ≤ D := by omega
    have hmod_sub : (D - 3) % 12 = (D % 12 + 9) % 12 := by
      have h1 : D - 3 + 12 = D + 9 := by omega
      rw [← Nat.add_mod_right (D - 3) 12, h1, Nat.add_mod]
    have h1 : (D + 1) % 12 = (D % 12 + 1) % 12 := by
      rw [Nat.add_mod]
    have h2 : (D + 2) % 12 = (D % 12 + 2) % 12 := by
      rw [Nat.add_mod]
    rw [Nat.mul_mod, Nat.mul_mod (D * (D + 1)) (D + 2), Nat.mul_mod D (D + 1),
      h1, h2, hmod_sub]
    have hfin : ∀ r : Fin 12,
        (((r.val * ((r.val + 1) % 12)) % 12 * ((r.val + 2) % 12)) % 12 *
          ((r.val + 9) % 12)) % 12 = 0 := by
      decide
    exact hfin ⟨D % 12, Nat.mod_lt D (by decide)⟩

theorem weylComponents_three_eq_zero : weylComponents 3 = 0 := by
  decide

theorem weylComponents_four_eq_ten : weylComponents 4 = 10 := by
  decide

theorem weylComponents_pos_iff_ge_four (D : ℕ) :
    0 < weylComponents D ↔ 4 ≤ D := by
  constructor
  · intro hpos
    by_contra hlt
    have hle3 : D ≤ 3 := by omega
    have hsub : D - 3 = 0 := Nat.sub_eq_zero_of_le hle3
    simp [weylComponents, hsub] at hpos
  · intro hge4
    have hnum : 120 ≤ D * (D + 1) * (D + 2) * (D - 3) := by
      have h1 : 4 ≤ D := hge4
      have h2 : 5 ≤ D + 1 := by omega
      have h3 : 6 ≤ D + 2 := by omega
      have h4 : 1 ≤ D - 3 := by omega
      calc 120 = 4 * 5 * 6 * 1 := by norm_num
        _ ≤ D * (D + 1) * (D + 2) * (D - 3) := by gcongr
    unfold weylComponents
    omega

/-- Radial effective potential in `d` spatial dimensions:
`V_eff(r) = L^2 / (2 * r^2) - k / r^(d - 2)`. -/
def effPot (d : ℕ) (L k r : ℝ) : ℝ :=
  L ^ 2 / (2 * r ^ 2) - k / r ^ (d - 2)

/-- First radial derivative of `effPot d L k`. -/
def effPotDeriv1 (d : ℕ) (L k r : ℝ) : ℝ :=
  -(L ^ 2 / r ^ 3) + ((d - 2 : ℕ) : ℝ) * k / r ^ (d - 1)

/-- Second radial derivative of `effPot d L k`. -/
def effPotDeriv2 (d : ℕ) (L k r : ℝ) : ℝ :=
  3 * L ^ 2 / r ^ 4 - ((d - 2 : ℕ) : ℝ) * ((d - 1 : ℕ) : ℝ) * k / r ^ d

theorem hasDerivAt_inv_pow_nat (m : ℕ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ => 1 / x ^ m) (-((m : ℝ) / r ^ (m + 1))) r := by
  rcases m with _ | m
  · simp only [pow_zero, div_one, Nat.cast_zero, zero_div, neg_zero]
    exact hasDerivAt_const r (1 : ℝ)
  · have hpow := hasDerivAt_pow (m + 1) r
    have hinv := hpow.inv (pow_ne_zero (m + 1) hr)
    convert hinv using 1
    · ext x
      simp [one_div]
    · have hpow_eq : (r ^ (m + 1)) ^ 2 = r ^ m * r ^ (m + 1 + 1) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      simp only [Nat.add_sub_cancel]
      field_simp [hr, pow_ne_zero (m + 1) hr]
      rw [hpow_eq]
      ring

/-- **First Derivative of Effective Potential (`effective_potential_first_deriv`):**
Proved via Mathlib `HasDerivAt` for every spatial dimension `d : ℕ` and `r ≠ 0`. -/
theorem effective_potential_first_deriv (d : ℕ) (L k : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (effPot d L k) (effPotDeriv1 d L k r) r := by
  have hterm1 : HasDerivAt (fun x : ℝ => L ^ 2 / (2 * x ^ 2)) (-(L ^ 2 / r ^ 3)) r := by
    have h := (hasDerivAt_inv_pow_nat 2 hr).const_mul (L ^ 2 / 2)
    convert h using 1
    · ext x
      ring
    · ring
  have hterm2 : HasDerivAt (fun x : ℝ => k / x ^ (d - 2))
      (-(((d - 2 : ℕ) : ℝ) * k / r ^ (d - 1))) r := by
    by_cases hd : d ≤ 2
    · have hsub : d - 2 = 0 := Nat.sub_eq_zero_of_le hd
      simp only [hsub, pow_zero, div_one, Nat.cast_zero, zero_mul, zero_div, neg_zero]
      exact hasDerivAt_const r k
    · have hd3 : 3 ≤ d := by omega
      have hpow_idx : d - 2 + 1 = d - 1 := by omega
      have h := (hasDerivAt_inv_pow_nat (d - 2) hr).const_mul k
      convert h using 1
      · ext x
        ring
      · rw [hpow_idx]
        ring
  have hsub := hterm1.sub hterm2
  convert hsub using 1
  unfold effPotDeriv1
  ring

/-- **Second Derivative of Effective Potential (`effective_potential_second_deriv`):**
Proved via Mathlib `HasDerivAt` for every spatial dimension `d : ℕ` and `r ≠ 0`. -/
theorem effective_potential_second_deriv (d : ℕ) (L k : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (effPotDeriv1 d L k) (effPotDeriv2 d L k r) r := by
  have hterm1 : HasDerivAt (fun x : ℝ => -(L ^ 2 / x ^ 3)) (3 * L ^ 2 / r ^ 4) r := by
    have h := (hasDerivAt_inv_pow_nat 3 hr).const_mul (-(L ^ 2))
    convert h using 1
    · ext x
      ring
    · ring
  have hterm2 : HasDerivAt (fun x : ℝ => ((d - 2 : ℕ) : ℝ) * k / x ^ (d - 1))
      (-(((d - 2 : ℕ) : ℝ) * ((d - 1 : ℕ) : ℝ) * k / r ^ d)) r := by
    by_cases hd : d ≤ 2
    · have hsub : d - 2 = 0 := Nat.sub_eq_zero_of_le hd
      simp only [hsub, Nat.cast_zero, zero_mul, zero_div, neg_zero]
      exact hasDerivAt_const r (0 : ℝ)
    · have hd3 : 3 ≤ d := by omega
      have hpow_idx : d - 1 + 1 = d := by omega
      have h := (hasDerivAt_inv_pow_nat (d - 1) hr).const_mul (((d - 2 : ℕ) : ℝ) * k)
      convert h using 1
      · ext x
        ring
      · rw [hpow_idx]
        ring
  have hadd := hterm1.add hterm2
  convert hadd using 1

/-- **Second Derivative at Circular Equilibrium Orbit (`effective_potential_second_deriv_at_orbit`):**
At any circular orbit radius `r₀` satisfying `effPotDeriv1 d L k r₀ = 0` (`d ≥ 2`),
`effPotDeriv2 d L k r₀ = ((4 - (d : ℝ)) * ((d : ℝ) - 2) * k) / r₀ ^ d`. -/
theorem effective_potential_second_deriv_at_orbit
    {d : ℕ} (hd : 2 ≤ d) {L k r₀ : ℝ}
    (horbit : effPotDeriv1 d L k r₀ = 0) :
    effPotDeriv2 d L k r₀ = ((4 - (d : ℝ)) * ((d : ℝ) - 2) * k) / r₀ ^ d := by
  have hL2 : L ^ 2 / r₀ ^ 3 = ((d - 2 : ℕ) : ℝ) * k / r₀ ^ (d - 1) := by
    unfold effPotDeriv1 at horbit
    linarith
  have hd1 : d - 1 + 1 = d := by omega
  have hL2_r4 : L ^ 2 / r₀ ^ 4 = ((d - 2 : ℕ) : ℝ) * k / r₀ ^ d := by
    calc L ^ 2 / r₀ ^ 4 = (L ^ 2 / r₀ ^ 3) / r₀ := by
          rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ]
          ring
      _ = (((d - 2 : ℕ) : ℝ) * k / r₀ ^ (d - 1)) / r₀ := by rw [hL2]
      _ = ((d - 2 : ℕ) : ℝ) * k / (r₀ ^ (d - 1) * r₀) := by ring
      _ = ((d - 2 : ℕ) : ℝ) * k / r₀ ^ d := by rw [← pow_succ, hd1]
  have hd_sub1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    have h1 : 1 ≤ d := by omega
    rw [Nat.cast_sub h1, Nat.cast_one]
  have hd_sub2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
    rw [Nat.cast_sub hd, Nat.cast_two]
  unfold effPotDeriv2
  rw [show 3 * L ^ 2 / r₀ ^ 4 = 3 * (L ^ 2 / r₀ ^ 4) by ring, hL2_r4, hd_sub1, hd_sub2]
  ring

/-- **Spatial Dimension `d = 3` Equivalence & Instability Witnesses (`stable_bound_orbit_iff_spatial_dim_three`):**
For `d ≥ 3` (`k > 0, r₀ > 0`) at a circular equilibrium `effPotDeriv1 d L k r₀ = 0`, strict orbital
stability `0 < effPotDeriv2 d L k r₀` holds iff `d = 3`, while `d = 4` has zero curvature and
`d ≥ 5` has strictly negative curvature. -/
theorem stable_bound_orbit_iff_spatial_dim_three
    {d : ℕ} (hd : 3 ≤ d) {L k r₀ : ℝ} (hk : 0 < k) (hr₀ : 0 < r₀)
    (horbit : effPotDeriv1 d L k r₀ = 0) :
    (0 < effPotDeriv2 d L k r₀ ↔ d = 3) ∧
      (d = 4 → effPotDeriv2 d L k r₀ = 0) ∧
      (5 ≤ d → effPotDeriv2 d L k r₀ < 0) := by
  have hd2 : 2 ≤ d := by omega
  have heq := effective_potential_second_deriv_at_orbit hd2 horbit
  have hrpow : 0 < r₀ ^ d := pow_pos hr₀ d
  have hd2_pos : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hdk_pos : 0 < ((d : ℝ) - 2) * k := mul_pos hd2_pos hk
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hpos
      rw [heq, div_pos_iff_of_pos_right hrpow] at hpos
      have hmul : 0 < 4 - (d : ℝ) := by
        rw [mul_assoc] at hpos
        by_contra hle
        have hle0 : 4 - (d : ℝ) ≤ 0 := le_of_not_gt hle
        have := mul_nonpos_of_nonpos_of_nonneg hle0 hdk_pos.le
        linarith
      have hd_lt4 : d < 4 := by
        by_contra hge
        have : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 4 ≤ d)
        linarith
      omega
    · intro hd3
      subst hd3
      rw [heq]
      positivity
  · intro hd4
    subst hd4
    rw [heq]
    norm_num
  · intro hd5
    rw [heq]
    have hd_gt4 : (4 : ℝ) - (d : ℝ) < 0 := by
      have : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd5
      linarith
    have hnum_neg : (4 - (d : ℝ)) * ((d : ℝ) - 2) * k < 0 := by
      rw [mul_assoc]
      exact mul_neg_of_neg_of_pos hd_gt4 hdk_pos
    exact div_neg_of_neg_of_pos hnum_neg hrpow

/-- **Exact `D = 3 + 1` Viability Selection (`spacetime_4d_unique_viable_gravity_dimension`):**
Among all spacetime dimensions `D = d + 1`, `D = 4` (`d = 3`) is the unique dimension
simultaneously supporting propagating Weyl curvature and a strictly stable circular orbit,
witnessed explicitly at `(d, L, k, r₀) = (3, 1, 1, 1)`. -/
theorem spacetime_4d_unique_viable_gravity_dimension :
    (∀ (d : ℕ) (L k r₀ : ℝ), 0 < k → 0 < r₀ → effPotDeriv1 d L k r₀ = 0 →
      (0 < weylComponents (d + 1) ∧ 0 < effPotDeriv2 d L k r₀ ↔ d + 1 = 4)) ∧
      (weylComponents (3 + 1) = 10 ∧ effPotDeriv1 3 1 1 1 = 0 ∧ 0 < effPotDeriv2 3 1 1 1) := by
  refine ⟨?_, ?_⟩
  · intro d L k r₀ hk hr₀ horbit
    constructor
    · rintro ⟨hweyl, hpot⟩
      have hge4 : 4 ≤ d + 1 := (weylComponents_pos_iff_ge_four (d + 1)).mp hweyl
      have hd3 : 3 ≤ d := by omega
      have hstab := (stable_bound_orbit_iff_spatial_dim_three hd3 hk hr₀ horbit).1.mp hpot
      omega
    · intro h4
      have hd3 : d = 3 := by omega
      subst hd3
      refine ⟨?_, ?_⟩
      · rw [weylComponents_four_eq_ten]
        decide
      · exact (stable_bound_orbit_iff_spatial_dim_three (le_refl 3) hk hr₀ horbit).1.mpr rfl
  · refine ⟨weylComponents_four_eq_ten, ?_, ?_⟩
    · norm_num [effPotDeriv1]
    · norm_num [effPotDeriv2]

set_option genSizeOfSpec false in
/-- Descriptive viability data for dimension `D = d + 1` with circular orbit parameters `(L, k, r₀)`. -/
structure GravityDimensionData where
  d : ℕ
  L : ℝ
  k : ℝ
  r₀ : ℝ
  k_pos : 0 < k
  r₀_pos : 0 < r₀

/-- Descriptive conditional viability law independent of any external normative mandate parameter. -/
def GravityDimConditionalLaw (g : GravityDimensionData) (_normativeMandate : Bool) : Prop :=
  effPotDeriv1 g.d g.L g.k g.r₀ = 0 →
    (0 < weylComponents (g.d + 1) ∧ 0 < effPotDeriv2 g.d g.L g.k g.r₀ ↔ g.d + 1 = 4)

theorem gravityDimConditionalLaw_paramIndep :
    Becoming.Kernel.Modal.ParamIndep GravityDimConditionalLaw :=
  fun _ _ _ h => h

/-- **Conditional Dimension Selection Boundary (`dimension_selection_conditional_not_absolute`):**
Via `Becoming.Kernel.Modal.ParamIndep`, the `D = 3 + 1` mathematical selection theorem never
unconditionally entails any normative mandate. -/
theorem dimension_selection_conditional_not_absolute :
    Becoming.Kernel.Modal.ParamIndep GravityDimConditionalLaw ∧
      ¬ (∀ g b, GravityDimConditionalLaw g b → b = true) := by
  let g0 : GravityDimensionData := ⟨3, 1, 1, 1, one_pos, one_pos⟩
  have hHolds : GravityDimConditionalLaw g0 true := fun horbit =>
    (spacetime_4d_unique_viable_gravity_dimension.1 3 1 1 1 one_pos one_pos horbit)
  refine ⟨gravityDimConditionalLaw_paramIndep, ?_⟩
  exact gravityDimConditionalLaw_paramIndep.cannot_entail hHolds (v₀ := false) (by decide)

end

end LorentzianSpacetimeGravity
