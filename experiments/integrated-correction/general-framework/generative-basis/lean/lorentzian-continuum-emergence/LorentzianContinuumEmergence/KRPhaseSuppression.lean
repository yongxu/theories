import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import InevitableLaws.HorizonThermodynamicsAndGravity

/-!
# Stage 1 Analytic: Loomis–Carlip Kleitman–Rothschild Phase Suppression (`KRPhaseSuppression`)

Models the partition-function competition between three-layer Kleitman–Rothschild (KR)
pancake posets (combinatorial entropy `(log 2 / 4) * n^2 + C_kr * n^(3/2)` and quadratic
action `β * c_act * n^2`) and manifold-like causal sets (sub-quadratic entropy `C_m * n * log n`
and linear action `β * c_m0 * n`), proving the exact Loomis–Carlip phase transition across
`β_c = (Real.log 2) / (4 * c_act)`:

1. `kr_exponential_suppression_above_critical_beta`: for `β > (Real.log 2) / (4 * c_act)`,
   there exist `γ > 0` and `N₀ : ℕ` such that for all `n ≥ N₀`, the KR-to-manifold
   partition ratio is bounded above by `Real.exp (-γ * (n : ℝ) ^ 2)` and tends to `0`
   along `Filter.atTop`.
2. `kr_dominates_below_critical_beta`: for `0 ≤ β < (Real.log 2) / (4 * c_act)`, there
   exist `γ > 0` and `N₀ : ℕ` such that the KR-to-manifold partition ratio grows at least
   as `Real.exp (γ * (n : ℝ) ^ 2)` and diverges to `Filter.atTop`.
3. `kr_suppressed_with_horizon_area_law`: bridges the `β > β_c` manifold-dominated regime
   to `InevitableLaws.horizon_area_law_scales_below_volume`, showing KR bulk link overload is
   exponentially suppressed while surviving continuum cuts obey sub-volumetric area entropy.

Scope & Limitations (`Not proved`): proves asymptotic exponential dominance/suppression for
the effective two-sector partition ratio; does not construct the full finite-size `n`-element
causal-set path integral or establish 4D non-perturbative continuum measure existence.
-/

namespace LorentzianContinuumEmergence

open Filter Topology Real

noncomputable section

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

end

end LorentzianContinuumEmergence
