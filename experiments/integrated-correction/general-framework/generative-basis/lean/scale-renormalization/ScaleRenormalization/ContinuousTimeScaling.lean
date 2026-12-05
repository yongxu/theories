import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.Rat
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic
import ScaleRenormalization.RenormalizationCore
import ScaleRenormalization.PhaseTransitionAndRG
import ScaleRenormalization.BilateralTower

/-!
# ScaleRenormalization — L2 Continuous-Time Scaling, Power-Law Uniqueness & Smoothness Walls (`ScaleRenormalization.ContinuousTimeScaling`)

Mathlib-backed `L2` module (axioms `⊆ {Classical.choice, Quot.sound, propext}`, zero
`UniversalKernel` imports) completing the continuous-time boundary of time-scale self-similarity:
1. **Continuous Semigroup ↔ Bilateral Dyadic Tower (`ContSemigroup`, `dyadicTime`,
   `dyadic_nonneg_dense`, `contSemigroup_viability_iff_dyadic`):**
   Every continuous-time semigroup on a closed guard `K` stays viable for all `t ∈ [0, ∞)`
   **if and only if** it stays viable on every level of the bilateral dyadic reading tower.
2. **Power-Law Uniqueness on `ℝ_{>0}^×` (`continuous_additive_eq_linear`,
   `continuous_scaling_factor_unique_power_law`, `self_similar_observable_forced_power_law`):**
   By Cauchy's multiplicative functional equation, any positive continuous scale-covariance factor
   `a(λ * μ) = a(λ) * a(μ)` uniquely forces a power law `a(λ) = λ ^ H` for a unique `H : ℝ`.
3. **Continuous Grönwall Drift ↔ Discrete RG Trichotomy (`cont_gronwall_samples_as_rgPerturbFlow`,
   `cont_gronwall_to_discrete_rg_isomorphism`):**
   Directly bridges `OperationalSpace.ContinuousDissipative.storage_le_gronwallBound` and
   `PhaseTransitionAndRG.rgPerturbFlow` under arbitrary positive sampling step `h > 0`, matching
   `K < 0 ↔ e^{Kh} < 1`, `K = 0 ↔ e^{Kh} = 1`, `K > 0 ↔ 1 < e^{Kh}`.
4. **Fractional Brownian Covariance Kernel & Smoothness-Breaking Wall (`fbmCov`,
   `fbmCov_scale_self_similar`, `fbmCov_hurst_half_brownian`, `fbmCov_hurst_regime_sign`,
   `fbm_sub_ballistic_breaks_smoothness_wall`):**
   Proves exact `2H`-homogeneity across `λ > 0`, isolates `H = 1/2` as the unique independent-
   increment boundary, and proves that every sub-ballistic scaling exponent `0 < H < 1` forces
   mean-square difference quotients `h^{2H} / h^2 → +∞` as `h → 0⁺`, breaking classical smoothness.
5. **Continuous Finite-Horizon Cutoff Wall (`continuous_finite_horizon_cutoff_wall`):**
   Matching `t ^ H` on any finite continuous prefix `(0, T]` never certifies eternal power-law
   scaling on `(0, ∞)`.

Scope & Limitations: proves exact second-moment covariance scaling and continuous semigroup
bridges over Mathlib `ℝ`, without constructing full pathwise stochastic integrals or SPDEs
(Rule 2 empirical identification of `H` and `K` on real systems remains outside the proof).
-/

namespace ScaleRenormalization.ContinuousTimeScaling

open Filter Topology Real
open ScaleRenormalization.PhaseTransitionAndRG
open ScaleRenormalization.BilateralTower

universe u

/-! ## 1. Continuous Semigroups & Dyadic Tower Equivalence -/

/-- A continuous-time deterministic evolution semigroup `{T_t}_{t ≥ 0}` on state space `X`. -/
structure ContSemigroup (X : Type u) where
  flow : ℝ → X → X
  flow_zero : ∀ x, flow 0 x = x
  flow_add : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → ∀ x, flow (s + t) x = flow t (flow s x)

/-- Bilateral dyadic time grid `k * 2 ^ (-n)` indexed by scale `n : ℤ` and discrete step `k : ℕ`. -/
noncomputable def dyadicTime (n : ℤ) (k : ℕ) : ℝ :=
  (k : ℝ) * (2 : ℝ) ^ (-n)

theorem dyadicTime_nonneg (n : ℤ) (k : ℕ) : 0 ≤ dyadicTime n k := by
  unfold dyadicTime
  positivity

theorem dyadic_grid_refinement (n : ℤ) (k : ℕ) :
    dyadicTime n k = dyadicTime (n + 1) (2 * k) := by
  unfold dyadicTime
  have hPow : (2 : ℝ) ^ (-n) = (2 : ℝ) * (2 : ℝ) ^ (-(n + 1)) := by
    have hExp : -n = 1 + (-(n + 1)) := by ring
    rw [hExp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  push_cast
  rw [hPow]
  ring

/-- Every `t ≥ 0` is approximated from below by the dyadic sequence `⌊t * 2^n⌋ * 2^{-n}`. -/
theorem dyadic_nonneg_dense {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => dyadicTime (n : ℤ) (Nat.floor (t * (2 : ℝ) ^ n))) atTop (𝓝 t) := by
  have hEq : (fun n : ℕ => dyadicTime (n : ℤ) (Nat.floor (t * (2 : ℝ) ^ n))) =
      fun n : ℕ => (Nat.floor (t * (2 : ℝ) ^ n) : ℝ) * ((2 : ℝ)⁻¹) ^ n := by
    funext n
    unfold dyadicTime
    rw [zpow_neg, zpow_natCast, inv_pow]
  rw [hEq]
  have hLow : ∀ n : ℕ, t - ((2 : ℝ)⁻¹) ^ n ≤
      (Nat.floor (t * (2 : ℝ) ^ n) : ℝ) * ((2 : ℝ)⁻¹) ^ n := by
    intro n
    have hPowPos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hProdNonneg : 0 ≤ t * (2 : ℝ) ^ n := mul_nonneg ht hPowPos.le
    have hFloorLt : t * (2 : ℝ) ^ n - 1 < (Nat.floor (t * (2 : ℝ) ^ n) : ℝ) :=
      Nat.sub_one_lt_floor (t * (2 : ℝ) ^ n)
    have hInvPos : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ n := by positivity
    have hMul := mul_lt_mul_of_pos_right hFloorLt hInvPos
    have hSimpl : (t * (2 : ℝ) ^ n - 1) * ((2 : ℝ)⁻¹) ^ n = t - ((2 : ℝ)⁻¹) ^ n := by
      rw [sub_mul, mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow,
        mul_one, one_mul]
    linarith
  have hHigh : ∀ n : ℕ, (Nat.floor (t * (2 : ℝ) ^ n) : ℝ) * ((2 : ℝ)⁻¹) ^ n ≤ t := by
    intro n
    have hPowPos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hFloorLe : (Nat.floor (t * (2 : ℝ) ^ n) : ℝ) ≤ t * (2 : ℝ) ^ n :=
      Nat.floor_le (mul_nonneg ht hPowPos.le)
    have hInvPos : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ n := by positivity
    have hMul := mul_le_mul_of_nonneg_right hFloorLe hInvPos.le
    have hSimpl : (t * (2 : ℝ) ^ n) * ((2 : ℝ)⁻¹) ^ n = t := by
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one]
    linarith
  have hHalf : Tendsto (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hLeft : Tendsto (fun n : ℕ => t - ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds.sub hHalf
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hLeft tendsto_const_nhds hLow hHigh

/-- **Continuous-Semigroup ↔ Dyadic-Tower Viability Equivalence (`contSemigroup_viability_iff_dyadic`):**
A continuous orbit stays in a closed guard set `K` for all `t ∈ [0, ∞)` **iff** it stays in `K`
at every dyadic reading `dyadicTime n k`. -/
theorem contSemigroup_viability_iff_dyadic {X : Type u} [TopologicalSpace X]
    (T : ContSemigroup X) (x₀ : X) {K : Set X} (hClosed : IsClosed K)
    (hCont : ContinuousOn (fun t => T.flow t x₀) (Set.Ici 0)) :
    (∀ t : ℝ, 0 ≤ t → T.flow t x₀ ∈ K) ↔
    (∀ n k : ℕ, T.flow (dyadicTime (n : ℤ) k) x₀ ∈ K) := by
  constructor
  · intro hAll n k
    exact hAll (dyadicTime (n : ℤ) k) (dyadicTime_nonneg (n : ℤ) k)
  · intro hDyad t ht
    let u : ℕ → ℝ := fun n => dyadicTime (n : ℤ) (Nat.floor (t * (2 : ℝ) ^ n))
    have huTend : Tendsto u atTop (𝓝 t) := dyadic_nonneg_dense ht
    have huWithin : Tendsto u atTop (𝓝[Set.Ici 0] t) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨huTend, Eventually.of_forall fun n => dyadicTime_nonneg (n : ℤ) _⟩
    have hOrbit : Tendsto (fun n => T.flow (u n) x₀) atTop (𝓝 (T.flow t x₀)) :=
      (hCont t ht).tendsto.comp huWithin
    exact hClosed.mem_of_tendsto hOrbit (Eventually.of_forall fun n => hDyad n _)

/-! ## 2. Cauchy / Lamperti Power-Law Uniqueness on `ℝ_{>0}^×` -/

/-- Any continuous additive function `g : ℝ → ℝ` is linear: `g u = u * g 1`. -/
theorem continuous_additive_eq_linear {g : ℝ → ℝ} (hg : Continuous g)
    (hadd : ∀ u v : ℝ, g (u + v) = g u + g v) :
    ∀ u : ℝ, g u = u * g 1 := by
  have hZero : g 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    linarith
  have hNeg : ∀ x : ℝ, g (-x) = -g x := by
    intro x
    have h := hadd x (-x)
    rw [add_neg_cancel, hZero] at h
    linarith
  have hNat : ∀ n : ℕ, g (n : ℝ) = (n : ℝ) * g 1 := by
    intro n
    induction n with
    | zero => simp [hZero]
    | succ n ih =>
      push_cast
      rw [hadd, ih]
      ring
  have hInt : ∀ z : ℤ, g (z : ℝ) = (z : ℝ) * g 1 := by
    intro z
    cases z with
    | ofNat n => simpa using hNat n
    | negSucc n =>
      have hZ : ((Int.negSucc n : ℤ) : ℝ) = -((n + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hZ, hNeg, hNat (n + 1)]
      ring
  have hRat : ∀ q : ℚ, g (q : ℝ) = (q : ℝ) * g 1 := by
    intro q
    have hDenPos : (0 : ℝ) < (q.den : ℝ) := by positivity
    have hMulNat : ∀ (k : ℕ) (x : ℝ), g ((k : ℝ) * x) = (k : ℝ) * g x := by
      intro k x
      induction k with
      | zero => simp [hZero]
      | succ k ih =>
        push_cast
        rw [add_mul, one_mul, hadd, ih]
        ring
    have hDenEq : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
      rw [Rat.cast_def]
      exact mul_div_cancel₀ (q.num : ℝ) hDenPos.ne'
    have h1 := hMulNat q.den (q : ℝ)
    rw [hDenEq, hInt q.num] at h1
    have h2 : (q.den : ℝ) * g (q : ℝ) = (q.den : ℝ) * ((q : ℝ) * g 1) := by
      rw [← h1, ← mul_assoc, hDenEq]
    exact mul_left_cancel₀ hDenPos.ne' h2
  have hLinCont : Continuous (fun u : ℝ => u * g 1) := continuous_id.mul continuous_const
  exact fun u => congrFun (Rat.denseRange_cast.equalizer hg hLinCont (funext hRat)) u

/-- **Cauchy / Lamperti Power-Law Uniqueness (`continuous_scaling_factor_unique_power_law`):**
Any continuous positive scale factor `a : (0, ∞) → (0, ∞)` obeying `a(λ * μ) = a(λ) * a(μ)`
is uniquely a power law `a(λ) = λ ^ H` for a unique exponent `H : ℝ`. -/
theorem continuous_scaling_factor_unique_power_law {a : ℝ → ℝ}
    (hCont : ContinuousOn a (Set.Ioi 0))
    (hPos : ∀ {x : ℝ}, 0 < x → 0 < a x)
    (hMul : ∀ {x y : ℝ}, 0 < x → 0 < y → a (x * y) = a x * a y) :
    ∃! H : ℝ, ∀ {x : ℝ}, 0 < x → a x = x ^ H := by
  let g : ℝ → ℝ := fun u => Real.log (a (Real.exp u))
  have hgCont : Continuous g :=
    Real.continuousOn_log.comp_continuous
      (hCont.comp_continuous Real.continuous_exp (fun u => Real.exp_pos u))
      (fun u => (hPos (Real.exp_pos u)).ne')
  have hgAdd : ∀ u v : ℝ, g (u + v) = g u + g v := by
    intro u v
    unfold g
    rw [Real.exp_add, hMul (Real.exp_pos u) (Real.exp_pos v),
      Real.log_mul (hPos (Real.exp_pos u)).ne' (hPos (Real.exp_pos v)).ne']
  have hgLin := continuous_additive_eq_linear hgCont hgAdd
  refine ⟨g 1, ?_, ?_⟩
  · intro x hx
    have hxEq : Real.exp (Real.log x) = x := Real.exp_log hx
    have hLogEq : Real.log (a x) = Real.log x * g 1 := by
      have h1 := hgLin (Real.log x)
      unfold g at h1
      rw [hxEq] at h1
      exact h1
    rw [Real.rpow_def_of_pos hx]
    have hExp := congrArg Real.exp hLogEq
    rwa [Real.exp_log (hPos hx)] at hExp
  · intro H' hH'
    have hAtE : a (Real.exp 1) = (Real.exp 1) ^ H' := hH' (Real.exp_pos 1)
    have hLog := congrArg Real.log hAtE
    rw [Real.log_rpow (Real.exp_pos 1), Real.log_exp, mul_one] at hLog
    exact hLog.symm

/-- **Self-Similar Observable Power-Law Theorem (`self_similar_observable_forced_power_law`):**
Any observable `S : (0, ∞) → ℝ` with `S 1 ≠ 0` obeying `S (λ * t) = a λ * S t` for a continuous
positive scale factor `a` must satisfy `S t = t ^ H * S 1` for a unique scaling exponent `H : ℝ`. -/
theorem self_similar_observable_forced_power_law {S a : ℝ → ℝ}
    (hS1 : S 1 ≠ 0)
    (hCont : ContinuousOn a (Set.Ioi 0))
    (hPos : ∀ {x : ℝ}, 0 < x → 0 < a x)
    (hScale : ∀ {lam t : ℝ}, 0 < lam → 0 < t → S (lam * t) = a lam * S t) :
    ∃! H : ℝ, ∀ {t : ℝ}, 0 < t → S t = t ^ H * S 1 := by
  have hMul : ∀ {x y : ℝ}, 0 < x → 0 < y → a (x * y) = a x * a y := by
    intro x y hx hy
    have h1 := hScale (mul_pos hx hy) (by norm_num : (0 : ℝ) < 1)
    have h2 := hScale hx hy
    have h3 := hScale hy (by norm_num : (0 : ℝ) < 1)
    rw [mul_one] at h1 h3
    rw [h3] at h2
    have hEq : a (x * y) * S 1 = (a x * a y) * S 1 := by
      calc a (x * y) * S 1 = S (x * y) := h1.symm
      _ = a x * (a y * S 1) := h2
      _ = (a x * a y) * S 1 := (mul_assoc _ _ _).symm
    exact mul_right_cancel₀ hS1 hEq
  obtain ⟨H, hH, hUniq⟩ := continuous_scaling_factor_unique_power_law hCont hPos hMul
  refine ⟨H, ?_, ?_⟩
  · intro t ht
    have h1 := hScale ht (by norm_num : (0 : ℝ) < 1)
    rw [mul_one, hH ht] at h1
    exact h1
  · intro H' hH'
    apply hUniq
    intro x hx
    have h1 := hScale hx (by norm_num : (0 : ℝ) < 1)
    rw [mul_one, hH' hx] at h1
    exact (mul_right_cancel₀ hS1 h1).symm

/-! ## 3. Continuous Grönwall Drift ↔ Discrete RG Trichotomy Isomorphism -/

theorem gronwallBound_zero_eps (V₀ K t : ℝ) :
    gronwallBound V₀ K 0 t = V₀ * Real.exp (K * t) := by
  by_cases hK : K = 0
  · subst hK
    simp [gronwallBound]
  · simp [gronwallBound, hK]

/-- Sampling the homogeneous Grönwall upper bound `gronwallBound V₀ K 0` at `t = n * h` recovers
the exact discrete RG flow `rgPerturbFlow (Real.exp (K * h)) n V₀`. -/
theorem cont_gronwall_samples_as_rgPerturbFlow (V₀ K h : ℝ) (n : ℕ) :
    gronwallBound V₀ K 0 ((n : ℝ) * h) = rgPerturbFlow (Real.exp (K * h)) n V₀ := by
  rw [gronwallBound_zero_eps]
  unfold rgPerturbFlow
  rw [← Real.exp_nat_mul]
  have hArg : K * ((n : ℝ) * h) = (n : ℝ) * (K * h) := by ring
  rw [hArg, mul_comm V₀]

/-- **Continuous Grönwall ↔ Discrete RG Sign Isomorphism (`cont_gronwall_to_discrete_rg_isomorphism`):**
For any sampling period `h > 0`, the continuous drift sign `K ⋚ 0` corresponds iff to the discrete
RG multiplier `exp(K * h) ⋚ 1`, and subcritical continuous storage (`K < 0`) decays exponentially to
`0` along every sampled sub-grid. -/
theorem cont_gronwall_to_discrete_rg_isomorphism {K h : ℝ} (hh : 0 < h) :
    (K < 0 ↔ Real.exp (K * h) < 1) ∧
    (K = 0 ↔ Real.exp (K * h) = 1) ∧
    (0 < K ↔ 1 < Real.exp (K * h)) ∧
    (K < 0 → ∀ V₀ : ℝ, Tendsto (fun n : ℕ => gronwallBound V₀ K 0 ((n : ℝ) * h)) atTop (𝓝 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro hK
      rw [← Real.exp_zero, Real.exp_lt_exp]
      exact mul_neg_of_neg_of_pos hK hh
    · intro hExp
      rw [← Real.exp_zero, Real.exp_lt_exp] at hExp
      by_contra hGe
      have hNonneg : 0 ≤ K * h := mul_nonneg (le_of_not_gt hGe) hh.le
      linarith
  · constructor
    · intro hK
      simp [hK]
    · intro hExp
      have hMul : K * h = 0 := Real.exp_injective (by simpa [Real.exp_zero] using hExp)
      exact (mul_eq_zero.mp hMul).resolve_right hh.ne'
  · constructor
    · intro hK
      rw [← Real.exp_zero, Real.exp_lt_exp]
      exact mul_pos hK hh
    · intro hExp
      rw [← Real.exp_zero, Real.exp_lt_exp] at hExp
      by_contra hLe
      have hNonpos : K * h ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hLe) hh.le
      linarith
  · intro hK V₀
    have hExpLt : Real.exp (K * h) < 1 := by
      rw [← Real.exp_zero, Real.exp_lt_exp]
      exact mul_neg_of_neg_of_pos hK hh
    have hEq : (fun n : ℕ => gronwallBound V₀ K 0 ((n : ℝ) * h)) =
        fun n : ℕ => rgPerturbFlow (Real.exp (K * h)) n V₀ := by
      funext n
      exact cont_gronwall_samples_as_rgPerturbFlow V₀ K h n
    rw [hEq]
    exact rg_subcritical_irrelevant_tendsto_zero (Real.exp_pos _).le hExpLt V₀

/-! ## 4. Fractional Brownian Covariance Kernel `C_H` & Smoothness-Breaking Wall -/

/-- Fractional Brownian motion second-moment covariance kernel at Hurst index `H`. -/
noncomputable def fbmCov (H s t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (s ^ (2 * H) + t ^ (2 * H) - |t - s| ^ (2 * H))

/-- **Exact Continuous Time-Scale Covariance Self-Similarity (`fbmCov_scale_self_similar`):**
For every `λ > 0` and `s, t ≥ 0`, `C_H(λ s, λ t) = λ^{2H} C_H(s, t)`. -/
theorem fbmCov_scale_self_similar (H : ℝ) {lam s t : ℝ}
    (hlam : 0 < lam) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    fbmCov H (lam * s) (lam * t) = lam ^ (2 * H) * fbmCov H s t := by
  unfold fbmCov
  have hAbs : |lam * t - lam * s| = lam * |t - s| := by
    rw [← mul_sub, abs_mul, abs_of_pos hlam]
  rw [hAbs, Real.mul_rpow hlam.le hs, Real.mul_rpow hlam.le ht,
    Real.mul_rpow hlam.le (abs_nonneg _)]
  ring

theorem fbmCov_stationary_increment_variance {H : ℝ} (hH : H ≠ 0) (s t : ℝ) :
    fbmCov H t t + fbmCov H s s - 2 * fbmCov H s t = |t - s| ^ (2 * H) := by
  unfold fbmCov
  have h0 : (0 : ℝ) ^ (2 * H) = 0 := Real.zero_rpow (mul_ne_zero two_ne_zero hH)
  simp only [sub_self, abs_zero, h0]
  ring

/-- At `H = 1/2`, `fbmCov (1/2)` reduces to standard Brownian covariance `min s t` and
disjoint increments have zero covariance. -/
theorem fbmCov_hurst_half_brownian {a b c d : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    fbmCov (1 / 2) a b = a ∧
    (fbmCov (1 / 2) b d - fbmCov (1 / 2) a d - fbmCov (1 / 2) b c + fbmCov (1 / 2) a c = 0) := by
  have hEval : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → fbmCov (1 / 2) x y = x := by
    intro x y _ hxy
    unfold fbmCov
    have hExp : 2 * (1 / 2 : ℝ) = 1 := by norm_num
    rw [hExp, Real.rpow_one, Real.rpow_one, Real.rpow_one, abs_of_nonneg (sub_nonneg.mpr hxy)]
    ring
  refine ⟨hEval ha hab, ?_⟩
  rw [hEval (ha.trans hab) (hbc.trans hcd), hEval ha (hab.trans (hbc.trans hcd)),
    hEval (ha.trans hab) hbc, hEval ha (hab.trans hbc)]
  ring

/-- Unit disjoint increment covariance `(2^{2H} - 2) / 2` classifies persistence (`H > 1/2`),
independent Brownian increments (`H = 1/2`), and anti-persistence (`H < 1/2`). -/
theorem fbmCov_hurst_regime_sign {H : ℝ} (hH : 0 < H) :
    (fbmCov H 2 1 - fbmCov H 1 1 - fbmCov H 2 0 + fbmCov H 1 0 = ((2 : ℝ) ^ (2 * H) - 2) / 2) ∧
    (H < 1 / 2 → ((2 : ℝ) ^ (2 * H) - 2) / 2 < 0) ∧
    (H = 1 / 2 → ((2 : ℝ) ^ (2 * H) - 2) / 2 = 0) ∧
    (1 / 2 < H → 0 < ((2 : ℝ) ^ (2 * H) - 2) / 2) := by
  have h2H : 2 * H ≠ 0 := by linarith
  have hEq : fbmCov H 2 1 - fbmCov H 1 1 - fbmCov H 2 0 + fbmCov H 1 0 =
      ((2 : ℝ) ^ (2 * H) - 2) / 2 := by
    unfold fbmCov
    have h0 : (0 : ℝ) ^ (2 * H) = 0 := Real.zero_rpow h2H
    have h1 : |1 - (2 : ℝ)| = 1 := by norm_num
    have h2 : |0 - (2 : ℝ)| = 2 := by norm_num
    have h3 : |0 - (1 : ℝ)| = 1 := by norm_num
    rw [sub_self, abs_zero, h0, h1, h2, h3, Real.one_rpow]
    ring
  refine ⟨hEq, ?_, ?_, ?_⟩
  · intro hLt
    have hPow : (2 : ℝ) ^ (2 * H) < (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    rw [Real.rpow_one] at hPow
    linarith
  · intro hHalf
    rw [hHalf]
    norm_num
  · intro hGt
    have hPow : (2 : ℝ) ^ (1 : ℝ) < (2 : ℝ) ^ (2 * H) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    rw [Real.rpow_one] at hPow
    linarith

/-- **Sub-Ballistic Smoothness-Breaking Wall (`fbm_sub_ballistic_breaks_smoothness_wall`):**
Whenever `H < 1`, the mean-square difference quotient `h^{2H} / h^2` diverges to `+∞` as
`h → 0⁺`, proving that non-trivial continuous-time self-similarity breaks classical smoothness. -/
theorem fbm_sub_ballistic_breaks_smoothness_wall {H : ℝ} (hH1 : H < 1) :
    Tendsto (fun h : ℝ => h ^ (2 * H) / h ^ 2) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hExp : 2 * H - 2 < 0 := by linarith
  have hLim := tendsto_rpow_neg_nhdsGT_zero hExp
  refine hLim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hhPos : 0 < h := hh
  rw [← Real.rpow_natCast h 2, ← Real.rpow_sub hhPos]
  norm_num

/-! ## 5. Continuous-Time Finite-Horizon Wall -/

/-- **Continuous Finite-Horizon Cutoff Wall (`continuous_finite_horizon_cutoff_wall`):**
Agreement with a scale-covariant power law `t ^ H` (`H ≠ 0`) on any finite continuous prefix
`(0, T]` never certifies eternal power-law scaling on `(0, ∞)`. -/
theorem continuous_finite_horizon_cutoff_wall {T H : ℝ} (hT : 0 < T) (hH : H ≠ 0) :
    ∃ f : ℝ → ℝ,
      ContinuousOn f (Set.Ioi 0) ∧
      (∀ t : ℝ, 0 < t → t ≤ T → f t = t ^ H) ∧
      f (2 * T) ≠ (2 : ℝ) ^ H * f T := by
  let f : ℝ → ℝ := fun t => (min t T) ^ H
  refine ⟨f, ?_, ?_, ?_⟩
  · have hMinPos : ∀ t ∈ Set.Ioi (0 : ℝ), min t T ≠ 0 := by
      intro t ht
      exact (lt_min ht hT).ne'
    exact ContinuousOn.rpow_const
      ((continuous_id.min continuous_const).continuousOn)
      (fun t ht => Or.inl (hMinPos t ht))
  · intro t _ htT
    simp [f, min_eq_left htT]
  · have h2T : min (2 * T) T = T := min_eq_right (by linarith)
    have hTmin : min T T = T := min_self T
    simp only [f, h2T, hTmin]
    intro hEq
    have hTPos : (0 : ℝ) < T ^ H := Real.rpow_pos_of_pos hT H
    have hMul : 1 * T ^ H = (2 : ℝ) ^ H * T ^ H := by rwa [one_mul]
    have h2Eq : (1 : ℝ) = (2 : ℝ) ^ H := mul_right_cancel₀ hTPos.ne' hMul
    have hLog := congrArg Real.log h2Eq
    rw [Real.log_one, Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hLog
    have hLog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    exact hH ((mul_eq_zero.mp hLog.symm).resolve_right hLog2)

end ScaleRenormalization.ContinuousTimeScaling
