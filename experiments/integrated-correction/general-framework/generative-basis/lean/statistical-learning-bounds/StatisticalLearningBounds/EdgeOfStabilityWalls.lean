import Becoming.Kernel.Modal
import StatisticalLearningBounds.FlatnessStability
import StatisticalLearningBounds.ManifoldFlatnessDriftAndFiberWall
import StatisticalLearningBounds.EdgeOfStabilitySelfStabilization
import StatisticalLearningBounds.NonHomogeneousDiscreteEoS
import RealDynamics.FrobeniusResidual
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-!
# Edge-of-Stability Failure Walls & Modal Boundaries (`StatisticalLearningBounds.EdgeOfStabilityWalls`)

Formalizes the structural failure walls and epistemic/normative boundaries (`验 ⊭` and `独 ⊭`)
for non-homogeneous / large-step-size Edge-of-Stability (EoS) gradient descent:

1. **Wall 1 (`eos_hardening_cubic_blowup_wall`):**
   Super-quadratic hardening potential `eos_hardLoss a γ c x := (a / 2) * (x - c)^2 + (γ / 4) * (x - c)^4`
   with `a > 2 / η` and `γ > 0` exhibits strict super-exponential expansion
   `|gdStep x - c| ≥ (η * a - 1) * |x - c|` (`η * a - 1 > 1`), driving unbounded divergence for
   every `x₀ ≠ c`.
2. **Wall 2 (`eos_nonsmooth_relu_kink_wall`):**
   `eos_relu t := max (0 : ℝ) t` and the biased ReLU squared loss `L(b) = (1 / 2) * (max 0 b - 1)^2`
   are non-differentiable at the kink `0`, refuting `C²` / `C³` Hessian sharpness and cubic Taylor
   premises at activation boundaries.
3. **Wall 3 (`eos_period2_limit_cycle_traps_positive_loss_wall`):**
   (Joined once `NonHomogeneousDiscreteEoS` is imported.)
4. **Wall 4 (`eos_flatness_blind_to_uncoupled_ood_fiber_wall`,
   `eos_prefix_twin_cannot_certify_asymptotic_wall`, `eos_evaluative_non_entails`):**
   Reuses `Becoming.Kernel.Modal` (`FiberSplit`, `fiberSplit_refutes_reads_off`,
   `fiberSplit_refutes_closed_cert`, `agree_refutes_closed_cert`, `ParamIndep.cannot_entail`) to
   establish:
   - EoS-flatness + zero training loss (`![1, 0]` vs. `![1, 1]`) remain structurally blind to
     uncoupled OOD/deployment features;
   - Any finite-prefix observation `eos_prefixObs N` cannot certify asymptotic boundedness (`验 ⊭`);
   - Purely dynamical EoS stability laws (`ParamIndep`) cannot entail evaluative/normative targets (`独 ⊭`).
-/

namespace StatisticalLearningBounds.EdgeOfStabilityWalls

open Becoming.Kernel.Modal Becoming.Representation PassThrough Filter
open StatisticalLearningBounds.FlatnessStability
  StatisticalLearningBounds.ManifoldFlatnessDriftAndFiberWall
  StatisticalLearningBounds.EdgeOfStabilitySelfStabilization
  StatisticalLearningBounds.NonHomogeneousDiscreteEoS
open scoped BigOperators Topology

/-! ## Wall 1: Hardening Quartic Potential Blowup (`eos_hardening_cubic_blowup_wall`) -/

/-- Super-quadratic hardening loss `L_hard(x) = (a / 2) * (x - c)^2 + (γ / 4) * (x - c)^4`. -/
noncomputable def eos_hardLoss (a γ c x : ℝ) : ℝ :=
  (a / 2 : ℝ) * (x - c) ^ 2 + (γ / 4 : ℝ) * (x - c) ^ 4

/-- Exact derivative `L_hard'(x) = a * (x - c) + γ * (x - c)^3`. -/
noncomputable def eos_hardGrad (a γ c x : ℝ) : ℝ :=
  a * (x - c) + γ * (x - c) ^ 3

/-- Exact `HasDerivAt` certificate for `eos_hardLoss`. -/
theorem eos_hardLoss_hasDerivAt (a γ c x : ℝ) :
    HasDerivAt (eos_hardLoss a γ c) (eos_hardGrad a γ c x) x := by
  unfold eos_hardLoss eos_hardGrad
  have hSub : HasDerivAt (fun u : ℝ => u - c) 1 x := (hasDerivAt_id x).sub_const c
  convert ((hSub.pow 2).const_mul (a / 2)).add ((hSub.pow 4).const_mul (γ / 4)) using 1
  norm_num
  ring

/-- Single gradient-descent step on `eos_hardLoss` with step size `η`. -/
noncomputable def eos_hardGdStep (η a γ c x : ℝ) : ℝ :=
  x - η * eos_hardGrad a γ c x

/-- `t`-step gradient-descent iterate on `eos_hardLoss` starting from `x₀`. -/
noncomputable def eos_hardGdIter (η a γ c : ℝ) : ℕ → ℝ → ℝ
  | 0, x₀ => x₀
  | t + 1, x₀ => eos_hardGdStep η a γ c (eos_hardGdIter η a γ c t x₀)

/-- Exact centered step identity on `eos_hardLoss`:
`gdStep x - c = -((η * a - 1) + η * γ * (x - c)^2) * (x - c)`. -/
theorem eos_hard_step_sub_center (η a γ c x : ℝ) :
    eos_hardGdStep η a γ c x - c =
      -(((η * a - 1) + η * γ * (x - c) ^ 2) * (x - c)) := by
  unfold eos_hardGdStep eos_hardGrad
  ring

/-- Single-step distance expansion: when `0 < η`, `2 / η < a`, and `0 < γ`, every gradient-descent
step amplifies distance to `c` by at least `η * a - 1 > 1`. -/
theorem eos_hard_step_expansion {η a γ : ℝ} (c x : ℝ)
    (hη : 0 < η) (hSharp : 2 / η < a) (hγ : 0 < γ) :
    (η * a - 1) * |x - c| ≤ |eos_hardGdStep η a γ c x - c| := by
  have hMul : 2 < η * a := by
    have hDiv : 2 < a * η := (div_lt_iff₀ hη).mp hSharp
    linarith [mul_comm a η]
  have hNonnegTerm : 0 ≤ η * γ * (x - c) ^ 2 := by positivity
  have hCoefPos : 0 ≤ (η * a - 1) + η * γ * (x - c) ^ 2 := by linarith
  rw [eos_hard_step_sub_center, abs_neg, abs_mul, abs_of_nonneg hCoefPos]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg (x - c))

/-- Inductive `t`-step lower bound `|gdIter t x₀ - c| ≥ (η * a - 1)^t * |x₀ - c|`. -/
theorem eos_hard_iter_growth {η a γ : ℝ} (c x₀ : ℝ)
    (hη : 0 < η) (hSharp : 2 / η < a) (hγ : 0 < γ) (t : ℕ) :
    (η * a - 1) ^ t * |x₀ - c| ≤ |eos_hardGdIter η a γ c t x₀ - c| := by
  have hMul : 2 < η * a := by
    have hDiv : 2 < a * η := (div_lt_iff₀ hη).mp hSharp
    linarith [mul_comm a η]
  have hRateNonneg : 0 ≤ η * a - 1 := by linarith
  induction t with
  | zero =>
    simp [eos_hardGdIter]
  | succ k ih =>
    calc (η * a - 1) ^ (k + 1) * |x₀ - c|
        = (η * a - 1) * ((η * a - 1) ^ k * |x₀ - c|) := by ring
      _ ≤ (η * a - 1) * |eos_hardGdIter η a γ c k x₀ - c| :=
        mul_le_mul_of_nonneg_left ih hRateNonneg
      _ ≤ |eos_hardGdStep η a γ c (eos_hardGdIter η a γ c k x₀) - c| :=
        eos_hard_step_expansion c (eos_hardGdIter η a γ c k x₀) hη hSharp hγ

/-- **Wall 1 (`eos_hardening_cubic_blowup_wall`):**
When the fourth-order hardening potential `eos_hardLoss a γ c` (`γ > 0`) starts with local curvature
`a > 2 / η`, the expansion factor `η * a - 1` strictly exceeds `1`, every step satisfies
`|gdStep x - c| ≥ (η * a - 1) * |x - c|`, and every off-center initialization `x₀ ≠ c` diverges
unboundedly. -/
theorem eos_hardening_cubic_blowup_wall {η a γ c x₀ : ℝ}
    (hη : 0 < η) (hSharp : 2 / η < a) (hγ : 0 < γ) :
    1 < η * a - 1 ∧
    (∀ x : ℝ, (η * a - 1) * |x - c| ≤ |eos_hardGdStep η a γ c x - c|) ∧
    (x₀ ≠ c → ∀ K : ℝ, ∃ t : ℕ, K < |eos_hardGdIter η a γ c t x₀ - c|) := by
  have hMul : 2 < η * a := by
    have hDiv : 2 < a * η := (div_lt_iff₀ hη).mp hSharp
    linarith [mul_comm a η]
  have hGtOne : 1 < η * a - 1 := by linarith
  have hRate : 1 < Becoming.Representation.rate (η * a - 1) := by
    rw [gd_error_step_rate_eq_abs, abs_of_pos (by linarith)]
    exact hGtOne
  refine ⟨hGtOne, fun x => eos_hard_step_expansion c x hη hSharp hγ, fun hxNe K => ?_⟩
  have hAbsPos : 0 < |x₀ - c| := abs_pos.mpr (sub_ne_zero.mpr hxNe)
  obtain ⟨t, ht⟩ := Becoming.Representation.unbounded_of_one_lt hRate (K / |x₀ - c|)
  have hPowPos : 0 < (η * a - 1) ^ t := pow_pos (by linarith) t
  rw [Real.norm_eq_abs, abs_of_pos hPowPos] at ht
  have hScaled : K < (η * a - 1) ^ t * |x₀ - c| := (div_lt_iff₀ hAbsPos).mp ht
  exact ⟨t, lt_of_lt_of_le hScaled (eos_hard_iter_growth c x₀ hη hSharp hγ t)⟩

/-- Along the same hardening trajectory from `x₀ ≠ c`, `eos_hardLoss` itself diverges unboundedly. -/
theorem eos_hardening_loss_unbounded {η a γ c x₀ : ℝ}
    (hη : 0 < η) (hSharp : 2 / η < a) (hγ : 0 < γ) (hxNe : x₀ ≠ c) (K : ℝ) :
    ∃ t : ℕ, K < eos_hardLoss a γ c (eos_hardGdIter η a γ c t x₀) := by
  have hDivPos : 0 < a / 2 := by
    have hTwoDivPos : 0 < 2 / η := div_pos (by norm_num) hη
    linarith
  let B : ℝ := Real.sqrt (max K 0 / (a / 2))
  obtain ⟨t, ht⟩ := (eos_hardening_cubic_blowup_wall hη hSharp hγ (c := c) (x₀ := x₀)).2.2 hxNe B
  refine ⟨t, ?_⟩
  have hBNonneg : 0 ≤ B := Real.sqrt_nonneg _
  have hSqLt : B ^ 2 < (eos_hardGdIter η a γ c t x₀ - c) ^ 2 := by
    have hAbsSq : B ^ 2 < |eos_hardGdIter η a γ c t x₀ - c| ^ 2 := by
      nlinarith
    simpa [sq_abs] using hAbsSq
  have hBSq : B ^ 2 = max K 0 / (a / 2) := by
    dsimp [B]
    exact Real.sq_sqrt (div_nonneg (le_max_right K 0) hDivPos.le)
  have hQuadGt : max K 0 < (a / 2) * (eos_hardGdIter η a γ c t x₀ - c) ^ 2 := by
    have hMul : (a / 2) * B ^ 2 < (a / 2) * (eos_hardGdIter η a γ c t x₀ - c) ^ 2 :=
      mul_lt_mul_of_pos_left hSqLt hDivPos
    rw [hBSq, mul_div_cancel₀ _ hDivPos.ne'] at hMul
    exact hMul
  have hQuartNonneg : 0 ≤ (γ / 4 : ℝ) * (eos_hardGdIter η a γ c t x₀ - c) ^ 4 := by positivity
  unfold eos_hardLoss
  linarith [le_max_left K 0]

/-! ## Wall 2: Non-Smooth ReLU Kink Refutes `C²`/`C³` Sharpness Premises (`eos_nonsmooth_relu_kink_wall`) -/

/-- Scalar ReLU activation `eos_relu t = max 0 t`. -/
def eos_relu (t : ℝ) : ℝ :=
  max (0 : ℝ) t

/-- Biased ReLU squared loss `L(b) = (1 / 2) * (max 0 b - 1)^2` at unit input `x = 1`. -/
noncomputable def eos_biasedReluLoss (b : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (eos_relu b - 1) ^ 2

/-- `eos_relu` is not differentiable at `0` (left slope `0` vs. right slope `1`). -/
theorem eos_relu_not_differentiableAt_zero :
    ¬ DifferentiableAt ℝ eos_relu 0 := by
  intro hDiff
  have hSlope : Filter.Tendsto (slope eos_relu 0) (𝓝[≠] (0 : ℝ)) (𝓝 (deriv eos_relu 0)) :=
    hDiff.hasDerivAt.tendsto_slope
  have hNatPlus : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n : ℕ => by linarith) (tendsto_natCast_atTop_atTop (R := ℝ))
  have hSeqPlusZero : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 (0 : ℝ)) :=
    hNatPlus.inv_tendsto_atTop
  have hSeqPlusWithin :
      Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hSeqPlusZero
      (Filter.Eventually.of_forall fun n => ne_of_gt (by positivity))
  have hSeqMinusZero : Filter.Tendsto (fun n : ℕ => -((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 (0 : ℝ)) := by
    simpa using hSeqPlusZero.neg
  have hSeqMinusWithin :
      Filter.Tendsto (fun n : ℕ => -((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hSeqMinusZero
      (Filter.Eventually.of_forall fun n => neg_ne_zero.mpr (by positivity))
  have hRight : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (𝓝 (deriv eos_relu 0)) := by
    refine (hSlope.comp hSeqPlusWithin).congr fun n => ?_
    have hPos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    simp [slope_def_field, eos_relu, max_eq_right hPos.le, hPos.ne']
  have hLeft : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (𝓝 (deriv eos_relu 0)) := by
    refine (hSlope.comp hSeqMinusWithin).congr fun n => ?_
    have hNeg : -((n : ℝ) + 1)⁻¹ ≤ (0 : ℝ) := by
      have hPos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
    simp [slope_def_field, eos_relu, max_eq_left hNeg]
  have hEq1 : deriv eos_relu 0 = 1 := tendsto_nhds_unique hRight tendsto_const_nhds
  have hEq0 : deriv eos_relu 0 = 0 := tendsto_nhds_unique hLeft tendsto_const_nhds
  linarith

/-- Biased ReLU squared loss `L(b) = (1 / 2) * (max 0 b - 1)^2` is not differentiable at the
activation kink `b = 0` (left slope `0` vs. right slope `-1`). -/
theorem eos_biasedReluLoss_not_differentiableAt_zero :
    ¬ DifferentiableAt ℝ eos_biasedReluLoss 0 := by
  intro hDiff
  have hSlope :
      Filter.Tendsto (slope eos_biasedReluLoss 0) (𝓝[≠] (0 : ℝ))
        (𝓝 (deriv eos_biasedReluLoss 0)) :=
    hDiff.hasDerivAt.tendsto_slope
  have hNatPlus : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n : ℕ => by linarith) (tendsto_natCast_atTop_atTop (R := ℝ))
  have hSeqPlusZero : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 (0 : ℝ)) :=
    hNatPlus.inv_tendsto_atTop
  have hSeqPlusWithin :
      Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hSeqPlusZero
      (Filter.Eventually.of_forall fun n => ne_of_gt (by positivity))
  have hSeqMinusZero : Filter.Tendsto (fun n : ℕ => -((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 (0 : ℝ)) := by
    simpa using hSeqPlusZero.neg
  have hSeqMinusWithin :
      Filter.Tendsto (fun n : ℕ => -((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hSeqMinusZero
      (Filter.Eventually.of_forall fun n => neg_ne_zero.mpr (by positivity))
  have hRightLim :
      Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ / 2 - 1) Filter.atTop (𝓝 (-1 : ℝ)) := by
    simpa using (hSeqPlusZero.div_const 2).sub_const 1
  have hRight :
      Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ / 2 - 1) Filter.atTop
        (𝓝 (deriv eos_biasedReluLoss 0)) := by
    refine (hSlope.comp hSeqPlusWithin).congr fun n => ?_
    have hPos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    simp only [Function.comp_apply, slope_def_field, sub_zero, eos_biasedReluLoss, eos_relu,
      max_eq_right hPos.le, max_self]
    field_simp [hPos.ne']
    ring
  have hLeft :
      Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (𝓝 (deriv eos_biasedReluLoss 0)) := by
    refine (hSlope.comp hSeqMinusWithin).congr fun n => ?_
    have hNeg : -((n : ℝ) + 1)⁻¹ ≤ (0 : ℝ) := by
      have hPos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
    simp [slope_def_field, eos_biasedReluLoss, eos_relu, max_eq_left hNeg]
  have hEqNeg1 : deriv eos_biasedReluLoss 0 = -1 := tendsto_nhds_unique hRight hRightLim
  have hEq0 : deriv eos_biasedReluLoss 0 = 0 := tendsto_nhds_unique hLeft tendsto_const_nhds
  linarith

/-- **Wall 2 (`eos_nonsmooth_relu_kink_wall`):**
Both `eos_relu` and the biased ReLU squared loss `eos_biasedReluLoss` fail `DifferentiableAt` at `0`
(and therefore fail `C²`/`C³` smoothness premises needed by Hessian-sharpness and cubic Taylor
analyses). -/
theorem eos_nonsmooth_relu_kink_wall :
    ¬ DifferentiableAt ℝ eos_relu 0 ∧ ¬ DifferentiableAt ℝ eos_biasedReluLoss 0 :=
  ⟨eos_relu_not_differentiableAt_zero, eos_biasedReluLoss_not_differentiableAt_zero⟩

/-! ## Wall 3: Period-2 Limit Cycle Positive-Loss Trap (`eos_period2_limit_cycle_traps_positive_loss_wall`) -/

/-- `t`-step gradient-descent iterate on `eos_softLoss a c` starting from `x₀`. -/
noncomputable def eos_softGdIter (η a c : ℝ) : ℕ → ℝ → ℝ
  | 0, x₀ => x₀
  | t + 1, x₀ => eos_softStep η a c (eos_softGdIter η a c t x₀)

/-- Exact parity characterization of the period-2 trajectory starting at `c + √(η * a / 2 - 1)`. -/
theorem eos_soft_period2_orbit_parity {η a c : ℝ} (hη : 0 < η) (hLo : 2 / η < a) (t : ℕ) :
    let r := Real.sqrt (η * a / 2 - 1)
    eos_softGdIter η a c t (c + r) = if t % 2 = 0 then c + r else c - r := by
  intro r
  obtain ⟨_, hPlus, hMinus⟩ := eos_soft_exact_period2_orbit (c := c) hη hLo
  induction t with
  | zero =>
    simp [eos_softGdIter]
  | succ k ih =>
    change eos_softStep η a c (eos_softGdIter η a c k (c + r)) = _
    rw [ih]
    rcases Nat.mod_two_eq_zero_or_one k with hEven | hOdd
    · have hSuccMod : (k + 1) % 2 ≠ 0 := by omega
      rw [if_pos hEven, if_neg hSuccMod]
      exact hPlus
    · have hKNe : k % 2 ≠ 0 := by omega
      have hSuccMod : (k + 1) % 2 = 0 := by omega
      rw [if_neg hKNe, if_pos hSuccMod]
      exact hMinus

/-- **Wall 3 (`eos_period2_limit_cycle_traps_positive_loss_wall`):**
In the stable softening EoS regime `2 / η < a < 4 / η`, gradient descent initialized on the
symmetric cycle point `x₀ = c + √(η * a / 2 - 1)` satisfies `eos_SoftPeriod2Stable η a c` and
remains permanently trapped at the exact positive loss `(a / 2) * Real.log (η * a / 2) > 0` for
every step `t : ℕ`, never converging to the zero-loss minimizer `c`. -/
theorem eos_period2_limit_cycle_traps_positive_loss_wall {η a c : ℝ}
    (hη : 0 < η) (hLo : 2 / η < a) (hHi : a < 4 / η) :
    let x₀ := c + Real.sqrt (η * a / 2 - 1)
    eos_SoftPeriod2Stable η a c ∧
    0 < (a / 2 : ℝ) * Real.log (η * a / 2) ∧
    ∀ t : ℕ, eos_softLoss a c (eos_softGdIter η a c t x₀) = (a / 2 : ℝ) * Real.log (η * a / 2) := by
  intro x₀
  have hStab : eos_SoftPeriod2Stable η a c :=
    (eos_soft_period2_stable_iff hη).mpr ⟨hLo, hHi⟩
  have hTwoLt : 2 < η * a := by
    have hDiv := (div_lt_iff₀ hη).mp hLo
    linarith [mul_comm a η]
  have hRadNonneg : 0 ≤ η * a / 2 - 1 := by linarith
  have hHalfPos : 0 < a / 2 := by
    have hTwoDivPos : 0 < 2 / η := div_pos (by norm_num) hη
    linarith
  have hOneLt : 1 < η * a / 2 := by linarith
  have hLogPos : 0 < Real.log (η * a / 2) := Real.log_pos hOneLt
  have hLossPos : 0 < (a / 2 : ℝ) * Real.log (η * a / 2) := mul_pos hHalfPos hLogPos
  refine ⟨hStab, hLossPos, fun t => ?_⟩
  have hOrb := eos_soft_period2_orbit_parity (c := c) hη hLo t
  have hSq : (eos_softGdIter η a c t x₀ - c) ^ 2 = η * a / 2 - 1 := by
    dsimp [x₀]
    rw [hOrb]
    split_ifs
    · rw [add_sub_cancel_left]
      exact Real.sq_sqrt hRadNonneg
    · rw [sub_sub_cancel_left, neg_sq]
      exact Real.sq_sqrt hRadNonneg
  unfold eos_softLoss
  rw [hSq, show 1 + (η * a / 2 - 1) = η * a / 2 by ring]

/-! ## Wall 4: Uncoupled OOD Fiber Blindness, Finite-Prefix `验 ⊭`, & Evaluative `独 ⊭` -/

/-- Training-manifold observation summary `(prediction, Tr(H_GN))` on `Fin 2 → ℝ` for feature `![1, 0]`. -/
def eos_trainObs (θ : Fin 2 → ℝ) : ℝ × ℝ :=
  (eucDot ![1, 0] θ,
    manifoldDrift_traceSharpness (manifoldDrift_gaussNewtonHessian (fun _ => ![1, 0])) θ)

/-- Out-of-distribution deployment condition requiring zero weight on spurious coordinate `1`. -/
def eos_oodDeployOK (θ : Fin 2 → ℝ) : Prop :=
  eucDot ![0, 1] θ = 0

/-- Both concrete witnesses `![1, 0]` and `![1, 1]` achieve training prediction `1` and trace
sharpness `1`, which is strictly EoS-flat (`< 2 / η` with linear contraction `rate (1 - η * S) < 1`)
for every step size `0 < η < 2`. -/
theorem eos_flatness_witness_both_eos_flat {η : ℝ} (hηPos : 0 < η) (hηLt : η < 2) :
    (eos_trainObs ![1, 0] = (1, 1) ∧ eos_trainObs ![1, 1] = (1, 1)) ∧
    ((eos_trainObs ![1, 0]).2 < 2 / η ∧ (eos_trainObs ![1, 1]).2 < 2 / η) ∧
    (Becoming.Representation.rate (1 - η * (eos_trainObs ![1, 0]).2) < 1 ∧
      Becoming.Representation.rate (1 - η * (eos_trainObs ![1, 1]).2) < 1) := by
  have hObs10 : eos_trainObs ![1, 0] = (1, 1) := by
    unfold eos_trainObs manifoldDrift_traceSharpness manifoldDrift_gaussNewtonHessian eucDot
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hObs11 : eos_trainObs ![1, 1] = (1, 1) := by
    unfold eos_trainObs manifoldDrift_traceSharpness manifoldDrift_gaussNewtonHessian eucDot
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hLtTwoDiv : (1 : ℝ) < 2 / η := (lt_div_iff₀ hηPos).mpr (by linarith)
  have hRate1 : Becoming.Representation.rate (1 - η * 1) < 1 :=
    (gd_linear_stability_iff_curvature_lt_two_div_eta hηPos zero_lt_one).mpr hLtTwoDiv
  refine ⟨⟨hObs10, hObs11⟩, ?_, ?_⟩
  · rw [hObs10, hObs11]
    exact ⟨hLtTwoDiv, hLtTwoDiv⟩
  · rw [hObs10, hObs11]
    exact ⟨hRate1, hRate1⟩

/-- **Wall 4a (`eos_flatness_blind_to_uncoupled_ood_fiber_wall`):**
Reusing `Becoming.Kernel.Modal` (`FiberSplit`, `fiberSplit_refutes_reads_off`,
`fiberSplit_refutes_closed_cert`), the EoS-flat interpolants `![1, 0]` and `![1, 1]` split the
`eos_trainObs`-fiber on `eos_oodDeployOK`, refuting every training-observable decoder and every
`eos_trainObs`-closed deployment certificate. -/
theorem eos_flatness_blind_to_uncoupled_ood_fiber_wall :
    FiberSplit eos_trainObs eos_oodDeployOK ∧
    (¬ ∃ d : ℝ × ℝ → Prop, ∀ θ : Fin 2 → ℝ, eos_oodDeployOK θ ↔ d (eos_trainObs θ)) ∧
    (∀ cert : (Fin 2 → ℝ) → Prop,
      Closed (fun θ₁ θ₂ => eos_trainObs θ₁ = eos_trainObs θ₂) cert →
      ¬ ((∀ θ, eos_oodDeployOK θ → cert θ) ∧ (∀ θ, cert θ → eos_oodDeployOK θ))) := by
  have hSplit : FiberSplit eos_trainObs eos_oodDeployOK := by
    refine ⟨![1, 0], ![1, 1], ?_, ?_, ?_⟩
    · unfold eos_trainObs manifoldDrift_traceSharpness manifoldDrift_gaussNewtonHessian eucDot
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    · unfold eos_oodDeployOK eucDot
      simp [Fin.sum_univ_two]
    · unfold eos_oodDeployOK eucDot
      simp [Fin.sum_univ_two]
  exact ⟨hSplit, fiberSplit_refutes_reads_off hSplit,
    fun cert hClosed => fiberSplit_refutes_closed_cert hSplit cert hClosed⟩

/-- Finite `N`-step prefix projection of a real-valued trajectory `x : ℕ → ℝ`. -/
def eos_prefixObs (N : ℕ) (x : ℕ → ℝ) : Fin N → ℝ :=
  fun t => x t.1

/-- Asymptotic trajectory boundedness within `[-1, 1]`. -/
def eos_trajBounded (x : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, |x t| ≤ 1

/-- Divergent prefix-twin trajectory matching `0` on `0 .. N - 1` and growing past `1` from `N` on. -/
noncomputable def eos_prefixTwin (N : ℕ) (t : ℕ) : ℝ :=
  if t < N then 0 else (t : ℝ) + 2

/-- **Wall 4b (`eos_prefix_twin_cannot_certify_asymptotic_wall`, `验 ⊭`):**
For every finite observation horizon `N : ℕ`, the zero trajectory `fun _ => 0` and `eos_prefixTwin N`
have identical `N`-step prefix `eos_prefixObs N`, yet split on `eos_trajBounded`, refuting every
prefix-based decoder (`fiberSplit_refutes_reads_off`) and every prefix-closed certificate
(`agree_refutes_closed_cert`). -/
theorem eos_prefix_twin_cannot_certify_asymptotic_wall (N : ℕ) :
    FiberSplit (eos_prefixObs N) eos_trajBounded ∧
    (¬ ∃ d : (Fin N → ℝ) → Prop, ∀ x : ℕ → ℝ, eos_trajBounded x ↔ d (eos_prefixObs N x)) ∧
    (∀ cert : (ℕ → ℝ) → Prop,
      Closed (fun x y => eos_prefixObs N x = eos_prefixObs N y) cert →
      ¬ ((∀ x, eos_trajBounded x → cert x) ∧ (∀ x, cert x → eos_trajBounded x))) := by
  have hAgree : eos_prefixObs N (fun _ => (0 : ℝ)) = eos_prefixObs N (eos_prefixTwin N) := by
    funext t
    simp [eos_prefixObs, eos_prefixTwin, t.isLt]
  have hBounded : eos_trajBounded (fun _ => (0 : ℝ)) := fun _ => by norm_num
  have hUnbounded : ¬ eos_trajBounded (eos_prefixTwin N) := by
    intro hBnd
    have hN := hBnd N
    have hVal : eos_prefixTwin N N = (N : ℝ) + 2 := by
      simp [eos_prefixTwin]
    rw [hVal, abs_of_pos (by positivity)] at hN
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hSplit : FiberSplit (eos_prefixObs N) eos_trajBounded :=
    ⟨fun _ => 0, eos_prefixTwin N, hAgree, hBounded, hUnbounded⟩
  exact ⟨hSplit, fiberSplit_refutes_reads_off hSplit,
    fun cert hClosed =>
      (agree_refutes_closed_cert (Agree := fun x y => eos_prefixObs N x = eos_prefixObs N y)
        hAgree hBounded hUnbounded cert hClosed).2.2⟩

/-- Purely dynamical EoS flatness predicate `(η, S) ↦ 0 < η ∧ S < 2 / η`, lifted to ignore an
evaluative choice `v : V`. -/
def eos_dynStabilityLaw (V : Type*) (ηS : ℝ × ℝ) (_ : V) : Prop :=
  0 < ηS.1 ∧ ηS.2 < 2 / ηS.1

/-- **Wall 4c (`eos_evaluative_non_entails`, `独 ⊭`):**
By `Becoming.Kernel.Modal.ParamIndep.cannot_entail`, any purely dynamical EoS predicate `dynLaw`
independent of the evaluative choice `v : V` (`ParamIndep dynLaw`) that holds at some `(d, v)`
cannot entail any evaluative target `Target : V → Prop` admitting a counter-choice `v₀`. -/
theorem eos_evaluative_non_entails {D V : Type*} {dynLaw : D → V → Prop}
    (hIndep : ParamIndep dynLaw) {Target : V → Prop}
    {d : D} {v : V} (hHolds : dynLaw d v) {v₀ : V} (hFails : ¬ Target v₀) :
    ¬ (∀ d' v', dynLaw d' v' → Target v') :=
  hIndep.cannot_entail hHolds hFails

/-- Concrete instantiation of `独 ⊭` on `eos_dynStabilityLaw`: dynamical EoS flatness `(1, 1)`
holds (`1 < 2 / 1`), yet cannot entail `v = true` (`Target false` fails). -/
theorem eos_evaluative_witness_non_entails :
    ¬ (∀ (ηS : ℝ × ℝ) (v : Bool), eos_dynStabilityLaw Bool ηS v → v = true) :=
  eos_evaluative_non_entails
    (paramIndep_of_dynamics (fun ηS : ℝ × ℝ => 0 < ηS.1 ∧ ηS.2 < 2 / ηS.1))
    (d := ((1 : ℝ), (1 : ℝ))) (v := true)
    ⟨zero_lt_one, by norm_num⟩
    (v₀ := false) Bool.noConfusion

/-! ## SLB4 Synthesis Record (Gate 3b Compliant) -/

/-- Named synthesis structure uniting SLB4 positive EoS theory (`EdgeOfStabilitySelfStabilization`,
`NonHomogeneousDiscreteEoS`) and all four EoS failure walls and modal boundaries
(`EdgeOfStabilityWalls`). -/
structure eos_SLB4Synthesis : Prop where
  self_stab_restores :
    ∀ {d : ℕ} (S₀ η : ℝ), 0 < η → ∀ (gS gPerp : Fin d → ℝ), gS ≠ 0 →
      ∀ (x₀ : ℝ), x₀ ≠ 0 → ∀ (z₀ : Fin d → ℝ),
        2 / η < eos_localSharpness S₀ gS z₀ →
        ∃ t : ℕ, eos_localSharpness S₀ gS (eos_cubicTraj S₀ η gS gPerp x₀ z₀ t).2 < 2 / η
  central_flow_eq_proj :
    ∀ {d : ℕ} (η : ℝ) (g gS : Fin d → ℝ), gS ≠ 0 →
      eos_centralFlowDrift η g gS ((-2 * eucDot gS g) / eucSqNorm gS) =
        -(η • eos_orthProjPerp gS g)
  biased_not_homog :
    ∀ L : ℝ, ¬ StatisticalLearningBounds.HomogeneousKKTImplicitBias.lyuLi_IsPosHomogeneous L eos_biasedPred
  biased_breaks_balance : eos_BiasedBalanceBreakWitness
  soft_period2_stable :
    ∀ {η a c : ℝ}, 0 < η → (eos_SoftPeriod2Stable η a c ↔ 2 / η < a ∧ a < 4 / η)
  wall1_hard_blowup :
    ∀ {η a γ c x₀ : ℝ}, 0 < η → 2 / η < a → 0 < γ → x₀ ≠ c →
      ∀ K : ℝ, ∃ t : ℕ, K < |eos_hardGdIter η a γ c t x₀ - c|
  wall2_relu_kink : ¬ DifferentiableAt ℝ eos_relu 0 ∧ ¬ DifferentiableAt ℝ eos_biasedReluLoss 0
  wall3_period2_loss_trap :
    ∀ {η a c : ℝ}, 0 < η → 2 / η < a → a < 4 / η →
      ∀ t : ℕ,
        eos_softLoss a c (eos_softGdIter η a c t (c + Real.sqrt (η * a / 2 - 1))) =
          (a / 2 : ℝ) * Real.log (η * a / 2)
  wall4_ood_fiber_split : FiberSplit eos_trainObs eos_oodDeployOK
  wall4_prefix_horizon : ∀ N : ℕ, FiberSplit (eos_prefixObs N) eos_trajBounded
  wall4_evaluative_indep :
    ¬ (∀ (ηS : ℝ × ℝ) (v : Bool), eos_dynStabilityLaw Bool ηS v → v = true)

/-- Concrete SLB4 synthesis theorem assembling all positive EoS mechanisms and failure walls. -/
theorem eos_slb4_synthesis : eos_SLB4Synthesis where
  self_stab_restores := fun S₀ η hη gS gPerp hgS x₀ hx₀ z₀ hAbove =>
    eos_self_stabilization_restores_below_threshold S₀ η hη gS gPerp hgS x₀ hx₀ z₀ hAbove
  central_flow_eq_proj := fun η g gS hgS =>
    (eos_central_flow_effective_drift η g gS hgS).1
  biased_not_homog := eos_biased_not_homogeneous
  biased_breaks_balance := eos_biased_breaks_layer_balance.2.2
  soft_period2_stable := fun hη => eos_soft_period2_stable_iff hη
  wall1_hard_blowup := fun hη hSharp hγ hxNe K =>
    (eos_hardening_cubic_blowup_wall hη hSharp hγ).2.2 hxNe K
  wall2_relu_kink := eos_nonsmooth_relu_kink_wall
  wall3_period2_loss_trap := fun hη hLo hHi =>
    (eos_period2_limit_cycle_traps_positive_loss_wall hη hLo hHi).2.2
  wall4_ood_fiber_split := eos_flatness_blind_to_uncoupled_ood_fiber_wall.1
  wall4_prefix_horizon := fun N => (eos_prefix_twin_cannot_certify_asymptotic_wall N).1
  wall4_evaluative_indep := eos_evaluative_witness_non_entails

end StatisticalLearningBounds.EdgeOfStabilityWalls
