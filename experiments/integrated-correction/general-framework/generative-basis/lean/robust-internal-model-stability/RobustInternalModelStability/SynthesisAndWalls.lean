import RobustInternalModelStability.PerturbationRobustness
import RobustInternalModelStability.NonlinearISSTracking
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum

/-!
# Concrete Stabilizing Oscillator Synthesis & Four Sharp Countermodel Walls (Pillar D)

Provides a fully explicit stabilizing internal-model synthesis witness for a 2D neutral
oscillator exosystem together with four sharp failure walls showing that every hypothesis
in Pillars A–C is mathematically necessary:

- **Pillar D (`oscillator_stabilizing_synthesis_witness`):**
  Constructs the neutral rotation exosystem `S (w₀, w₁) = (w₁, -w₀)` (`S_inv = -S`,
  `‖S_inv ^ n‖ ≤ 1`), plant `(A, B, C) = ((1/2) I, I, I)`, exact internal-model controller
  `F = S` (`c₀' = c₁, c₁' = -c₀ + e`), `G e = (0, e)`, and stabilizing feedback gain
  `K (c₀, c₁) = -(1/2) c₀ + c₁`. Proves `CarriesInternalModel F G S`, verifies the explicit
  piecewise-linear Lyapunov gauge `oscillatorLyapMetric (x, (c₀, c₁)) = max (4|x - c₀|)
  (max (3|c₁|) (2|c₀|))` satisfies `(4/3) ‖z‖ ≤ q z ≤ 8 ‖z‖` and `q (M z) ≤ (3/4) q z` under
  Mathlib's `Prod` sup norm, and instantiates `discrete_francis_wonham_perturbation_robustness`
  with exact certified perturbation margin `pertMargin < 1 / 24`.

- **Wall 1 (`integrator_and_unstable_loop_wall`):**
  Algebraic regulation (`Regulates`) alone never implies error decay:
  (a) `Becoming.RobustInternalModel.integrator_loop` (`M ^ 3 = -I`) regulates every coupling
      yet oscillates forever with `error (6k) = 1` and admits no `ContractingMetric`;
  (b) the unstable loop `A = 3, K = -1, B = C = F = G = 1` regulates every coupling yet from
      `(r, r)` (`r ≠ 0`) explodes exponentially as `|error t| = 2 ^ t * |r| → ∞`.

- **Wall 2 (`small_gain_and_perturbation_escape_wall`):**
  (a) Coupled quadratic-ISS subsystems with `γ₁ * γ₂ > 1` (`γ₁ = 2, γ₂ = 1`, linked to
      `OperationalSpace.Willems.small_gain_gt_one_escapes_parametric`) escape every finite
      storage sublevel and refute `Becoming.Viability.Kernel`;
  (b) a discrete perturbation exceeding `(c₁ / c₂) * (1 - ρ₀)` drives trajectories to `∞`.

- **Wall 3 (`missing_internal_model_error_floor_wall`):**
  A strictly contracting plant `x' = -(1/3) x + d`, `e = x` without an internal model for
  constant `d ≠ 0` fails `CarriesInternalModel` and `Regulates`, converging to the nonzero
  steady-state error floor `(3 / 4) * d`.

- **Wall 4 (`continuous_margin_sharpness_wall`):**
  The continuous-time Hurwitz margin `(c₁ / c₂) * α₀` is exact: for `x' = (-α₀ + Δ) x`
  (`c₁ = c₂ = 1`), `Δ = α₀` yields a non-decaying constant run and `Δ = α₀ + δ` (`δ > 0`)
  grows unboundedly as `x₀ * exp (δ * t) → ∞`.
-/

namespace RobustInternalModelStability

open Becoming.RobustInternalModel
open OperationalSpace.Willems
open Polynomial
open Filter Set

/-! ## Pillar D: Stabilizing Oscillator Synthesis Witness -/

section OscillatorSynthesis

/-- Neutral 2D discrete oscillator exosystem step `S (w₀, w₁) = (w₁, -w₀)` (`S ^ 2 = -I`). -/
def oscExoStep : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (-(ContinuousLinearMap.fst ℝ ℝ ℝ))

/-- Inverse oscillator step `S_inv = -S`, `(w₀, w₁) ↦ (-w₁, w₀)`. -/
def oscExoInv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  -oscExoStep

/-- `oscExoInv` is a left inverse of `oscExoStep`. -/
theorem oscExoInv_comp_oscExoStep :
    oscExoInv.comp oscExoStep = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  apply ContinuousLinearMap.ext
  rintro ⟨w₀, w₁⟩
  apply Prod.ext <;> simp [oscExoInv, oscExoStep]

/-- `oscExoInv` is an isometry for Mathlib's `Prod` sup norm on `ℝ × ℝ`. -/
theorem oscExoInv_norm_apply (w : ℝ × ℝ) : ‖oscExoInv w‖ = ‖w‖ := by
  rcases w with ⟨w₀, w₁⟩
  rw [Prod.norm_def, Prod.norm_def]
  simp [oscExoInv, oscExoStep, norm_neg, max_comm]

/-- Every power of `oscExoInv` is an isometry, giving `‖oscExoInv ^ n‖ ≤ 1 * 1 ^ n`. -/
theorem oscExoInv_pow_opNorm_le (n : ℕ) : ‖oscExoInv ^ n‖ ≤ 1 * (1 : ℝ) ^ n := by
  have hpow : ∀ k : ℕ, ∀ w : ℝ × ℝ, ‖(oscExoInv ^ k) w‖ = ‖w‖ := by
    intro k
    induction k with
    | zero => intro w; simp
    | succ k ih =>
      intro w
      rw [pow_succ', ContinuousLinearMap.mul_apply, oscExoInv_norm_apply, ih w]
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro w
  rw [one_pow, one_mul, one_mul]
  exact (hpow n w).le

/-- Stabilized oscillator internal-model loop:
`A = (1/2) I`, `B = C = I`, `F = oscExoStep` (`c₀' = c₁, c₁' = -c₀ + e`),
`G e = (0, e)`, `K (c₀, c₁) = -(1/2) c₀ + c₁`. -/
noncomputable def oscLoop : ContinuousLoop ℝ ℝ ℝ (ℝ × ℝ) where
  A := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  B := ContinuousLinearMap.id ℝ ℝ
  C := ContinuousLinearMap.id ℝ ℝ
  F := oscExoStep
  G := ContinuousLinearMap.inr ℝ ℝ ℝ
  K := (-(1 / 2 : ℝ)) • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ

/-- Explicit proof that `oscLoop`'s controller `(F = oscExoStep, G e = (0, e))` carries
the internal model for `oscExoStep`. -/
theorem oscLoop_carries_internal_model :
    CarriesInternalModel oscLoop.F.toLinearMap oscLoop.G.toLinearMap oscExoStep.toLinearMap := by
  intro σ N h
  apply LinearMap.ext
  intro w
  have h1 := LinearMap.congr_fun h w
  have h2 := LinearMap.congr_fun h (oscExoStep w)
  have hS2 : oscExoStep (oscExoStep w) = -w := by
    rcases w with ⟨w₀, w₁⟩
    apply Prod.ext <;> simp [oscExoStep]
  have hsnd1 : (σ (oscExoStep w)).2 = -(σ w).1 + N w := by
    have h := congrArg Prod.snd h1
    simpa [oscLoop, oscExoStep] using h
  have hfst2 : (σ (oscExoStep (oscExoStep w))).1 = (σ (oscExoStep w)).2 := by
    have h := congrArg Prod.fst h2
    simpa [oscLoop, oscExoStep] using h
  have hneg : (σ (oscExoStep (oscExoStep w))).1 = -(σ w).1 := by
    rw [hS2, map_neg]
    rfl
  change N w = 0
  linarith

/-- Explicit piecewise-linear Lyapunov gauge `q (x, (c₀, c₁)) = max (4|x - c₀|)
(max (3|c₁|) (2|c₀|))` for the stabilized oscillator loop. -/
noncomputable def oscillatorLyapMetric (z : ℝ × (ℝ × ℝ)) : ℝ :=
  max (4 * |z.1 - z.2.1|) (max (3 * |z.2.2|) (2 * |z.2.1|))

/-- Closed-loop update of `oscLoop` in explicit coordinates `(x, (c₀, c₁))`. -/
theorem oscLoop_step_coords (x c₀ c₁ : ℝ) :
    oscLoop.loopStepCLM (x, (c₀, c₁)) =
      ((1 / 2) * x + (-(1 / 2) * c₀ + c₁), (c₁, -c₀ + x)) := by
  apply Prod.ext
  · change (1 / 2 : ℝ) * x + (-(1 / 2 : ℝ) * c₀ + c₁) = (1 / 2) * x + (-(1 / 2) * c₀ + c₁)
    rfl
  · apply Prod.ext
    · change c₁ + 0 = c₁
      ring
    · change -c₀ + x = -c₀ + x
      rfl

/-- `oscillatorLyapMetric` is a sharp `ContractingMetric` on `oscLoop.loopStepCLM` with
`c₁ = 4 / 3`, `c₂ = 8`, and `ρ = 3 / 4` under Mathlib's `Prod` sup norm. -/
theorem oscLoop_contracting_metric :
    ContractingMetric oscLoop.loopStepCLM oscillatorLyapMetric (4 / 3) 8 (3 / 4) where
  c₁_pos := by norm_num
  c₂_pos := by norm_num
  rho_nonneg := by norm_num
  rho_lt_one := by norm_num
  subadd := by
    rintro ⟨x₁, c₀₁, c₁₁⟩ ⟨x₂, c₀₂, c₁₂⟩
    dsimp only [oscillatorLyapMetric]
    have ha1 : 4 * |x₁ - c₀₁| ≤ max (4 * |x₁ - c₀₁|) (max (3 * |c₁₁|) (2 * |c₀₁|)) :=
      le_max_left _ _
    have ha2 : 4 * |x₂ - c₀₂| ≤ max (4 * |x₂ - c₀₂|) (max (3 * |c₁₂|) (2 * |c₀₂|)) :=
      le_max_left _ _
    have hb1 : 3 * |c₁₁| ≤ max (4 * |x₁ - c₀₁|) (max (3 * |c₁₁|) (2 * |c₀₁|)) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have hb2 : 3 * |c₁₂| ≤ max (4 * |x₂ - c₀₂|) (max (3 * |c₁₂|) (2 * |c₀₂|)) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have hc1 : 2 * |c₀₁| ≤ max (4 * |x₁ - c₀₁|) (max (3 * |c₁₁|) (2 * |c₀₁|)) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have hc2 : 2 * |c₀₂| ≤ max (4 * |x₂ - c₀₂|) (max (3 * |c₁₂|) (2 * |c₀₂|)) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have htri1 : |(x₁ + x₂) - (c₀₁ + c₀₂)| ≤ |x₁ - c₀₁| + |x₂ - c₀₂| := by
      have heq : (x₁ + x₂) - (c₀₁ + c₀₂) = (x₁ - c₀₁) + (x₂ - c₀₂) := by ring
      rw [heq]
      exact abs_add_le _ _
    have htri2 : |c₁₁ + c₁₂| ≤ |c₁₁| + |c₁₂| := abs_add_le _ _
    have htri3 : |c₀₁ + c₀₂| ≤ |c₀₁| + |c₀₂| := abs_add_le _ _
    simp only [Prod.fst_add, Prod.snd_add]
    refine max_le (by linarith) (max_le (by linarith) (by linarith))
  lower := by
    rintro ⟨x, c₀, c₁⟩
    set q : ℝ := oscillatorLyapMetric (x, (c₀, c₁))
    have h1 : 4 * |x - c₀| ≤ q := le_max_left _ _
    have h2 : 3 * |c₁| ≤ q := le_trans (le_max_left _ _) (le_max_right _ _)
    have h3 : 2 * |c₀| ≤ q := le_trans (le_max_right _ _) (le_max_right _ _)
    have hxtri : |x| ≤ |x - c₀| + |c₀| := by
      have heq : x = (x - c₀) + c₀ := by ring
      conv_lhs => rw [heq]
      exact abs_add_le _ _
    have hnorm : ‖(x, (c₀, c₁))‖ ≤ (3 / 4) * q := by
      rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      refine max_le (by linarith) (max_le ?_ ?_)
      · linarith [abs_nonneg c₀]
      · linarith [abs_nonneg c₁]
    linarith
  upper := by
    rintro ⟨x, c₀, c₁⟩
    have hx : |x| ≤ ‖(x, (c₀, c₁))‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs]
      exact le_max_left _ _
    have hc0 : |c₀| ≤ ‖(x, (c₀, c₁))‖ := by
      rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    have hc1 : |c₁| ≤ ‖(x, (c₀, c₁))‖ := by
      rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hsub : |x - c₀| ≤ |x| + |c₀| := abs_sub x c₀
    dsimp only [oscillatorLyapMetric]
    refine max_le (by linarith) (max_le (by linarith [abs_nonneg c₁]) (by linarith [abs_nonneg c₀]))
  contract := by
    rintro ⟨x, c₀, c₁⟩
    rw [oscLoop_step_coords]
    set q : ℝ := oscillatorLyapMetric (x, (c₀, c₁))
    have h1 : 4 * |x - c₀| ≤ q := le_max_left _ _
    have h2 : 3 * |c₁| ≤ q := le_trans (le_max_left _ _) (le_max_right _ _)
    have h3 : 2 * |c₀| ≤ q := le_trans (le_max_right _ _) (le_max_right _ _)
    dsimp only [oscillatorLyapMetric]
    have hu : |(1 / 2) * x + (-(1 / 2) * c₀ + c₁) - c₁| = (1 / 2) * |x - c₀| := by
      have heq : (1 / 2) * x + (-(1 / 2) * c₀ + c₁) - c₁ = (1 / 2) * (x - c₀) := by ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hflip : |-c₀ + x| = |x - c₀| := by
      have heq : -c₀ + x = x - c₀ := by ring
      rw [heq]
    rw [hu, hflip]
    refine max_le ?_ (max_le ?_ ?_)
    · linarith [abs_nonneg (x - c₀)]
    · linarith
    · linarith [abs_nonneg c₁]

/-- **Pillar D (Stabilizing Oscillator Synthesis Witness with Certified Margin `1 / 24`):**
The explicit oscillator loop `oscLoop` carries the internal model for `oscExoStep`, admits the
`ContractingMetric` `oscillatorLyapMetric` with `(c₁, c₂, ρ₀) = (4/3, 8, 3/4)`, and for EVERY
plant perturbation `(ΔA, ΔB, ΔC)` satisfying `oscLoop.pertMargin ΔA ΔB ΔC < 1 / 24` and EVERY
exosystem coupling `(E, D)`, the perturbed loop remains exponentially contracting (`ρ' < 1`)
and every forced run converges exponentially to a perturbed `RegulatedCourse` with `runError → 0`. -/
theorem oscillator_stabilizing_synthesis_witness
    (ΔA : ℝ →L[ℝ] ℝ) (ΔB : ℝ →L[ℝ] ℝ) (ΔC : ℝ →L[ℝ] ℝ)
    (hMargin : oscLoop.pertMargin ΔA ΔB ΔC < 1 / 24)
    (E : (ℝ × ℝ) →L[ℝ] ℝ) (D : (ℝ × ℝ) →L[ℝ] ℝ) :
    let CL' := oscLoop.perturb ΔA ΔB ΔC
    let ρ' := (3 / 4 : ℝ) + (8 / (4 / 3 : ℝ)) * oscLoop.pertMargin ΔA ΔB ΔC
    CarriesInternalModel oscLoop.F.toLinearMap oscLoop.G.toLinearMap oscExoStep.toLinearMap ∧
    ContractingMetric oscLoop.loopStepCLM oscillatorLyapMetric (4 / 3) 8 (3 / 4) ∧
    ContractingMetric CL'.loopStepCLM oscillatorLyapMetric (4 / 3) 8 ρ' ∧
    ∃ (π' : (ℝ × ℝ) →L[ℝ] ℝ) (σ' : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),
      RegulatedCourse CL'.toLoop oscExoStep.toLinearMap E.toLinearMap D.toLinearMap
        π'.toLinearMap σ'.toLinearMap ∧
      ∀ (w : ℝ × ℝ) (ξ : ℕ → ℝ × (ℝ × ℝ)),
        IsRun CL'.toLoop oscExoStep.toLinearMap E.toLinearMap D.toLinearMap w ξ →
          (∀ t : ℕ, ‖ξ t - (π' ((oscExoStep ^ t) w), σ' ((oscExoStep ^ t) w))‖ ≤
              (8 / (4 / 3 : ℝ)) * ρ' ^ t * ‖ξ 0 - (π' w, σ' w)‖) ∧
          (∀ t : ℕ, ‖runError CL'.toLoop oscExoStep.toLinearMap D.toLinearMap w ξ t‖ ≤
              ‖CL'.C‖ * (8 / (4 / 3 : ℝ)) * ρ' ^ t * ‖ξ 0 - (π' w, σ' w)‖) ∧
          Tendsto (fun t : ℕ => ξ t - (π' ((oscExoStep ^ t) w), σ' ((oscExoStep ^ t) w)))
            atTop (nhds 0) ∧
          Tendsto (fun t : ℕ => runError CL'.toLoop oscExoStep.toLinearMap D.toLinearMap w ξ t)
            atTop (nhds 0) := by
  intro CL' ρ'
  have hM : oscLoop.pertMargin ΔA ΔB ΔC < ((4 / 3 : ℝ) / 8) * (1 - 3 / 4) := by linarith
  have hR : ((3 / 4 : ℝ) + (8 / (4 / 3 : ℝ)) * oscLoop.pertMargin ΔA ΔB ΔC) * 1 < 1 := by
    linarith
  have hMain := discrete_francis_wonham_perturbation_robustness
    oscLoop oscExoStep oscExoInv oscExoInv_comp_oscExoStep
    (by norm_num : (0 : ℝ) ≤ 1)
    oscExoInv_pow_opNorm_le oscLoop_carries_internal_model oscLoop_contracting_metric
    ΔA ΔB ΔC hM hR E D
  exact ⟨oscLoop_carries_internal_model, oscLoop_contracting_metric, hMain.1, hMain.2⟩

end OscillatorSynthesis

/-! ## Four Sharp Countermodel Walls -/

section CountermodelWalls

/-- Bounded scalar integrator loop (`Becoming.RobustInternalModel.integrator_loop` over `ℝ`). -/
def intLoop : ContinuousLoop ℝ ℝ ℝ ℝ where
  A := 0
  B := ContinuousLinearMap.id ℝ ℝ
  C := ContinuousLinearMap.id ℝ ℝ
  F := ContinuousLinearMap.id ℝ ℝ
  G := ContinuousLinearMap.id ℝ ℝ
  K := -(ContinuousLinearMap.id ℝ ℝ)

/-- Unstable regulating scalar loop (`A = 3 I, K = -I, B = C = F = G = I`). -/
noncomputable def unstableLoop : ContinuousLoop ℝ ℝ ℝ ℝ where
  A := (3 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  B := ContinuousLinearMap.id ℝ ℝ
  C := ContinuousLinearMap.id ℝ ℝ
  F := ContinuousLinearMap.id ℝ ℝ
  G := ContinuousLinearMap.id ℝ ℝ
  K := -(ContinuousLinearMap.id ℝ ℝ)

/-- **Wall 1 (Integrator Neutral Oscillation & Unstable Regulating Loop):**
Algebraic regulation (`Regulates`) never guarantees stability or error decay:
1. For `intLoop` (`Becoming.RobustInternalModel.integrator_loop`), every coupling `(E, D)` is
   regulated, yet `M ^ 3 = -I`, the unforced run from `(1, 0)` repeats `(1, 0)` every `6` steps
   with `runError = 1` (not tending to `0`), and `intLoop.loopStepCLM` admits no
   `ContractingMetric`.
2. For `unstableLoop` (`A = 3, K = -1, B = C = F = G = 1`), every coupling `(E, D)` is
   regulated, yet for every `r ≠ 0` the unforced run from `(r, r)` explodes as
   `|runError t| = 2 ^ t * |r| → +∞`. -/
theorem integrator_and_unstable_loop_wall :
    ((∀ E D : ℝ →ₗ[ℝ] ℝ, Regulates intLoop.toLoop (1 : Module.End ℝ ℝ) E D) ∧
     (∀ z : ℝ × ℝ, (intLoop.loopStepCLM ^ 3) z = -z) ∧
     (∃ ξ : ℕ → ℝ × ℝ,
        ξ 0 = (1, 0) ∧
        IsRun intLoop.toLoop (1 : Module.End ℝ ℝ) 0 0 0 ξ ∧
        (∀ k : ℕ, runError intLoop.toLoop (1 : Module.End ℝ ℝ) 0 0 ξ (6 * k) = 1) ∧
        ¬ Tendsto (runError intLoop.toLoop (1 : Module.End ℝ ℝ) 0 0 ξ) atTop (nhds 0)) ∧
     ¬ ∃ q c₁ c₂ ρ, ContractingMetric intLoop.loopStepCLM q c₁ c₂ ρ) ∧
    ((∀ E D : ℝ →ₗ[ℝ] ℝ, Regulates unstableLoop.toLoop (1 : Module.End ℝ ℝ) E D) ∧
     ∀ r : ℝ, r ≠ 0 →
       ∃ ξ : ℕ → ℝ × ℝ,
         ξ 0 = (r, r) ∧
         IsRun unstableLoop.toLoop (1 : Module.End ℝ ℝ) 0 0 0 ξ ∧
         (∀ t : ℕ, |runError unstableLoop.toLoop (1 : Module.End ℝ ℝ) 0 0 ξ t| =
           (2 : ℝ) ^ t * |r|) ∧
         Tendsto (fun t : ℕ => |runError unstableLoop.toLoop (1 : Module.End ℝ ℝ) 0 0 ξ t|)
           atTop atTop) := by
  have hIntBase := integrator_loop (𝕜 := ℝ)
  have hIntToLoop : intLoop.toLoop = ⟨0, 1, 1, 1, 1, -1⟩ := by
    dsimp [intLoop, ContinuousLoop.toLoop]
    congr 1
  have hIntReg : ∀ E D : ℝ →ₗ[ℝ] ℝ, Regulates intLoop.toLoop (1 : Module.End ℝ ℝ) E D := by
    rw [hIntToLoop]
    exact hIntBase.2.2.2
  have hIntStep : ∀ z : ℝ × ℝ, intLoop.loopStepCLM z = (-z.2, z.2 + z.1) := fun ⟨x, c⟩ => by
    apply Prod.ext <;> simp [intLoop, ContinuousLoop.loopStepCLM]
  have hCube : ∀ z : ℝ × ℝ, (intLoop.loopStepCLM ^ 3) z = -z := by
    rintro ⟨x, c⟩
    have h3 : (intLoop.loopStepCLM ^ 3) (x, c) =
        intLoop.loopStepCLM (intLoop.loopStepCLM (intLoop.loopStepCLM (x, c))) := by
      simp only [pow_succ', pow_zero, ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_def,
        ContinuousLinearMap.id_apply]
    rw [h3, hIntStep, hIntStep, hIntStep]
    apply Prod.ext <;> dsimp <;> ring
  have hSix : ∀ z : ℝ × ℝ, (intLoop.loopStepCLM ^ 6) z = z := by
    intro z
    have h6 : (intLoop.loopStepCLM ^ 6) z =
        (intLoop.loopStepCLM ^ 3) ((intLoop.loopStepCLM ^ 3) z) := by
      rw [← ContinuousLinearMap.mul_apply, ← pow_add]
    rw [h6, hCube, hCube, neg_neg]
  let ξInt : ℕ → ℝ × ℝ := fun t => (intLoop.loopStepCLM ^ t) (1, 0)
  have hIntRun : IsRun intLoop.toLoop (1 : Module.End ℝ ℝ) 0 0 0 ξInt := by
    intro t
    change (intLoop.loopStepCLM ^ (t + 1)) (1, 0) =
      loopStep intLoop.toLoop ((intLoop.loopStepCLM ^ t) (1, 0)) + 0
    rw [add_zero, pow_succ', ContinuousLinearMap.mul_apply, ← intLoop.loopStepCLM_toLinearMap]
    rfl
  have hIntPeriodic : ∀ k : ℕ, ξInt (6 * k) = (1, 0) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hidx : 6 * (k + 1) = 6 + 6 * k := by omega
      dsimp only [ξInt] at ih ⊢
      rw [hidx, pow_add, ContinuousLinearMap.mul_apply, ih, hSix]
  have hIntErr6 : ∀ k : ℕ,
      runError intLoop.toLoop (1 : Module.End ℝ ℝ) 0 0 ξInt (6 * k) = 1 := by
    intro k
    change (ξInt (6 * k)).1 + 0 = 1
    rw [hIntPeriodic k, add_zero]
  have hSubseqAtTop : Tendsto (fun k : ℕ => 6 * k) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by omega⟩
  have hIntNotZero : ¬ Tendsto (runError intLoop.toLoop (1 : Module.End ℝ ℝ) 0 0 ξInt)
      atTop (nhds 0) := by
    intro hT
    have hComp : Tendsto (fun k : ℕ => runError intLoop.toLoop (1 : Module.End ℝ ℝ) 0 0 ξInt (6 * k))
        atTop (nhds 0) := hT.comp hSubseqAtTop
    have hConst : Tendsto (fun k : ℕ => runError intLoop.toLoop (1 : Module.End ℝ ℝ) 0 0 ξInt (6 * k))
        atTop (nhds 1) := by
      simp_rw [hIntErr6]
      exact tendsto_const_nhds
    exact one_ne_zero (tendsto_nhds_unique hConst hComp)
  have hIntNoMetric : ¬ ∃ q c₁ c₂ ρ, ContractingMetric intLoop.loopStepCLM q c₁ c₂ ρ := by
    rintro ⟨q, c₁, c₂, ρ, hMet⟩
    have hToZero : Tendsto (fun t : ℕ => (intLoop.loopStepCLM ^ t) (1, 0)) atTop (nhds 0) := by
      refine squeeze_zero_norm (fun t => hMet.norm_pow_apply_le t (1, 0)) ?_
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hMet.rho_nonneg hMet.rho_lt_one
      simpa [mul_zero, zero_mul] using (hpow.const_mul (c₂ / c₁)).mul_const ‖((1 : ℝ), (0 : ℝ))‖
    have hComp : Tendsto (fun k : ℕ => ξInt (6 * k)) atTop (nhds 0) := hToZero.comp hSubseqAtTop
    have hConst : Tendsto (fun k : ℕ => ξInt (6 * k)) atTop (nhds ((1 : ℝ), (0 : ℝ))) := by
      simp_rw [hIntPeriodic]
      exact tendsto_const_nhds
    have hEq := tendsto_nhds_unique hConst hComp
    exact one_ne_zero (congrArg Prod.fst hEq)
  have hUnstNR : Nonresonant (loopStep unstableLoop.toLoop) (1 : Module.End ℝ ℝ) := by
    refine ⟨(X - 2 : ℝ[X]) ^ 2, 1, ?_, ?_⟩
    · rw [map_pow, map_sub, aeval_X, map_ofNat]
      apply LinearMap.ext
      rintro ⟨x, c⟩
      have hStepU : ∀ a b : ℝ, loopStep unstableLoop.toLoop (a, b) = (3 * a - b, b + a) := by
        intro a b
        apply Prod.ext
        · change (3 : ℝ) * a + -b = 3 * a - b
          ring
        · rfl
      have hSub : ∀ a b : ℝ,
          (loopStep unstableLoop.toLoop - (2 : Module.End ℝ (ℝ × ℝ))) (a, b) =
            (a - b, a - b) := by
        intro a b
        have h2p : (2 : Module.End ℝ (ℝ × ℝ)) (a, b) = (2 * a, 2 * b) := by
          rw [← one_add_one_eq_two, LinearMap.add_apply, Module.End.one_apply]
          apply Prod.ext <;> dsimp <;> ring
        rw [LinearMap.sub_apply, hStepU, h2p]
        apply Prod.ext <;> dsimp <;> ring
      rw [pow_two, Module.End.mul_apply, hSub, hSub]
      apply Prod.ext <;> dsimp <;> ring
    · rw [one_mul, map_pow, map_sub, aeval_X, map_ofNat]
      apply LinearMap.ext
      intro x
      have h2r : ∀ y : ℝ, (2 : Module.End ℝ ℝ) y = 2 * y := fun y => by
        rw [← one_add_one_eq_two, LinearMap.add_apply, Module.End.one_apply]
        ring
      rw [pow_two, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.sub_apply,
        Module.End.one_apply, Module.End.one_apply, h2r, h2r]
      ring
  have hUnstModel : CarriesInternalModel unstableLoop.toLoop.F unstableLoop.toLoop.G
      (1 : Module.End ℝ ℝ) := by
    intro σ N h
    apply LinearMap.ext
    intro w
    have hw := LinearMap.congr_fun h w
    simpa [unstableLoop, ContinuousLoop.toLoop] using hw
  have hUnstReg : ∀ E D : ℝ →ₗ[ℝ] ℝ, Regulates unstableLoop.toLoop (1 : Module.End ℝ ℝ) E D :=
    (regulates_all_iff_carries hUnstNR).mpr hUnstModel
  have hUnstGrow : ∀ r : ℝ, r ≠ 0 →
      ∃ ξ : ℕ → ℝ × ℝ,
        ξ 0 = (r, r) ∧
        IsRun unstableLoop.toLoop (1 : Module.End ℝ ℝ) 0 0 0 ξ ∧
        (∀ t : ℕ, |runError unstableLoop.toLoop (1 : Module.End ℝ ℝ) 0 0 ξ t| =
          (2 : ℝ) ^ t * |r|) ∧
        Tendsto (fun t : ℕ => |runError unstableLoop.toLoop (1 : Module.End ℝ ℝ) 0 0 ξ t|)
          atTop atTop := by
    intro r hr
    let ξU : ℕ → ℝ × ℝ := fun t => ((2 : ℝ) ^ t * r, (2 : ℝ) ^ t * r)
    have hRunU : IsRun unstableLoop.toLoop (1 : Module.End ℝ ℝ) 0 0 0 ξU := by
      intro t
      apply Prod.ext
      · change (2 : ℝ) ^ (t + 1) * r = (3 : ℝ) * ((2 : ℝ) ^ t * r) + -((2 : ℝ) ^ t * r) + 0
        rw [pow_succ']
        ring
      · change (2 : ℝ) ^ (t + 1) * r = (2 : ℝ) ^ t * r + (2 : ℝ) ^ t * r + 0
        rw [pow_succ']
        ring
    have hErrU : ∀ t : ℕ, |runError unstableLoop.toLoop (1 : Module.End ℝ ℝ) 0 0 ξU t| =
        (2 : ℝ) ^ t * |r| := by
      intro t
      change |(2 : ℝ) ^ t * r + 0| = (2 : ℝ) ^ t * |r|
      rw [add_zero, abs_mul, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) t)]
    have hDivU : Tendsto (fun t : ℕ => |runError unstableLoop.toLoop (1 : Module.End ℝ ℝ) 0 0 ξU t|)
        atTop atTop := by
      simp_rw [hErrU]
      exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const
        (abs_pos.mpr hr)
    exact ⟨ξU, by simp [ξU], hRunU, hErrU, hDivU⟩
  exact ⟨⟨hIntReg, hCube, ⟨ξInt, rfl, hIntRun, hIntErr6, hIntNotZero⟩, hIntNoMetric⟩,
    ⟨hUnstReg, hUnstGrow⟩⟩

/-- Quadratic-ISS linear gain subsystem with `x' = γ * u`, `out x = x`, `storage x = x ^ 2`,
and zero external disturbance gain. -/
noncomputable def issGainSub (γ : ℝ) (hγ : 0 ≤ γ) : QuadISSSubsystem ℝ where
  step := fun _ u _ x' => x' = γ * u
  out := fun x => x
  storage := fun x => x ^ 2
  gain := γ
  distGain := 0
  gain_nonneg := hγ
  distGain_nonneg := le_rfl
  storage_nonneg := fun x => sq_nonneg x
  iss_step := fun x u d x' hx' => by
    subst hx'
    ring_nf
    exact le_rfl

/-- Scalar contractive nominal loop `A = (1/2) I`, `B = F = G = K = 0`, `C = I`, with exact
contraction metric `norm` (`c₁ = c₂ = 1`, `ρ₀ = 1/2`, certified margin `1/2`). -/
noncomputable def scalarHalfLoop : ContinuousLoop ℝ ℝ ℝ ℝ where
  A := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  B := 0
  C := ContinuousLinearMap.id ℝ ℝ
  F := 0
  G := 0
  K := 0

/-- **Wall 2 (Small-Gain `γ₁ * γ₂ > 1` Escape & Discrete Perturbation Margin Escape):**
1. For `γ₁ = 2, γ₂ = 1` (`γ₁ * γ₂ = 2 > 1`), `issCoupledProcess (issGainSub 2) (issGainSub 1) 0`
   admits a run from `(1, 0)` whose storage at `2k` equals `4 ^ k → ∞`, escaping every finite
   sublevel `R` and refuting `Becoming.Viability.Kernel` (matching the parametric Willems wall
   `OperationalSpace.Willems.small_gain_gt_one_escapes_parametric`).
2. For `scalarHalfLoop` (`ρ₀ = 1/2`, `c₁ = c₂ = 1`, certified margin `(c₁/c₂)*(1 - ρ₀) = 1/2`),
   every perturbation `ΔA = (1/2 + δ) I` (`δ > 0`) exceeds the margin and admits an unforced run
   from `(1, 0)` whose norm grows unboundedly as `(1 + δ) ^ t → +∞`. -/
theorem small_gain_and_perturbation_escape_wall :
    (let S₁ := issGainSub 2 (by norm_num)
     let S₂ := issGainSub 1 (by norm_num)
     ∃ r : Becoming.Run (issCoupledProcess S₁ S₂ 0),
       r.state 0 = (1, 0) ∧
       (∀ k : ℕ, issTotalStorage S₁ S₂ (r.state (2 * k)) = (4 : ℝ) ^ k) ∧
       ∀ R : ℝ, ¬ Becoming.Viability.Kernel (issCoupledProcess S₁ S₂ 0)
         (fun x => issTotalStorage S₁ S₂ x ≤ R) (1, 0)) ∧
    (∀ (γ₁ γ₂ : ℝ), 0 < γ₁ → 0 < γ₂ → 1 < γ₁ * γ₂ → ∀ R : ℝ,
       ¬ Becoming.Viability.Kernel
         (crossFeedbackProcess (gainComp γ₁) (gainComp γ₂))
         (fun x => smallGainStorage (gainComp γ₁) (gainComp γ₂) γ₁ γ₂ x ≤ R) (1, 0)) ∧
    (ContractingMetric scalarHalfLoop.loopStepCLM norm 1 1 (1 / 2) ∧
     ∀ δ : ℝ, 0 < δ →
       let ΔA : ℝ →L[ℝ] ℝ := (1 / 2 + δ) • ContinuousLinearMap.id ℝ ℝ
       let CL' := scalarHalfLoop.perturb ΔA 0 0
       (1 / 2 : ℝ) < scalarHalfLoop.pertMargin ΔA 0 0 ∧
       ∃ ξ : ℕ → ℝ × ℝ,
         ξ 0 = (1, 0) ∧
         IsRun CL'.toLoop (1 : Module.End ℝ ℝ) 0 0 0 ξ ∧
         (∀ t : ℕ, ‖ξ t‖ = (1 + δ) ^ t) ∧
         Tendsto (fun t : ℕ => ‖ξ t‖) atTop atTop) := by
  have hPart1 :
      let S₁ := issGainSub 2 (by norm_num)
      let S₂ := issGainSub 1 (by norm_num)
      ∃ r : Becoming.Run (issCoupledProcess S₁ S₂ 0),
        r.state 0 = (1, 0) ∧
        (∀ k : ℕ, issTotalStorage S₁ S₂ (r.state (2 * k)) = (4 : ℝ) ^ k) ∧
        ∀ R : ℝ, ¬ Becoming.Viability.Kernel (issCoupledProcess S₁ S₂ 0)
          (fun x => issTotalStorage S₁ S₂ x ≤ R) (1, 0) := by
    intro S₁ S₂
    let st : ℕ → ℝ × ℝ := gainLoopState 2 1 (1, 0)
    let r : Becoming.Run (issCoupledProcess S₁ S₂ 0) :=
      { state := st
        act := fun _ => 0
        step := fun n => by
          refine ⟨by simp, ?_, ?_⟩
          · change (Becoming.Viability.iterMap (gainLoopStep 2 1) (n + 1) (1, 0)).1 =
              2 * (Becoming.Viability.iterMap (gainLoopStep 2 1) n (1, 0)).2
            rw [Becoming.Viability.iterMap_succ_apply]
            rfl
          · change (Becoming.Viability.iterMap (gainLoopStep 2 1) (n + 1) (1, 0)).2 =
              1 * (Becoming.Viability.iterMap (gainLoopStep 2 1) n (1, 0)).1
            rw [Becoming.Viability.iterMap_succ_apply]
            rfl }
    have hEven : ∀ k : ℕ, issTotalStorage S₁ S₂ (r.state (2 * k)) = (4 : ℝ) ^ k := by
      intro k
      change (gainLoopState 2 1 (1, 0) (2 * k)).1 ^ 2 +
          smallGainWeight₂ 2 1 * (gainLoopState 2 1 (1, 0) (2 * k)).2 ^ 2 = (4 : ℝ) ^ k
      rw [gainLoopState_two_mul 2 1 (1, 0) k]
      have h4 : ((2 : ℝ) * 1) ^ k * 1 = (2 : ℝ) ^ k := by ring
      have hsq : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
        rw [← pow_mul, mul_comm k 2, pow_mul]
        norm_num
      simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero]
      rw [h4, hsq]
    refine ⟨r, rfl, hEven, fun R hKern => ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_gt R
    have hreach : Becoming.Reach (issCoupledProcess S₁ S₂ 0) (1, 0) (r.state (2 * k)) :=
      Nat.zero_add (2 * k) ▸ r.reach 0 (2 * k)
    have hle : (4 : ℝ) ^ k ≤ R := by
      have hk' := hKern _ hreach
      dsimp only at hk'
      rwa [hEven k] at hk'
    have hbern : 1 + (k : ℝ) * 3 ≤ (4 : ℝ) ^ k := by
      have h := one_add_mul_le_pow_real (by norm_num : (0 : ℝ) ≤ 3) k
      norm_num at h
      exact h
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hPart2 : ∀ (γ₁ γ₂ : ℝ), 0 < γ₁ → 0 < γ₂ → 1 < γ₁ * γ₂ → ∀ R : ℝ,
      ¬ Becoming.Viability.Kernel
        (crossFeedbackProcess (gainComp γ₁) (gainComp γ₂))
        (fun x => smallGainStorage (gainComp γ₁) (gainComp γ₂) γ₁ γ₂ x ≤ R) (1, 0) := by
    intro γ₁ γ₂ hγ₁ hγ₂ hProd R
    have hEsc := small_gain_gt_one_escapes_parametric hγ₁ hγ₂ hProd
      (x₀ := ((1 : ℝ), (0 : ℝ))) (by intro h; exact one_ne_zero (congrArg Prod.fst h))
      (w₁ := 1) (w₂ := smallGainWeight₂ γ₁ γ₂) zero_lt_one (smallGainWeight₂_pos γ₁ γ₂) R
    simpa [smallGainStorage] using hEsc.2
  have hHalfMet : ContractingMetric scalarHalfLoop.loopStepCLM norm 1 1 (1 / 2) := by
    refine
      { c₁_pos := zero_lt_one
        c₂_pos := zero_lt_one
        subadd := fun z₁ z₂ => norm_add_le z₁ z₂
        lower := fun z => by rw [one_mul]
        upper := fun z => by rw [one_mul]
        rho_nonneg := by norm_num
        rho_lt_one := by norm_num
        contract := fun ⟨x, c⟩ => ?_ }
    have hstep : scalarHalfLoop.loopStepCLM (x, c) = ((1 / 2) * x, 0) := by
      apply Prod.ext
      · change (1 / 2 : ℝ) * x + 0 = (1 / 2) * x
        ring
      · change (0 : ℝ) + 0 = 0
        ring
    rw [hstep, Prod.norm_def, Prod.norm_def, norm_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      max_eq_left (mul_nonneg (by norm_num) (abs_nonneg x))]
    have hle : |x| ≤ max |x| |c| := le_max_left _ _
    linarith
  have hPart3 : ∀ δ : ℝ, 0 < δ →
      let ΔA : ℝ →L[ℝ] ℝ := (1 / 2 + δ) • ContinuousLinearMap.id ℝ ℝ
      let CL' := scalarHalfLoop.perturb ΔA 0 0
      (1 / 2 : ℝ) < scalarHalfLoop.pertMargin ΔA 0 0 ∧
      ∃ ξ : ℕ → ℝ × ℝ,
        ξ 0 = (1, 0) ∧
        IsRun CL'.toLoop (1 : Module.End ℝ ℝ) 0 0 0 ξ ∧
        (∀ t : ℕ, ‖ξ t‖ = (1 + δ) ^ t) ∧
        Tendsto (fun t : ℕ => ‖ξ t‖) atTop atTop := by
    intro δ hδ ΔA CL'
    have hNormΔA : ‖ΔA‖ = 1 / 2 + δ := by
      rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
    have hMargGt : (1 / 2 : ℝ) < scalarHalfLoop.pertMargin ΔA 0 0 := by
      unfold ContinuousLoop.pertMargin
      rw [hNormΔA]
      simp only [norm_zero, zero_mul, mul_zero, add_zero]
      have : 1 / 2 + δ ≤ max (1 / 2 + δ) 0 := le_max_left _ _
      linarith
    let ξP : ℕ → ℝ × ℝ := fun t => ((1 + δ) ^ t, 0)
    have hRunP : IsRun CL'.toLoop (1 : Module.End ℝ ℝ) 0 0 0 ξP := by
      intro t
      apply Prod.ext
      · simp [ξP, CL', ΔA, ContinuousLoop.perturb, ContinuousLoop.toLoop, scalarHalfLoop,
          loopStep, loopInput]
        rw [pow_succ']
        ring
      · simp [ξP, CL', ContinuousLoop.perturb, ContinuousLoop.toLoop, scalarHalfLoop,
          loopStep, loopInput]
    have hNormP : ∀ t : ℕ, ‖ξP t‖ = (1 + δ) ^ t := by
      intro t
      dsimp only [ξP]
      rw [Prod.norm_def, norm_zero, Real.norm_eq_abs,
        abs_of_pos (pow_pos (by linarith : (0 : ℝ) < 1 + δ) t),
        max_eq_left (pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + δ) t)]
    have hDivP : Tendsto (fun t : ℕ => ‖ξP t‖) atTop atTop := by
      simp_rw [hNormP]
      exact tendsto_pow_atTop_atTop_of_one_lt (by linarith : (1 : ℝ) < 1 + δ)
    exact ⟨hMargGt, ξP, by simp [ξP], hRunP, hNormP, hDivP⟩
  exact ⟨hPart1, hPart2, ⟨hHalfMet, hPart3⟩⟩

/-- Strictly contracting plant `x' = -(1/3) x + d`, `e = x` with trivial controller
(`F = G = K = 0`), lacking an internal model for constant disturbances `S = 1`. -/
noncomputable def noIMLoop : ContinuousLoop ℝ ℝ ℝ ℝ where
  A := (-(1 / 3 : ℝ)) • ContinuousLinearMap.id ℝ ℝ
  B := 0
  C := ContinuousLinearMap.id ℝ ℝ
  F := 0
  G := 0
  K := 0

/-- **Wall 3 (Missing Internal Model Nonzero Steady-State Error Floor):**
The strictly contracting plant `x' = -(1/3) x + d`, `e = x` (`ContractingMetric` with `ρ = 1/3`)
lacks an internal model for constant disturbances (`¬ CarriesInternalModel`, `¬ Regulates`).
For every constant disturbance `d` and every run `ξ`, `x t = (3/4) d + (-1/3)^t (x₀ - (3/4) d)`
converges to the nonzero steady-state error floor `(3 / 4) * d` whenever `d ≠ 0`. -/
theorem missing_internal_model_error_floor_wall :
    ContractingMetric noIMLoop.loopStepCLM norm 1 1 (1 / 3) ∧
    ¬ CarriesInternalModel noIMLoop.F.toLinearMap noIMLoop.G.toLinearMap (1 : Module.End ℝ ℝ) ∧
    ¬ Regulates noIMLoop.toLoop (1 : Module.End ℝ ℝ) LinearMap.id 0 ∧
    ∀ (d : ℝ) (ξ : ℕ → ℝ × ℝ),
      IsRun noIMLoop.toLoop (1 : Module.End ℝ ℝ) LinearMap.id 0 d ξ →
        (∀ t : ℕ, (ξ t).1 = (3 / 4) * d + (-(1 / 3 : ℝ)) ^ t * ((ξ 0).1 - (3 / 4) * d)) ∧
        Tendsto (runError noIMLoop.toLoop (1 : Module.End ℝ ℝ) 0 d ξ) atTop (nhds ((3 / 4) * d)) ∧
        (d ≠ 0 → 0 < |(3 / 4) * d| ∧
          ¬ Tendsto (runError noIMLoop.toLoop (1 : Module.End ℝ ℝ) 0 d ξ) atTop (nhds 0)) := by
  have hMet : ContractingMetric noIMLoop.loopStepCLM norm 1 1 (1 / 3) := by
    refine
      { c₁_pos := zero_lt_one
        c₂_pos := zero_lt_one
        subadd := fun z₁ z₂ => norm_add_le z₁ z₂
        lower := fun z => by rw [one_mul]
        upper := fun z => by rw [one_mul]
        rho_nonneg := by norm_num
        rho_lt_one := by norm_num
        contract := fun ⟨x, c⟩ => ?_ }
    have hstep : noIMLoop.loopStepCLM (x, c) = (-(1 / 3) * x, 0) := by
      apply Prod.ext
      · change (-(1 / 3 : ℝ)) * x + 0 = -(1 / 3) * x
        ring
      · change (0 : ℝ) + 0 = 0
        ring
    rw [hstep, Prod.norm_def, Prod.norm_def, norm_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3),
      max_eq_left (mul_nonneg (by norm_num) (abs_nonneg x))]
    have hle : |x| ≤ max |x| |c| := le_max_left _ _
    linarith
  have hNoModel :
      ¬ CarriesInternalModel noIMLoop.F.toLinearMap noIMLoop.G.toLinearMap (1 : Module.End ℝ ℝ) := by
    intro hModel
    have hN := hModel 0 LinearMap.id (by ext; simp [noIMLoop])
    exact one_ne_zero (LinearMap.congr_fun hN 1)
  have hNoReg : ¬ Regulates noIMLoop.toLoop (1 : Module.End ℝ ℝ) LinearMap.id 0 := by
    rintro ⟨π, σ, hReg⟩
    have hErr := LinearMap.congr_fun hReg.error 1
    have hπ1 : π 1 = 0 := by
      simpa [noIMLoop, ContinuousLoop.toLoop] using hErr
    have hPl := LinearMap.congr_fun hReg.plant 1
    have hPl' : π 1 = -(1 / 3) * π 1 + 1 := by
      simpa [noIMLoop, ContinuousLoop.toLoop] using hPl
    linarith
  have hFloor : ∀ (d : ℝ) (ξ : ℕ → ℝ × ℝ),
      IsRun noIMLoop.toLoop (1 : Module.End ℝ ℝ) LinearMap.id 0 d ξ →
        (∀ t : ℕ, (ξ t).1 = (3 / 4) * d + (-(1 / 3 : ℝ)) ^ t * ((ξ 0).1 - (3 / 4) * d)) ∧
        Tendsto (runError noIMLoop.toLoop (1 : Module.End ℝ ℝ) 0 d ξ) atTop (nhds ((3 / 4) * d)) ∧
        (d ≠ 0 → 0 < |(3 / 4) * d| ∧
          ¬ Tendsto (runError noIMLoop.toLoop (1 : Module.End ℝ ℝ) 0 d ξ) atTop (nhds 0)) := by
    intro d ξ hRun
    have hClosed : ∀ t : ℕ,
        (ξ t).1 = (3 / 4) * d + (-(1 / 3 : ℝ)) ^ t * ((ξ 0).1 - (3 / 4) * d) := by
      intro t
      induction t with
      | zero => ring
      | succ t ih =>
        have hstep := congrArg Prod.fst (hRun t)
        have hS : ((1 : Module.End ℝ ℝ) ^ t) d = d := by simp
        have hstep' : (ξ (t + 1)).1 = -(1 / 3) * (ξ t).1 + d := by
          simpa [noIMLoop, ContinuousLoop.toLoop, loopStep, loopInput, hS] using hstep
        rw [hstep', ih, pow_succ']
        ring
    have hErrEq : ∀ t : ℕ,
        runError noIMLoop.toLoop (1 : Module.End ℝ ℝ) 0 d ξ t =
          (3 / 4) * d + (-(1 / 3 : ℝ)) ^ t * ((ξ 0).1 - (3 / 4) * d) := by
      intro t
      change (ξ t).1 + 0 = _
      rw [add_zero, hClosed t]
    have hLim : Tendsto (runError noIMLoop.toLoop (1 : Module.End ℝ ℝ) 0 d ξ)
        atTop (nhds ((3 / 4) * d)) := by
      have hErrFun : runError noIMLoop.toLoop (1 : Module.End ℝ ℝ) 0 d ξ =
          fun t : ℕ => (3 / 4) * d + (-(1 / 3 : ℝ)) ^ t * ((ξ 0).1 - (3 / 4) * d) :=
        funext hErrEq
      rw [hErrFun]
      have hPow : Tendsto (fun t : ℕ => (-(1 / 3 : ℝ)) ^ t) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
      simpa [zero_mul, add_zero] using
        tendsto_const_nhds.add (hPow.mul_const ((ξ 0).1 - (3 / 4) * d))
    refine ⟨hClosed, hLim, fun hd => ?_⟩
    have hne : (3 / 4 : ℝ) * d ≠ 0 := mul_ne_zero (by norm_num) hd
    refine ⟨abs_pos.mpr hne, fun hZero => ?_⟩
    exact hne (tendsto_nhds_unique hLim hZero)
  exact ⟨hMet, hNoModel, hNoReg, hFloor⟩

/-- Scalar continuous-time loop with trivial zero-dimensional controller `Fin 0 → ℝ` and
nominal Hurwitz decay rate `α₀`, giving exact norm equivalence `c₁ = c₂ = 1` with `H = ℝ`. -/
noncomputable def scalarContLoop (α₀ : ℝ) : ContinuousLoop ℝ ℝ ℝ (Fin 0 → ℝ) where
  A := (-α₀) • ContinuousLinearMap.id ℝ ℝ
  B := 0
  C := ContinuousLinearMap.id ℝ ℝ
  F := 0
  G := 0
  K := 0

/-- **Wall 4 (Continuous-Time Hurwitz Margin Sharpness):**
For any `α₀ > 0`, `scalarContLoop α₀` satisfies `InnerLyapunov` with `c₁ = c₂ = 1` and exact
certified perturbation margin `(c₁ / c₂) * α₀ = α₀`:
1. At the exact boundary `Δ = α₀`, `pertMargin = α₀` and the constant nonzero run
   `ξ(t) = (x₀, 0)` (`x₀ ≠ 0`) is a valid `IsContinuousRun` that never decays to `0`.
2. For every `δ > 0`, at `Δ = α₀ + δ`, `pertMargin = α₀ + δ > α₀` and `ξ(t) = (x₀ * exp (δ * t), 0)`
   is a valid `IsContinuousRun` whose error grows unboundedly to `+∞` for `x₀ > 0`. -/
theorem continuous_margin_sharpness_wall {α₀ : ℝ} (hα₀ : 0 < α₀) :
    let T : (ℝ × (Fin 0 → ℝ)) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Fin 0 → ℝ)
    InnerLyapunov (scalarContLoop α₀).loopStepCLM T 1 1 α₀ ∧
    (let ΔA : ℝ →L[ℝ] ℝ := α₀ • ContinuousLinearMap.id ℝ ℝ
     let CL_bdy := (scalarContLoop α₀).perturb ΔA 0 0
     (scalarContLoop α₀).pertMargin ΔA 0 0 = α₀ ∧
     ∀ x₀ : ℝ, x₀ ≠ 0 →
       let ξ : ℝ → ℝ × (Fin 0 → ℝ) := fun _ => (x₀, 0)
       IsContinuousRun CL_bdy (0 : ℝ →L[ℝ] ℝ) 0 0 (fun _ : ℝ => (0 : ℝ)) ξ ∧
       (∀ t : ℝ, continuousRunError CL_bdy (0 : ℝ →L[ℝ] ℝ) (fun _ : ℝ => (0 : ℝ)) ξ t = x₀) ∧
       ¬ Tendsto (continuousRunError CL_bdy (0 : ℝ →L[ℝ] ℝ) (fun _ : ℝ => (0 : ℝ)) ξ)
           atTop (nhds 0)) ∧
    (∀ δ : ℝ, 0 < δ →
     let ΔA : ℝ →L[ℝ] ℝ := (α₀ + δ) • ContinuousLinearMap.id ℝ ℝ
     let CL_esc := (scalarContLoop α₀).perturb ΔA 0 0
     (scalarContLoop α₀).pertMargin ΔA 0 0 = α₀ + δ ∧
     ∀ x₀ : ℝ, 0 < x₀ →
       let ξ : ℝ → ℝ × (Fin 0 → ℝ) := fun t => (x₀ * Real.exp (δ * t), 0)
       IsContinuousRun CL_esc (0 : ℝ →L[ℝ] ℝ) 0 0 (fun _ : ℝ => (0 : ℝ)) ξ ∧
       (∀ t : ℝ, continuousRunError CL_esc (0 : ℝ →L[ℝ] ℝ) (fun _ : ℝ => (0 : ℝ)) ξ t =
         x₀ * Real.exp (δ * t)) ∧
       Tendsto (continuousRunError CL_esc (0 : ℝ →L[ℝ] ℝ) (fun _ : ℝ => (0 : ℝ)) ξ)
         atTop atTop) := by
  intro T
  have hZeroNorm : ∀ v : Fin 0 → ℝ, ‖v‖ = 0 := fun v => by
    have hv : v = 0 := Subsingleton.elim v 0
    rw [hv, norm_zero]
  have hLyap : InnerLyapunov (scalarContLoop α₀).loopStepCLM T 1 1 α₀ := by
    refine
      { c₁_pos := zero_lt_one
        c₂_pos := zero_lt_one
        alpha_pos := hα₀
        lower := fun ⟨x, v⟩ => by
          rw [one_mul, Prod.norm_def, hZeroNorm v, max_eq_left (norm_nonneg x)]
          exact le_rfl
        upper := fun ⟨x, v⟩ => by
          rw [one_mul, Prod.norm_def, hZeroNorm v, max_eq_left (norm_nonneg x)]
          exact le_rfl
        diss := fun ⟨x, v⟩ => ?_ }
    have hTx : T (x, v) = x := rfl
    have hTM : T ((scalarContLoop α₀).loopStepCLM (x, v)) = (-α₀) * x := by
      change (-α₀) * x + 0 = (-α₀) * x
      ring
    rw [hTx, hTM, ← smul_eq_mul, inner_smul_right, real_inner_self_eq_norm_sq]
  have hExoZero : IsContinuousExo (0 : ℝ →L[ℝ] ℝ) (fun _ : ℝ => (0 : ℝ)) :=
    { continuousOn := fun _ _ => continuousOn_const
      derivRight := fun t _ => by
        simpa using (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt }
  have hBdy :
      let ΔA : ℝ →L[ℝ] ℝ := α₀ • ContinuousLinearMap.id ℝ ℝ
      let CL_bdy := (scalarContLoop α₀).perturb ΔA 0 0
      (scalarContLoop α₀).pertMargin ΔA 0 0 = α₀ ∧
      ∀ x₀ : ℝ, x₀ ≠ 0 →
        let ξ : ℝ → ℝ × (Fin 0 → ℝ) := fun _ => (x₀, 0)
        IsContinuousRun CL_bdy (0 : ℝ →L[ℝ] ℝ) 0 0 (fun _ : ℝ => (0 : ℝ)) ξ ∧
        (∀ t : ℝ, continuousRunError CL_bdy (0 : ℝ →L[ℝ] ℝ) (fun _ : ℝ => (0 : ℝ)) ξ t = x₀) ∧
        ¬ Tendsto (continuousRunError CL_bdy (0 : ℝ →L[ℝ] ℝ) (fun _ : ℝ => (0 : ℝ)) ξ)
            atTop (nhds 0) := by
    intro ΔA CL_bdy
    have hMarg : (scalarContLoop α₀).pertMargin ΔA 0 0 = α₀ := by
      unfold ContinuousLoop.pertMargin
      rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, abs_of_pos hα₀]
      simp [hα₀.le]
    refine ⟨hMarg, ?_⟩
    intro x₀ hx₀ ξ
    have hRun : IsContinuousRun CL_bdy (0 : ℝ →L[ℝ] ℝ) 0 0 (fun _ : ℝ => (0 : ℝ)) ξ :=
      { exo := hExoZero
        continuousOn := fun _ _ => continuousOn_const
        derivRight := fun t _ => by
          have hrhs : CL_bdy.loopStepCLM (ξ t) + CL_bdy.loopInputCLM 0 0 (0 : ℝ) = (0, 0) := by
            apply Prod.ext
            · simp [CL_bdy, ΔA, ξ, ContinuousLoop.perturb, scalarContLoop,
                ContinuousLoop.loopStepCLM, ContinuousLoop.loopInputCLM]
            · exact Subsingleton.elim _ _
          rw [hrhs]
          exact (hasDerivAt_const t (x₀, (0 : Fin 0 → ℝ))).hasDerivWithinAt }
    have hErr : ∀ t : ℝ,
        continuousRunError CL_bdy (0 : ℝ →L[ℝ] ℝ) (fun _ : ℝ => (0 : ℝ)) ξ t = x₀ := fun _ => by
      simp [CL_bdy, ξ, ContinuousLoop.perturb, scalarContLoop, continuousRunError]
    have hNotZero : ¬ Tendsto (continuousRunError CL_bdy (0 : ℝ →L[ℝ] ℝ) (fun _ : ℝ => (0 : ℝ)) ξ)
        atTop (nhds 0) := by
      intro hT
      have hConst : Tendsto (continuousRunError CL_bdy (0 : ℝ →L[ℝ] ℝ) (fun _ : ℝ => (0 : ℝ)) ξ)
          atTop (nhds x₀) := by
        have hFun : continuousRunError CL_bdy (0 : ℝ →L[ℝ] ℝ) (fun _ : ℝ => (0 : ℝ)) ξ =
            fun _ => x₀ := funext hErr
        rw [hFun]
        exact tendsto_const_nhds
      exact hx₀ (tendsto_nhds_unique hConst hT)
    exact ⟨hRun, hErr, hNotZero⟩
  have hEsc :
      ∀ δ : ℝ, 0 < δ →
      let ΔA : ℝ →L[ℝ] ℝ := (α₀ + δ) • ContinuousLinearMap.id ℝ ℝ
      let CL_esc := (scalarContLoop α₀).perturb ΔA 0 0
      (scalarContLoop α₀).pertMargin ΔA 0 0 = α₀ + δ ∧
      ∀ x₀ : ℝ, 0 < x₀ →
        let ξ : ℝ → ℝ × (Fin 0 → ℝ) := fun t => (x₀ * Real.exp (δ * t), 0)
        IsContinuousRun CL_esc (0 : ℝ →L[ℝ] ℝ) 0 0 (fun _ : ℝ => (0 : ℝ)) ξ ∧
        (∀ t : ℝ, continuousRunError CL_esc (0 : ℝ →L[ℝ] ℝ) (fun _ : ℝ => (0 : ℝ)) ξ t =
          x₀ * Real.exp (δ * t)) ∧
        Tendsto (continuousRunError CL_esc (0 : ℝ →L[ℝ] ℝ) (fun _ : ℝ => (0 : ℝ)) ξ)
          atTop atTop := by
    intro δ hδ ΔA CL_esc
    have hMarg : (scalarContLoop α₀).pertMargin ΔA 0 0 = α₀ + δ := by
      unfold ContinuousLoop.pertMargin
      rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      simp [show (0 : ℝ) ≤ α₀ + δ by linarith]
    refine ⟨hMarg, ?_⟩
    intro x₀ hx₀ ξ
    have hRun : IsContinuousRun CL_esc (0 : ℝ →L[ℝ] ℝ) 0 0 (fun _ : ℝ => (0 : ℝ)) ξ :=
      { exo := hExoZero
        continuousOn := fun _ _ =>
          ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).prodMk continuous_const).continuousOn
        derivRight := fun t _ => by
          have hd1 : HasDerivAt (fun s : ℝ => x₀ * Real.exp (δ * s))
              (x₀ * (Real.exp (δ * t) * (δ * 1))) t :=
            (((hasDerivAt_id t).const_mul δ).exp).const_mul x₀
          have hd2 : HasDerivAt (fun _ : ℝ => (0 : Fin 0 → ℝ)) (0 : Fin 0 → ℝ) t :=
            hasDerivAt_const t 0
          have hdProd := (hd1.prodMk hd2).hasDerivWithinAt (s := Ici t)
          have hrhs : CL_esc.loopStepCLM (ξ t) + CL_esc.loopInputCLM 0 0 (0 : ℝ) =
              (x₀ * (Real.exp (δ * t) * (δ * 1)), 0) := by
            apply Prod.ext
            · simp [CL_esc, ΔA, ξ, ContinuousLoop.perturb, scalarContLoop,
                ContinuousLoop.loopStepCLM, ContinuousLoop.loopInputCLM]
              ring
            · exact Subsingleton.elim _ _
          rw [hrhs]
          exact hdProd }
    have hErr : ∀ t : ℝ,
        continuousRunError CL_esc (0 : ℝ →L[ℝ] ℝ) (fun _ : ℝ => (0 : ℝ)) ξ t =
          x₀ * Real.exp (δ * t) :=
      fun t => by
        simp [CL_esc, ξ, ContinuousLoop.perturb, scalarContLoop, continuousRunError]
    have hGrow : Tendsto (continuousRunError CL_esc (0 : ℝ →L[ℝ] ℝ) (fun _ : ℝ => (0 : ℝ)) ξ)
        atTop atTop := by
      have hFun : continuousRunError CL_esc (0 : ℝ →L[ℝ] ℝ) (fun _ : ℝ => (0 : ℝ)) ξ =
          fun t => x₀ * Real.exp (δ * t) := funext hErr
      rw [hFun]
      exact (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hδ)).const_mul_atTop hx₀
    exact ⟨hRun, hErr, hGrow⟩
  exact ⟨hLyap, hBdy, hEsc⟩

end CountermodelWalls

end RobustInternalModelStability
