import RobustInternalModelStability.DiscreteStability
import OperationalSpace.ContinuousDissipative
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
# Perturbation-Robust Internal Model Regulation (Discrete Neumann Series & Continuous Grönwall)

Proves Pillar B1 and Pillar B2 of `RobustInternalModelStability`:

- **Pillar B1 (`discrete_francis_wonham_perturbation_robustness`):**
  In Banach plant and controller spaces `[CompleteSpace P] [CompleteSpace V]`, given a nominal
  `ContractingMetric` on `CL.loopStepCLM`, an exosystem left-inverse `S_inv` with growth bound
  `‖S_inv ^ n‖ ≤ C_S * r ^ n`, and `CarriesInternalModel CL.F CL.G S`: for ANY plant perturbation
  `(ΔA, ΔB, ΔC)` inside the quantitative stability margin
  `pertMargin < (c₁ / c₂) * (1 - ρ₀)` with `(ρ₀ + (c₂ / c₁) * pertMargin) * r < 1`,
  the perturbed loop step retains a `ContractingMetric` with rate `ρ' < 1`, the absolutely
  convergent Neumann series `∑' n, (M' ^ n).comp (N'.comp (S_inv ^ (n + 1)))` solves the
  perturbed Sylvester equation without assuming perturbed nonresonance, `CarriesInternalModel`
  forces zero error on that invariant course (`RegulatedCourse`), and every run converges
  exponentially to the perturbed regulated course with `runError → 0`.

- **Pillar B2 (`continuous_francis_wonham_perturbation_robustness`,
  `continuous_step_nonresonant_of_hurwitz`, `continuous_constant_disturbance_francis_wonham`):**
  For continuous-time runs `IsContinuousRun`, an inner-product Lyapunov map `T : (P × V) →L[ℝ] H`
  with decay rate `α₀ > 0` survives every plant perturbation satisfying
  `pertMargin < (c₁ / c₂) * α₀` with perturbed decay rate `α' = α₀ - (c₂ / c₁) * pertMargin > 0`.
  Applying `OperationalSpace.ContinuousDissipative.storage_le_gronwallBound` yields exponential
  state convergence `‖δ t‖ ≤ (c₂ / c₁) * ‖δ 0‖ * exp (-α' * t)` and `continuousRunError → 0`
  around any perturbed `RegulatedCourse`. In finite dimensions, Hurwitz stability implies
  `Nonresonant M' 0` (`continuous_step_nonresonant_of_hurwitz`); combining that nonresonance
  explicitly with `CarriesInternalModel CL.F CL.G 0` (never claiming Hurwitz stability alone
  yields regulation) furnishes a perturbed `RegulatedCourse` and exponential regulation
  automatically for all constant-disturbance couplings `S = 0`
  (`continuous_constant_disturbance_francis_wonham`).

Scope & Limitations:
- Discrete Pillar B1 requires a bounded left-inverse `S_inv` of the exosystem step `S` with
  growth rate `r` dominated by the perturbed contraction rate (`ρ' * r < 1`), covering neutral
  rotations (`r = 1`), constant exosystems (`S = I, r = 1`), and unstable-exosystem regimes
  within the product margin.
- Continuous Pillar B2's automatic Sylvester-existence theorem specializes to finite-dimensional
  constant disturbances `S = 0` paired explicitly with `CarriesInternalModel F G 0`; for general
  continuous exosystems `S ≠ 0`, `continuous_francis_wonham_perturbation_robustness` states the
  exact stability & convergence conclusion given the perturbed `RegulatedCourse`.
-/

namespace RobustInternalModelStability

open Becoming.RobustInternalModel
open Filter Set

section DiscreteNeumann

variable {W Q : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- General term `(M ^ n).comp (N.comp (S_inv ^ (n + 1)))` of the discrete Sylvester Neumann series. -/
noncomputable def neumannTerm (M : Q →L[ℝ] Q) (S_inv : W →L[ℝ] W) (N : W →L[ℝ] Q)
    (n : ℕ) : W →L[ℝ] Q :=
  (M ^ n).comp (N.comp (S_inv ^ (n + 1)))

/-- Neumann-series candidate solution `∑' n, (M ^ n).comp (N.comp (S_inv ^ (n + 1)))` of the
discrete Sylvester equation `X ∘L S = M ∘L X + N`. -/
noncomputable def neumannSylvester (M : Q →L[ℝ] Q) (S_inv : W →L[ℝ] W)
    (N : W →L[ℝ] Q) : W →L[ℝ] Q :=
  ∑' n : ℕ, neumannTerm M S_inv N n

/-- Under a `ContractingMetric` on `M` with rate `ρ`, bounded `S_inv`-power growth `C_S * r ^ n`,
and `ρ * r < 1` in a complete codomain `Q`, the Neumann series is absolutely summable in
operator norm. -/
theorem summable_neumannTerm [CompleteSpace Q]
    (M : Q →L[ℝ] Q) (S_inv : W →L[ℝ] W) (N : W →L[ℝ] Q)
    {q : Q → ℝ} {c₁ c₂ ρ C_S r : ℝ}
    (hMet : ContractingMetric M q c₁ c₂ ρ)
    (hr : 0 ≤ r)
    (hS_bound : ∀ n : ℕ, ‖S_inv ^ n‖ ≤ C_S * r ^ n)
    (hProd : ρ * r < 1) :
    Summable (neumannTerm M S_inv N) := by
  have hρr_nonneg : 0 ≤ ρ * r := mul_nonneg hMet.rho_nonneg hr
  let coeff : ℝ := (c₂ / c₁) * ‖N‖ * C_S * r
  have hGeom : Summable (fun n : ℕ => coeff * (ρ * r) ^ n) :=
    (summable_geometric_of_lt_one hρr_nonneg hProd).mul_left coeff
  refine Summable.of_norm_bounded hGeom fun n => ?_
  have h1 : ‖(M ^ n).comp (N.comp (S_inv ^ (n + 1)))‖ ≤ ‖M ^ n‖ * ‖N.comp (S_inv ^ (n + 1))‖ :=
    ContinuousLinearMap.opNorm_comp_le _ _
  have h2 : ‖N.comp (S_inv ^ (n + 1))‖ ≤ ‖N‖ * ‖S_inv ^ (n + 1)‖ :=
    ContinuousLinearMap.opNorm_comp_le _ _
  have hM : ‖M ^ n‖ ≤ (c₂ / c₁) * ρ ^ n := hMet.opNorm_pow_le n
  have hS : ‖S_inv ^ (n + 1)‖ ≤ C_S * r ^ (n + 1) := hS_bound (n + 1)
  have hNS : ‖N.comp (S_inv ^ (n + 1))‖ ≤ ‖N‖ * (C_S * r ^ (n + 1)) :=
    le_trans h2 (mul_le_mul_of_nonneg_left hS (norm_nonneg N))
  have hM_nonneg : 0 ≤ (c₂ / c₁) * ρ ^ n :=
    mul_nonneg (div_nonneg hMet.c₂_pos.le hMet.c₁_pos.le) (pow_nonneg hMet.rho_nonneg n)
  calc ‖neumannTerm M S_inv N n‖
      ≤ ‖M ^ n‖ * ‖N.comp (S_inv ^ (n + 1))‖ := h1
    _ ≤ ((c₂ / c₁) * ρ ^ n) * (‖N‖ * (C_S * r ^ (n + 1))) :=
        mul_le_mul hM hNS (norm_nonneg _) hM_nonneg
    _ = coeff * (ρ * r) ^ n := by
        dsimp only [coeff]
        rw [pow_succ, mul_pow]
        ring

/-- The Neumann series `neumannSylvester M S_inv N` is a bounded linear solution of the
operator Sylvester equation `X.comp S = M.comp X + N`. -/
theorem neumannSylvester_solves [CompleteSpace Q]
    (M : Q →L[ℝ] Q) (S S_inv : W →L[ℝ] W) (N : W →L[ℝ] Q)
    {q : Q → ℝ} {c₁ c₂ ρ C_S r : ℝ}
    (hS_inv : S_inv.comp S = ContinuousLinearMap.id ℝ W)
    (hMet : ContractingMetric M q c₁ c₂ ρ)
    (hr : 0 ≤ r)
    (hS_bound : ∀ n : ℕ, ‖S_inv ^ n‖ ≤ C_S * r ^ n)
    (hProd : ρ * r < 1) :
    (neumannSylvester M S_inv N).comp S = M.comp (neumannSylvester M S_inv N) + N := by
  have hSum : Summable (neumannTerm M S_inv N) :=
    summable_neumannTerm M S_inv N hMet hr hS_bound hProd
  have hS_pow : ∀ n : ℕ, (S_inv ^ (n + 1)).comp S = S_inv ^ n := by
    intro n
    rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc, hS_inv,
      ContinuousLinearMap.comp_id]
  have hTermComp : ∀ n : ℕ,
      (neumannTerm M S_inv N n).comp S = (M ^ n).comp (N.comp (S_inv ^ n)) := by
    intro n
    dsimp only [neumannTerm]
    rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hS_pow n]
  have hZero : (neumannTerm M S_inv N 0).comp S = N := by
    rw [hTermComp 0, pow_zero, pow_zero]
    simp only [ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  have hSucc : ∀ n : ℕ,
      (neumannTerm M S_inv N (n + 1)).comp S = M.comp (neumannTerm M S_inv N n) := by
    intro n
    rw [hTermComp (n + 1), pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
    rfl
  let preS : (W →L[ℝ] Q) →L[ℝ] (W →L[ℝ] Q) :=
    (ContinuousLinearMap.compL ℝ W W Q).flip S
  let postM : (W →L[ℝ] Q) →L[ℝ] (W →L[ℝ] Q) :=
    ContinuousLinearMap.compL ℝ W Q Q M
  have hSumPre : Summable (fun n : ℕ => preS (neumannTerm M S_inv N n)) :=
    preS.summable hSum
  calc (neumannSylvester M S_inv N).comp S
      = preS (∑' n : ℕ, neumannTerm M S_inv N n) := rfl
    _ = ∑' n : ℕ, preS (neumannTerm M S_inv N n) := preS.map_tsum hSum
    _ = preS (neumannTerm M S_inv N 0) +
          ∑' n : ℕ, preS (neumannTerm M S_inv N (n + 1)) := hSumPre.tsum_eq_zero_add
    _ = N + ∑' n : ℕ, postM (neumannTerm M S_inv N n) := by
        rw [show preS (neumannTerm M S_inv N 0) = N from hZero]
        congr 1
        exact tsum_congr fun n => hSucc n
    _ = N + postM (∑' n : ℕ, neumannTerm M S_inv N n) := by
        rw [postM.map_tsum hSum]
    _ = M.comp (neumannSylvester M S_inv N) + N := add_comm N _

end DiscreteNeumann

section PillarB1

variable {W P U Y V : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Pillar B1 (Discrete Francis–Wonham Perturbation Robustness):**
In complete plant and controller normed spaces, a nominal `ContractingMetric` and an internal
model `CarriesInternalModel CL.F CL.G S` survive every plant perturbation `(ΔA, ΔB, ΔC)` inside
the certified margin `pertMargin < (c₁ / c₂) * (1 - ρ₀)` with `(ρ₀ + (c₂ / c₁) * pertMargin) * r < 1`:
without assuming perturbed nonresonance, the Neumann series furnishes a bounded perturbed
`RegulatedCourse` `(π', σ')`, and every run of the perturbed loop converges exponentially to it
with `runError → 0`. -/
theorem discrete_francis_wonham_perturbation_robustness
    [CompleteSpace P] [CompleteSpace V]
    (CL : ContinuousLoop P U Y V)
    (S S_inv : W →L[ℝ] W)
    {q : (P × V) → ℝ} {c₁ c₂ ρ₀ C_S r : ℝ}
    (hS_inv : S_inv.comp S = ContinuousLinearMap.id ℝ W)
    (hr : 0 ≤ r)
    (hS_bound : ∀ n : ℕ, ‖S_inv ^ n‖ ≤ C_S * r ^ n)
    (hModel : CarriesInternalModel CL.F.toLinearMap CL.G.toLinearMap S.toLinearMap)
    (hMet : ContractingMetric CL.loopStepCLM q c₁ c₂ ρ₀)
    (ΔA : P →L[ℝ] P) (ΔB : U →L[ℝ] P) (ΔC : P →L[ℝ] Y)
    (hMargin : CL.pertMargin ΔA ΔB ΔC < (c₁ / c₂) * (1 - ρ₀))
    (hRhoR : (ρ₀ + (c₂ / c₁) * CL.pertMargin ΔA ΔB ΔC) * r < 1)
    (E : W →L[ℝ] P) (D : W →L[ℝ] Y) :
    let CL' := CL.perturb ΔA ΔB ΔC
    let ρ' := ρ₀ + (c₂ / c₁) * CL.pertMargin ΔA ΔB ΔC
    ContractingMetric CL'.loopStepCLM q c₁ c₂ ρ' ∧
    ∃ (π' : W →L[ℝ] P) (σ' : W →L[ℝ] V),
      RegulatedCourse CL'.toLoop S.toLinearMap E.toLinearMap D.toLinearMap
        π'.toLinearMap σ'.toLinearMap ∧
      ∀ (w : W) (ξ : ℕ → P × V),
        IsRun CL'.toLoop S.toLinearMap E.toLinearMap D.toLinearMap w ξ →
          (∀ t : ℕ, ‖ξ t - (π' ((S ^ t) w), σ' ((S ^ t) w))‖ ≤
              (c₂ / c₁) * ρ' ^ t * ‖ξ 0 - (π' w, σ' w)‖) ∧
          (∀ t : ℕ, ‖runError CL'.toLoop S.toLinearMap D.toLinearMap w ξ t‖ ≤
              ‖CL'.C‖ * (c₂ / c₁) * ρ' ^ t * ‖ξ 0 - (π' w, σ' w)‖) ∧
          Tendsto (fun t : ℕ => ξ t - (π' ((S ^ t) w), σ' ((S ^ t) w))) atTop (nhds 0) ∧
          Tendsto (fun t : ℕ => runError CL'.toLoop S.toLinearMap D.toLinearMap w ξ t)
            atTop (nhds 0) := by
  intro CL' ρ'
  have hMet' : ContractingMetric CL'.loopStepCLM q c₁ c₂ ρ' :=
    hMet.perturb_of_le (CL.opNorm_loopStepCLM_perturb_sub_le ΔA ΔB ΔC) hMargin
  let N' : W →L[ℝ] (P × V) := CL'.loopInputCLM E D
  let X' : W →L[ℝ] (P × V) := neumannSylvester CL'.loopStepCLM S_inv N'
  have hSylvCLM : X'.comp S = CL'.loopStepCLM.comp X' + N' :=
    neumannSylvester_solves CL'.loopStepCLM S S_inv N' hS_inv hMet' hr hS_bound hRhoR
  have hInv : InvariantCourse CL'.toLoop S.toLinearMap E.toLinearMap D.toLinearMap
      X'.toLinearMap := by
    unfold InvariantCourse
    rw [← CL'.loopStepCLM_toLinearMap, ← CL'.loopInputCLM_toLinearMap E D]
    exact LinearMap.ext fun w => congrArg (fun f : W →L[ℝ] P × V => f w) hSylvCLM
  obtain ⟨hPlant, hCtrl⟩ := invariantCourse_iff.mp hInv
  let π' : W →L[ℝ] P := (ContinuousLinearMap.fst ℝ P V).comp X'
  let σ' : W →L[ℝ] V := (ContinuousLinearMap.snd ℝ P V).comp X'
  have hπ' : π'.toLinearMap = LinearMap.fst ℝ P V ∘ₗ X'.toLinearMap := rfl
  have hσ' : σ'.toLinearMap = LinearMap.snd ℝ P V ∘ₗ X'.toLinearMap := rfl
  rw [← hπ', ← hσ'] at hPlant hCtrl
  have hErr : CL'.toLoop.C ∘ₗ π'.toLinearMap + D.toLinearMap = 0 :=
    hModel σ'.toLinearMap (CL'.toLoop.C ∘ₗ π'.toLinearMap + D.toLinearMap) hCtrl
  have hReg : RegulatedCourse CL'.toLoop S.toLinearMap E.toLinearMap D.toLinearMap
      π'.toLinearMap σ'.toLinearMap :=
    ⟨hPlant, hCtrl, hErr⟩
  refine ⟨hMet', π', σ', hReg, ?_⟩
  intro w ξ hRun
  have hConv := exponential_convergence_to_regulated_course
    CL' S.toLinearMap E.toLinearMap D.toLinearMap π'.toLinearMap σ'.toLinearMap
    hReg hMet' w ξ hRun
  have hPowEq : ∀ t : ℕ, (S.toLinearMap ^ t) w = (S ^ t) w := fun t => by
    rw [← ContinuousLinearMap.coe_pow]
    rfl
  simpa only [hPowEq] using hConv

end PillarB1

section ContinuousSetup

variable {W P U Y V H : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Continuous-time exosystem trajectory `w'(t) = S (w t)` on `[0, ∞)` (continuous on every
compact `[0, T]` with right derivative `S (w t)` at every `t ≥ 0`). -/
structure IsContinuousExo (S : W →L[ℝ] W) (w : ℝ → W) : Prop where
  continuousOn : ∀ T : ℝ, 0 ≤ T → ContinuousOn w (Icc 0 T)
  derivRight : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt w (S (w t)) (Ici t) t

/-- Continuous-time forced closed-loop trajectory `ξ'(t) = M (ξ t) + N (w t)` on `[0, ∞)`
driven by an exosystem trajectory `w`. -/
structure IsContinuousRun (CL : ContinuousLoop P U Y V) (S : W →L[ℝ] W)
    (E : W →L[ℝ] P) (D : W →L[ℝ] Y) (w : ℝ → W) (ξ : ℝ → P × V) : Prop where
  exo : IsContinuousExo S w
  continuousOn : ∀ T : ℝ, 0 ≤ T → ContinuousOn ξ (Icc 0 T)
  derivRight : ∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt ξ (CL.loopStepCLM (ξ t) + CL.loopInputCLM E D (w t)) (Ici t) t

/-- Observed continuous-time tracking error `C (ξ t).1 + D (w t)`. -/
def continuousRunError (CL : ContinuousLoop P U Y V) (D : W →L[ℝ] Y)
    (w : ℝ → W) (ξ : ℝ → P × V) (t : ℝ) : Y :=
  CL.C (ξ t).1 + D (w t)

/-- Inner-product quadratic Lyapunov witness `V(z) = ‖T z‖ ^ 2` into a real inner product
space `H`, certifying Hurwitz dissipativity `⟪T z, T (M z)⟫_ℝ ≤ -α * ‖T z‖ ^ 2` with
strict norm-equivalence `0 < c₁`, `c₁ * ‖z‖ ≤ ‖T z‖ ≤ c₂ * ‖z‖`. -/
structure InnerLyapunov {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : E →L[ℝ] E) (T : E →L[ℝ] H) (c₁ c₂ α : ℝ) : Prop where
  c₁_pos : 0 < c₁
  c₂_pos : 0 < c₂
  alpha_pos : 0 < α
  lower : ∀ z, c₁ * ‖z‖ ≤ ‖T z‖
  upper : ∀ z, ‖T z‖ ≤ c₂ * ‖z‖
  diss : ∀ z, inner ℝ (T z) (T (M z)) ≤ -α * ‖T z‖ ^ 2

/-- Any operator admitting an `InnerLyapunov` witness is injective (no zero eigenvalue). -/
theorem InnerLyapunov.injective {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M : E →L[ℝ] E} {T : E →L[ℝ] H} {c₁ c₂ α : ℝ}
    (h : InnerLyapunov M T c₁ c₂ α) :
    Function.Injective M := by
  intro z₁ z₂ heq
  have hsub : M (z₁ - z₂) = 0 := by
    rw [map_sub, heq, sub_self]
  have hdiss := h.diss (z₁ - z₂)
  rw [hsub, map_zero, inner_zero_right] at hdiss
  have hTz_sq : ‖T (z₁ - z₂)‖ ^ 2 ≤ 0 := by
    nlinarith [h.alpha_pos, sq_nonneg ‖T (z₁ - z₂)‖]
  have hTz_zero : ‖T (z₁ - z₂)‖ = 0 := by
    nlinarith [sq_nonneg ‖T (z₁ - z₂)‖, norm_nonneg (T (z₁ - z₂))]
  have hz_le : c₁ * ‖z₁ - z₂‖ ≤ 0 := hTz_zero ▸ h.lower (z₁ - z₂)
  have hz_zero : ‖z₁ - z₂‖ = 0 := by
    nlinarith [h.c₁_pos, norm_nonneg (z₁ - z₂)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz_zero)

/-- Quantitative robustness of `InnerLyapunov` under additive operator perturbations bounded
by `m < (c₁ / c₂) * α₀`, retaining strict decay rate `α₀ - (c₂ / c₁) * m > 0`. -/
theorem InnerLyapunov.perturb_of_le {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M M' : E →L[ℝ] E} {T : E →L[ℝ] H} {c₁ c₂ α₀ m : ℝ}
    (h : InnerLyapunov M T c₁ c₂ α₀) (hnorm : ‖M' - M‖ ≤ m)
    (hm : m < (c₁ / c₂) * α₀) :
    InnerLyapunov M' T c₁ c₂ (α₀ - (c₂ / c₁) * m) := by
  have hm_nonneg : 0 ≤ m := le_trans (norm_nonneg _) hnorm
  have hratio_pos : 0 < c₂ / c₁ := div_pos h.c₂_pos h.c₁_pos
  have hα'_pos : 0 < α₀ - (c₂ / c₁) * m := by
    have hmul : (c₂ / c₁) * m < (c₂ / c₁) * ((c₁ / c₂) * α₀) :=
      mul_lt_mul_of_pos_left hm hratio_pos
    have hcancel : (c₂ / c₁) * ((c₁ / c₂) * α₀) = α₀ := by
      have hc1 : c₁ ≠ 0 := ne_of_gt h.c₁_pos
      have hc2 : c₂ ≠ 0 := ne_of_gt h.c₂_pos
      field_simp [hc1, hc2]
    linarith
  refine
    { c₁_pos := h.c₁_pos
      c₂_pos := h.c₂_pos
      alpha_pos := hα'_pos
      lower := h.lower
      upper := h.upper
      diss := fun z => ?_ }
  have hsplit : M' z = M z + (M' - M) z := by
    rw [ContinuousLinearMap.sub_apply]
    abel
  have hTpert : ‖T ((M' - M) z)‖ ≤ (c₂ / c₁) * m * ‖T z‖ := by
    have h1 : ‖T ((M' - M) z)‖ ≤ c₂ * (m * ‖z‖) :=
      calc ‖T ((M' - M) z)‖
          ≤ c₂ * ‖(M' - M) z‖ := h.upper _
        _ ≤ c₂ * (‖M' - M‖ * ‖z‖) :=
            mul_le_mul_of_nonneg_left ((M' - M).le_opNorm z) h.c₂_pos.le
        _ ≤ c₂ * (m * ‖z‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hnorm (norm_nonneg z))
              h.c₂_pos.le
    have h2 : c₂ * (m * ‖z‖) = (c₂ / c₁) * m * (c₁ * ‖z‖) := by
      have hc1 : c₁ ≠ 0 := ne_of_gt h.c₁_pos
      field_simp [hc1]
    calc ‖T ((M' - M) z)‖
        ≤ (c₂ / c₁) * m * (c₁ * ‖z‖) := h2 ▸ h1
      _ ≤ (c₂ / c₁) * m * ‖T z‖ :=
          mul_le_mul_of_nonneg_left (h.lower z) (mul_nonneg hratio_pos.le hm_nonneg)
  have hInnerSplit :
      inner ℝ (T z) (T (M' z)) =
        inner ℝ (T z) (T (M z)) + inner ℝ (T z) (T ((M' - M) z)) := by
    rw [hsplit, map_add, inner_add_right]
  have hCS : inner ℝ (T z) (T ((M' - M) z)) ≤ (c₂ / c₁) * m * ‖T z‖ ^ 2 :=
    calc inner ℝ (T z) (T ((M' - M) z))
        ≤ ‖T z‖ * ‖T ((M' - M) z)‖ := real_inner_le_norm _ _
      _ ≤ ‖T z‖ * ((c₂ / c₁) * m * ‖T z‖) :=
          mul_le_mul_of_nonneg_left hTpert (norm_nonneg (T z))
      _ = (c₂ / c₁) * m * ‖T z‖ ^ 2 := by ring
  linarith [h.diss z]

/-- Continuous-time exponential convergence around a bounded `RegulatedCourse` via
`OperationalSpace.ContinuousDissipative.storage_le_gronwallBound`. -/
theorem continuous_exponential_convergence
    (CL : ContinuousLoop P U Y V) (S : W →L[ℝ] W)
    (E : W →L[ℝ] P) (D : W →L[ℝ] Y) (π : W →L[ℝ] P) (σ : W →L[ℝ] V)
    {T : (P × V) →L[ℝ] H} {c₁ c₂ α : ℝ}
    (hReg : RegulatedCourse CL.toLoop S.toLinearMap E.toLinearMap D.toLinearMap
      π.toLinearMap σ.toLinearMap)
    (hLyap : InnerLyapunov CL.loopStepCLM T c₁ c₂ α)
    (w : ℝ → W) (ξ : ℝ → P × V) (hRun : IsContinuousRun CL S E D w ξ) :
    (∀ t : ℝ, 0 ≤ t →
        ‖ξ t - (π (w t), σ (w t))‖ ≤
          (c₂ / c₁) * ‖ξ 0 - (π (w 0), σ (w 0))‖ * Real.exp (-α * t)) ∧
    (∀ t : ℝ, 0 ≤ t →
        ‖continuousRunError CL D w ξ t‖ ≤
          ‖CL.C‖ * (c₂ / c₁) * ‖ξ 0 - (π (w 0), σ (w 0))‖ * Real.exp (-α * t)) ∧
    Tendsto (fun t : ℝ => ξ t - (π (w t), σ (w t))) atTop (nhds 0) ∧
    Tendsto (fun t : ℝ => continuousRunError CL D w ξ t) atTop (nhds 0) := by
  let X : W →L[ℝ] (P × V) := π.prod σ
  have hfstX : LinearMap.fst ℝ P V ∘ₗ X.toLinearMap = π.toLinearMap :=
    LinearMap.ext fun _ => rfl
  have hsndX : LinearMap.snd ℝ P V ∘ₗ X.toLinearMap = σ.toLinearMap :=
    LinearMap.ext fun _ => rfl
  have hInv : ∀ u : W, X (S u) = CL.loopStepCLM (X u) + CL.loopInputCLM E D u := by
    intro u
    have hInvLin : InvariantCourse CL.toLoop S.toLinearMap E.toLinearMap D.toLinearMap
        X.toLinearMap := by
      have hIff := invariantCourse_iff (L := CL.toLoop) (S := S.toLinearMap)
        (E := E.toLinearMap) (D := D.toLinearMap) (X := X.toLinearMap)
      refine hIff.mpr ?_
      rw [hfstX, hsndX]
      exact ⟨hReg.plant, hReg.controller⟩
    have hu := LinearMap.congr_fun hInvLin u
    rw [← CL.loopStepCLM_toLinearMap, ← CL.loopInputCLM_toLinearMap E D] at hu
    exact hu
  let δ : ℝ → P × V := fun t => ξ t - X (w t)
  have hδ_cont : ∀ T_end : ℝ, 0 ≤ T_end → ContinuousOn δ (Icc 0 T_end) := fun T_end hT =>
    (hRun.continuousOn T_end hT).sub (X.continuous.comp_continuousOn (hRun.exo.continuousOn T_end hT))
  have hδ_deriv : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt δ (CL.loopStepCLM (δ t)) (Ici t) t := by
    intro t ht
    have hXw : HasDerivWithinAt (fun s => X (w s)) (X (S (w t))) (Ici t) t :=
      X.hasFDerivAt.comp_hasDerivWithinAt t (hRun.exo.derivRight t ht)
    have hsub := (hRun.derivRight t ht).sub hXw
    have hEq : CL.loopStepCLM (ξ t) + CL.loopInputCLM E D (w t) - X (S (w t)) =
        CL.loopStepCLM (δ t) := by
      rw [hInv (w t)]
      change CL.loopStepCLM (ξ t) + CL.loopInputCLM E D (w t) -
          (CL.loopStepCLM (X (w t)) + CL.loopInputCLM E D (w t)) =
        CL.loopStepCLM (ξ t - X (w t))
      rw [map_sub]
      abel
    rwa [hEq] at hsub
  let Vfn : ℝ → ℝ := fun t => ‖T (δ t)‖ ^ 2
  have hState : ∀ t : ℝ, 0 ≤ t →
      ‖δ t‖ ≤ (c₂ / c₁) * ‖δ 0‖ * Real.exp (-α * t) := by
    intro t ht
    have hVcont : ContinuousOn Vfn (Icc 0 t) :=
      ((T.continuous.comp_continuousOn (hδ_cont t ht)).norm).pow 2
    have hVderiv : ∀ s ∈ Ico 0 t,
        HasDerivWithinAt Vfn (2 * inner ℝ (T (δ s)) (T (CL.loopStepCLM (δ s)))) (Ici s) s := by
      intro s hs
      have hTδ : HasDerivWithinAt (fun u => T (δ u)) (T (CL.loopStepCLM (δ s))) (Ici s) s :=
        T.hasFDerivAt.comp_hasDerivWithinAt s (hδ_deriv s hs.1)
      exact hTδ.norm_sq
    have hVflow : ∀ s ∈ Ico 0 t,
        2 * inner ℝ (T (δ s)) (T (CL.loopStepCLM (δ s))) ≤ (-2 * α) * Vfn s + 0 := by
      intro s _
      have hd := hLyap.diss (δ s)
      dsimp only [Vfn]
      linarith
    have hGron := OperationalSpace.ContinuousDissipative.storage_le_gronwallBound
      hVcont hVderiv hVflow t ⟨ht, le_rfl⟩
    rw [sub_zero, gronwallBound_ε0] at hGron
    have hExpSq : Real.exp ((-2 * α) * t) = (Real.exp (-α * t)) ^ 2 := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    have hSqLe : (c₁ * ‖δ t‖) ^ 2 ≤ (c₂ * ‖δ 0‖ * Real.exp (-α * t)) ^ 2 := by
      have h1 : (c₁ * ‖δ t‖) ^ 2 ≤ Vfn t := by
        dsimp only [Vfn]
        have hlo := hLyap.lower (δ t)
        have hnonneg : 0 ≤ c₁ * ‖δ t‖ := mul_nonneg hLyap.c₁_pos.le (norm_nonneg (δ t))
        nlinarith
      have h2 : Vfn 0 ≤ (c₂ * ‖δ 0‖) ^ 2 := by
        dsimp only [Vfn]
        have hup := hLyap.upper (δ 0)
        have hnonneg : 0 ≤ ‖T (δ 0)‖ := norm_nonneg _
        nlinarith
      have h3 : Vfn t ≤ (c₂ * ‖δ 0‖) ^ 2 * Real.exp ((-2 * α) * t) :=
        le_trans hGron (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
      have h4 : (c₂ * ‖δ 0‖) ^ 2 * Real.exp ((-2 * α) * t) =
          (c₂ * ‖δ 0‖ * Real.exp (-α * t)) ^ 2 := by
        rw [hExpSq]
        ring
      linarith
    have hLHS_nonneg : 0 ≤ c₁ * ‖δ t‖ := mul_nonneg hLyap.c₁_pos.le (norm_nonneg _)
    have hRHS_nonneg : 0 ≤ c₂ * ‖δ 0‖ * Real.exp (-α * t) :=
      mul_nonneg (mul_nonneg hLyap.c₂_pos.le (norm_nonneg _)) (Real.exp_pos _).le
    have hLin : c₁ * ‖δ t‖ ≤ c₂ * ‖δ 0‖ * Real.exp (-α * t) := by
      nlinarith
    have hDiv : ‖δ t‖ ≤ (c₂ * ‖δ 0‖ * Real.exp (-α * t)) / c₁ :=
      (le_div_iff₀ hLyap.c₁_pos).mpr (by linarith)
    calc ‖δ t‖
        ≤ (c₂ * ‖δ 0‖ * Real.exp (-α * t)) / c₁ := hDiv
      _ = (c₂ / c₁) * ‖δ 0‖ * Real.exp (-α * t) := by ring
  have hErr : ∀ t : ℝ, 0 ≤ t →
      ‖continuousRunError CL D w ξ t‖ ≤
        ‖CL.C‖ * (c₂ / c₁) * ‖δ 0‖ * Real.exp (-α * t) := by
    intro t ht
    have herr := LinearMap.congr_fun hReg.error (w t)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at herr
    have hrunEq : continuousRunError CL D w ξ t = CL.C (δ t).1 := by
      change CL.C (ξ t).1 + D (w t) = CL.C ((ξ t).1 - π (w t))
      have hzero : CL.C (π (w t)) + D (w t) = 0 := herr
      calc CL.C (ξ t).1 + D (w t)
          = CL.C (ξ t).1 + D (w t) - (CL.C (π (w t)) + D (w t)) := by rw [hzero, sub_zero]
        _ = CL.C (ξ t).1 - CL.C (π (w t)) := by abel
        _ = CL.C ((ξ t).1 - π (w t)) := (map_sub CL.C _ _).symm
    have hfst : ‖(δ t).1‖ ≤ ‖δ t‖ := by
      rw [Prod.norm_def]
      exact le_max_left _ _
    rw [hrunEq]
    calc ‖CL.C (δ t).1‖
        ≤ ‖CL.C‖ * ‖(δ t).1‖ := CL.C.le_opNorm _
      _ ≤ ‖CL.C‖ * ‖δ t‖ := mul_le_mul_of_nonneg_left hfst (norm_nonneg CL.C)
      _ ≤ ‖CL.C‖ * ((c₂ / c₁) * ‖δ 0‖ * Real.exp (-α * t)) :=
          mul_le_mul_of_nonneg_left (hState t ht) (norm_nonneg CL.C)
      _ = ‖CL.C‖ * (c₂ / c₁) * ‖δ 0‖ * Real.exp (-α * t) := by ring
  have hExpZero : Tendsto (fun t : ℝ => Real.exp (-α * t)) atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.exp (-(α * t))) atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hLyap.alpha_pos)
    exact h1.congr fun t => by rw [neg_mul]
  have hStateZero : Tendsto δ atTop (nhds 0) := by
    refine squeeze_zero_norm'
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => hState t ht) ?_
    simpa [mul_zero] using hExpZero.const_mul ((c₂ / c₁) * ‖δ 0‖)
  have hErrZero : Tendsto (fun t : ℝ => continuousRunError CL D w ξ t) atTop (nhds 0) := by
    refine squeeze_zero_norm'
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => hErr t ht) ?_
    have hlim : Tendsto (fun t : ℝ => (‖CL.C‖ * (c₂ / c₁) * ‖δ 0‖) * Real.exp (-α * t))
        atTop (nhds ((‖CL.C‖ * (c₂ / c₁) * ‖δ 0‖) * 0)) :=
      hExpZero.const_mul (‖CL.C‖ * (c₂ / c₁) * ‖δ 0‖)
    simpa [mul_zero, mul_assoc] using hlim
  exact ⟨hState, hErr, hStateZero, hErrZero⟩

/-- **Pillar B2a (Continuous-Time Perturbation Robustness via Grönwall):**
Under an inner-product Lyapunov witness `InnerLyapunov CL.loopStepCLM T c₁ c₂ α₀`, any plant
perturbation `(ΔA, ΔB, ΔC)` satisfying `CL.pertMargin ΔA ΔB ΔC < (c₁ / c₂) * α₀` preserves
Hurwitz stability with strict decay rate `α' = α₀ - (c₂ / c₁) * pertMargin > 0`. Given a
bounded perturbed `RegulatedCourse` `(π', σ')`, every continuous run converges exponentially to
`(π' (w t), σ' (w t))` and its tracking error decays exponentially to `0`. -/
theorem continuous_francis_wonham_perturbation_robustness
    (CL : ContinuousLoop P U Y V) (S : W →L[ℝ] W)
    {T : (P × V) →L[ℝ] H} {c₁ c₂ α₀ : ℝ}
    (hLyap : InnerLyapunov CL.loopStepCLM T c₁ c₂ α₀)
    (ΔA : P →L[ℝ] P) (ΔB : U →L[ℝ] P) (ΔC : P →L[ℝ] Y)
    (hMargin : CL.pertMargin ΔA ΔB ΔC < (c₁ / c₂) * α₀)
    (E : W →L[ℝ] P) (D : W →L[ℝ] Y)
    (π' : W →L[ℝ] P) (σ' : W →L[ℝ] V)
    (hReg' : RegulatedCourse (CL.perturb ΔA ΔB ΔC).toLoop
      S.toLinearMap E.toLinearMap D.toLinearMap π'.toLinearMap σ'.toLinearMap) :
    let CL' := CL.perturb ΔA ΔB ΔC
    let α' := α₀ - (c₂ / c₁) * CL.pertMargin ΔA ΔB ΔC
    InnerLyapunov CL'.loopStepCLM T c₁ c₂ α' ∧
    ∀ (w : ℝ → W) (ξ : ℝ → P × V),
      IsContinuousRun CL' S E D w ξ →
        (∀ t : ℝ, 0 ≤ t →
            ‖ξ t - (π' (w t), σ' (w t))‖ ≤
              (c₂ / c₁) * ‖ξ 0 - (π' (w 0), σ' (w 0))‖ * Real.exp (-α' * t)) ∧
        (∀ t : ℝ, 0 ≤ t →
            ‖continuousRunError CL' D w ξ t‖ ≤
              ‖CL'.C‖ * (c₂ / c₁) * ‖ξ 0 - (π' (w 0), σ' (w 0))‖ * Real.exp (-α' * t)) ∧
        Tendsto (fun t : ℝ => ξ t - (π' (w t), σ' (w t))) atTop (nhds 0) ∧
        Tendsto (fun t : ℝ => continuousRunError CL' D w ξ t) atTop (nhds 0) := by
  intro CL' α'
  have hLyap' : InnerLyapunov CL'.loopStepCLM T c₁ c₂ α' :=
    hLyap.perturb_of_le (CL.opNorm_loopStepCLM_perturb_sub_le ΔA ΔB ΔC) hMargin
  exact ⟨hLyap', fun w ξ hRun =>
    continuous_exponential_convergence CL' S E D π' σ' hReg' hLyap' w ξ hRun⟩

/-- **Pillar B2b (Finite-Dimensional Hurwitz Nonresonance at `S = 0`):**
On any finite-dimensional real normed space `Q`, an operator `M : Q →L[ℝ] Q` admitting an
`InnerLyapunov` witness is injective, so its minimal polynomial has nonzero constant term
(`LinearMap.minpoly_coeff_zero_of_injective`), certifying algebraic nonresonance
`Nonresonant M.toLinearMap 0` against every constant-disturbance exosystem `S = 0`. -/
theorem continuous_step_nonresonant_of_hurwitz {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (M : Q →L[ℝ] Q) {T : Q →L[ℝ] H} {c₁ c₂ α : ℝ}
    (hLyap : InnerLyapunov M T c₁ c₂ α) :
    Nonresonant M.toLinearMap (0 : Module.End ℝ W) := by
  have hInj : Function.Injective M.toLinearMap := hLyap.injective
  let a : Polynomial ℝ := minpoly ℝ M.toLinearMap
  have ha : Polynomial.aeval M.toLinearMap a = 0 := minpoly.aeval ℝ M.toLinearMap
  have hc0 : a.coeff 0 ≠ 0 := LinearMap.minpoly_coeff_zero_of_injective hInj
  let u : Polynomial ℝ := Polynomial.C (a.coeff 0)⁻¹
  refine ⟨a, u, ha, ?_⟩
  rw [map_mul, Polynomial.aeval_C, ← Polynomial.coeff_zero_eq_aeval_zero' a, ← map_mul,
    inv_mul_cancel₀ hc0, map_one]

/-- **Pillar B2c (Continuous-Time Constant-Disturbance Francis–Wonham Theorem):**
In finite-dimensional spaces, combining Hurwitz stability (`InnerLyapunov`), the quantitative
plant-perturbation margin `pertMargin < (c₁ / c₂) * α₀`, AND an explicit continuous-time
internal model `CarriesInternalModel CL.F CL.G 0` (Hurwitz stability alone gives only
nonresonance, never zero-error regulation!) automatically furnishes a bounded perturbed
`RegulatedCourse` for every coupling `(E, D)` and certifies exponential convergence of every
continuous run with `continuousRunError → 0`. -/
theorem continuous_constant_disturbance_francis_wonham
    [FiniteDimensional ℝ W] [FiniteDimensional ℝ P] [FiniteDimensional ℝ V]
    (CL : ContinuousLoop P U Y V)
    {T : (P × V) →L[ℝ] H} {c₁ c₂ α₀ : ℝ}
    (hModel : CarriesInternalModel CL.F.toLinearMap CL.G.toLinearMap (0 : Module.End ℝ W))
    (hLyap : InnerLyapunov CL.loopStepCLM T c₁ c₂ α₀)
    (ΔA : P →L[ℝ] P) (ΔB : U →L[ℝ] P) (ΔC : P →L[ℝ] Y)
    (hMargin : CL.pertMargin ΔA ΔB ΔC < (c₁ / c₂) * α₀)
    (E : W →L[ℝ] P) (D : W →L[ℝ] Y) :
    let CL' := CL.perturb ΔA ΔB ΔC
    let α' := α₀ - (c₂ / c₁) * CL.pertMargin ΔA ΔB ΔC
    InnerLyapunov CL'.loopStepCLM T c₁ c₂ α' ∧
    ∃ (π' : W →L[ℝ] P) (σ' : W →L[ℝ] V),
      RegulatedCourse CL'.toLoop (0 : Module.End ℝ W) E.toLinearMap D.toLinearMap
        π'.toLinearMap σ'.toLinearMap ∧
      ∀ (w : ℝ → W) (ξ : ℝ → P × V),
        IsContinuousRun CL' (0 : W →L[ℝ] W) E D w ξ →
          (∀ t : ℝ, 0 ≤ t →
              ‖ξ t - (π' (w t), σ' (w t))‖ ≤
                (c₂ / c₁) * ‖ξ 0 - (π' (w 0), σ' (w 0))‖ * Real.exp (-α' * t)) ∧
          (∀ t : ℝ, 0 ≤ t →
              ‖continuousRunError CL' D w ξ t‖ ≤
                ‖CL'.C‖ * (c₂ / c₁) * ‖ξ 0 - (π' (w 0), σ' (w 0))‖ * Real.exp (-α' * t)) ∧
          Tendsto (fun t : ℝ => ξ t - (π' (w t), σ' (w t))) atTop (nhds 0) ∧
          Tendsto (fun t : ℝ => continuousRunError CL' D w ξ t) atTop (nhds 0) := by
  intro CL' α'
  have hLyap' : InnerLyapunov CL'.loopStepCLM T c₁ c₂ α' :=
    hLyap.perturb_of_le (CL.opNorm_loopStepCLM_perturb_sub_le ΔA ΔB ΔC) hMargin
  have hNR : Nonresonant (loopStep CL'.toLoop) (0 : Module.End ℝ W) := by
    rw [← CL'.loopStepCLM_toLinearMap]
    exact continuous_step_nonresonant_of_hurwitz (W := W) CL'.loopStepCLM hLyap'
  have hRegEx : Regulates CL'.toLoop (0 : Module.End ℝ W) E.toLinearMap D.toLinearMap :=
    (regulates_all_iff_carries hNR).mpr hModel E.toLinearMap D.toLinearMap
  obtain ⟨π_lin, σ_lin, hReg_lin⟩ := hRegEx
  let π' : W →L[ℝ] P := LinearMap.toContinuousLinearMap π_lin
  let σ' : W →L[ℝ] V := LinearMap.toContinuousLinearMap σ_lin
  have hReg' : RegulatedCourse CL'.toLoop (0 : Module.End ℝ W) E.toLinearMap D.toLinearMap
      π'.toLinearMap σ'.toLinearMap := hReg_lin
  have hConv := continuous_francis_wonham_perturbation_robustness
    CL (0 : W →L[ℝ] W) hLyap ΔA ΔB ΔC hMargin E D π' σ' hReg'
  exact ⟨hLyap', π', σ', hReg', hConv.2⟩

end ContinuousSetup

end RobustInternalModelStability
