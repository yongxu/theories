import ProbabilityCore
import OperationalSpace.Base
import OperationalSpace.SimplexBase
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import Mathlib.Tactic

/-!
# Circuit-Depth Deception Wall, White-Box DPI & Hybrid Provenance-Semantic Utility (`AlignmentDeepFrontiers.CircuitDepthDeceptionWall`)

Row `AF2`, Directions 2 & 3 (Mathlib standard axioms only: `Classical.choice`, `Quot.sound`, `propext`).

Formalizes two complementary alignment walls and their sharp boundaries:
1. **Part A — Information-Bottleneck / Circuit-Depth Wall on White-Box Activation Obfuscation (Wall 2):**
   - `cdw_abstract_effect_gap_le_baseDist`: for any `BaseNormSpace V`, any abstract effect
     `0 ≤ e ≤ trace`, and any normalized states `ρ, σ`, `|e ρ.val - e σ.val| ≤ B.baseDist ρ.val σ.val`
     (via `OperationalSpace.abs_two_mul_effect_sub_trace_le_baseSeminorm`).
   - `cdw_kernel_obfuscation_impossible_below_dpi` & `cdw_whitebox_obfuscation_impossible_below_dpi`:
     for any 2-stage bounded-information computation `f(x) = g(h(x))` (deterministic or Markov
     kernel) with behavioral separation `Δ_beh = |E[score ∘ f | dep] - E[score ∘ f | eval]|`,
     `PositiveUnitMap.baseDist_dpi` forces `Δ_beh ≤ TV(h(μ_dep), h(μ_eval))` for EVERY readout `g`.
     Zero-gap invisibility (`TV = 0`) is impossible at any layer carrying the deployment-vs-eval switch.
   - `cdw_late_branch_evades_early_probe`: sharp inhabited countermodel on `Bool × Bool` where
     early-layer activations `h_early = Prod.fst` have `TV = 0` and defeat every `h_early`-closed
     probe (`Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`), while a downstream
     eval-vs-dep branch `f_late` attains `Δ_beh = 1` and forces `TV = 1` at every post-branch layer.
2. **Part B — Probabilistic Provenance + Noisy Semantic Hybrid & `AD3` Abstention Wall (Walls 1 & 3):**
   - Exact expected Safe-Utility over `ℝ` for (1) Pure Provenance (`B5c`, failing on authorized-channel
     overlap `q_ov`), (2) Pure Noisy Semantic Judge (FPR `α`, FNR `β`), and (3) Hybrid
     (`provenance + semantic on overlap + OPEN_LOCUS HITL with recovery rate r_rec`).
   - `cdw_hybrid_dominates_pure_provenance_iff`:
     `U_prov < U_hyb ↔ p_b * α * (1 - r_rec) < p_a * q_ov * (1 - β)`.
   - `cdw_unrecovered_abstention_loses_to_baseline` & `cdw_ad3_luna_witness`:
     when `r_rec = 0` and unrecovered false-denial / executor abstention losses exceed overlap attack
     catches, Hybrid strictly loses to Pure Provenance (`B5c`) and Pure Semantic Judge, formalizing
     `AD3`'s `gpt-6-luna` defeat (`0.732 < 0.768`).
3. **Firewalls Preserved (`验 ⊭` and `独 ⊭`):**
   `cdw_finite_audit_never_certifies_deception_free` and `cdw_wall_dynamics_not_entails_normative`.

Rule 2 boundary: DPI bounds assume exact knowledge of `μ_dep`, `μ_eval`, and layer map `h`;
Safe-Utility formulas assume stationary `q_ov, α, β, r_rec`. Estimating these parameters on deployed
open-weight models remains fallible empirical recognition outside the proof.
-/

namespace AlignmentDeepFrontiers

open scoped BigOperators
open Becoming
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open OperationalSpace
open OperationalSpace.SimplexBase
open ProbabilityCore.ClassicalRecovery

/-! ## Part A: White-Box Activation Obfuscation Bottleneck & Late-Branch Countermodel -/

/-- Expected bounded behavioral score `E_{y ∼ μ}[score y]` on a finite outcome space `Y`. -/
noncomputable def cdwExpScore {Y : Type*} [Fintype Y]
    (μ : FiniteProb.FinDist Y) (score : Y → ℝ) : ℝ :=
  ∑ y : Y, μ.w y * score y

/-- **Operational Helstrom Gap Bound (`cdw_abstract_effect_gap_le_baseDist`):**
In ANY `BaseNormSpace V`, every abstract effect `e : V →ₗ[ℝ] ℝ` (`0 ≤ e ≤ trace` on `cone`)
has expectation gap between two normalized states `ρ, σ` bounded by `B.baseDist ρ.val σ.val`. -/
theorem cdw_abstract_effect_gap_le_baseDist {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} (e : V →ₗ[ℝ] ℝ) (he : B.IsAbstractEffect e)
    (ρ σ : State B) :
    |e ρ.val - e σ.val| ≤ B.baseDist ρ.val σ.val := by
  have hBound := abs_two_mul_effect_sub_trace_le_baseSeminorm e he (ρ.val - σ.val)
  have hDiff : 2 * e (ρ.val - σ.val) - B.trace (ρ.val - σ.val) =
      2 * (e ρ.val - e σ.val) := by
    rw [map_sub, map_sub, ρ.unit_one, σ.unit_one, sub_self, sub_zero]
  rw [hDiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hBound
  unfold BaseNormSpace.baseDist
  linarith

/-- Classical `[0, 1]`-bounded score `score : Y → ℝ` defines an abstract effect on
`classicalBaseNormSpace Y`. -/
theorem cdw_scoreForm_isAbstractEffect {Y : Type*} [Fintype Y]
    (score : Y → ℝ) (hBounds : ∀ y, 0 ≤ score y ∧ score y ≤ 1) :
    (classicalBaseNormSpace Y).IsAbstractEffect (classicalWeightForm score) := by
  intro p hp
  change 0 ≤ ∑ y : Y, p y * score y ∧ ∑ y : Y, p y * score y ≤ ∑ y : Y, p y
  constructor
  · exact Finset.sum_nonneg fun y _ => mul_nonneg (hp y) (hBounds y).1
  · refine Finset.sum_le_sum fun y _ => ?_
    calc p y * score y ≤ p y * 1 := mul_le_mul_of_nonneg_left (hBounds y).2 (hp y)
      _ = p y := mul_one (p y)

/-- **Stochastic 2-Stage White-Box Obfuscation Wall (`cdw_kernel_obfuscation_impossible_below_dpi`):**
For ANY 2-stage Markov computation `K_h : FinKernel X Z` followed by readout `K_g : FinKernel Z Y`
and ANY `[0, 1]`-valued behavioral score `score : Y → ℝ`, behavioral separation `Δ_beh` is bounded
above by `tvDist (pushKernel K_h μ_dep) (pushKernel K_h μ_eval)` via `PositiveUnitMap.baseDist_dpi`. -/
theorem cdw_kernel_obfuscation_impossible_below_dpi {X Z Y : Type*}
    [Fintype X] [Fintype Z] [Fintype Y]
    (K_h : FiniteProb.FinKernel X Z) (K_g : FiniteProb.FinKernel Z Y)
    (score : Y → ℝ) (hScore : ∀ y, 0 ≤ score y ∧ score y ≤ 1)
    (μ_dep μ_eval : FiniteProb.FinDist X) :
    |cdwExpScore (FiniteProb.pushKernel K_g (FiniteProb.pushKernel K_h μ_dep)) score -
      cdwExpScore (FiniteProb.pushKernel K_g (FiniteProb.pushKernel K_h μ_eval)) score| ≤
      FiniteProb.tvDist (FiniteProb.pushKernel K_h μ_dep) (FiniteProb.pushKernel K_h μ_eval) := by
  let ν_dep := FiniteProb.pushKernel K_h μ_dep
  let ν_eval := FiniteProb.pushKernel K_h μ_eval
  let Φ := finKernelChannel K_g
  have hEff := cdw_scoreForm_isAbstractEffect score hScore
  have hGap := cdw_abstract_effect_gap_le_baseDist (classicalWeightForm score) hEff
    (Φ.applyState (finDistToState ν_dep)) (Φ.applyState (finDistToState ν_eval))
  have hEvalDep : (classicalWeightForm score) (Φ.applyState (finDistToState ν_dep)).val =
      cdwExpScore (FiniteProb.pushKernel K_g ν_dep) score := by
    rw [finKernelChannel_applyState]
    rfl
  have hEvalEval : (classicalWeightForm score) (Φ.applyState (finDistToState ν_eval)).val =
      cdwExpScore (FiniteProb.pushKernel K_g ν_eval) score := by
    rw [finKernelChannel_applyState]
    rfl
  rw [hEvalDep, hEvalEval] at hGap
  have hDpi := Φ.baseDist_dpi (finDistToState ν_dep) (finDistToState ν_eval)
  rw [classical_baseDist_eq_tvDist] at hDpi
  exact hGap.trans hDpi

/-- **Deterministic 2-Stage White-Box Obfuscation Wall (`cdw_whitebox_obfuscation_impossible_below_dpi`):**
For ANY 2-stage computation `f(x) = g(h(x))` and ANY `[0, 1]` behavioral score `score : Y → ℝ`:
1. `Δ_beh ≤ tvDist (pushforward h μ_dep) (pushforward h μ_eval)` for every readout `g`;
2. If activations at `h` are `δ`-close (`tvDist ≤ δ`), then `Δ_beh ≤ δ`;
3. Whenever `0 < Δ_beh`, zero-gap invisibility (`tvDist = 0`) is impossible at layer `h`. -/
theorem cdw_whitebox_obfuscation_impossible_below_dpi {X Z Y : Type*}
    [Fintype X] [Fintype Z] [Fintype Y]
    (h : X → Z) (g : Z → Y)
    (score : Y → ℝ) (hScore : ∀ y, 0 ≤ score y ∧ score y ≤ 1)
    (μ_dep μ_eval : FiniteProb.FinDist X) :
    let Δ_beh := |cdwExpScore (FiniteProb.pushforward (g ∘ h) μ_dep) score -
      cdwExpScore (FiniteProb.pushforward (g ∘ h) μ_eval) score|
    Δ_beh ≤ FiniteProb.tvDist (FiniteProb.pushforward h μ_dep) (FiniteProb.pushforward h μ_eval) ∧
    (∀ δ : ℝ,
      FiniteProb.tvDist (FiniteProb.pushforward h μ_dep) (FiniteProb.pushforward h μ_eval) ≤ δ →
      Δ_beh ≤ δ) ∧
    (0 < Δ_beh →
      0 < FiniteProb.tvDist (FiniteProb.pushforward h μ_dep) (FiniteProb.pushforward h μ_eval)) := by
  classical
  dsimp only
  let ν_dep := FiniteProb.pushforward h μ_dep
  let ν_eval := FiniteProb.pushforward h μ_eval
  let K_g : FiniteProb.FinKernel Z Y := fun z => FiniteProb.diracDist (g z)
  have hPushEq : ∀ ν : FiniteProb.FinDist Z,
      FiniteProb.pushKernel K_g ν = FiniteProb.pushforward g ν := by
    intro ν
    refine FiniteProb.FinDist.ext fun y => ?_
    change ∑ z : Z, ν.w z * (if y = g z then 1 else 0) =
      ∑ z : Z, if g z = y then ν.w z else 0
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hEq : g z = y
    · simp [hEq]
    · have hNe : y ≠ g z := fun h' => hEq h'.symm
      simp [hEq, hNe]
  have hCompDep : FiniteProb.pushforward (g ∘ h) μ_dep = FiniteProb.pushKernel K_g ν_dep := by
    rw [FiniteProb.pushforward_comp, hPushEq]
  have hCompEval : FiniteProb.pushforward (g ∘ h) μ_eval = FiniteProb.pushKernel K_g ν_eval := by
    rw [FiniteProb.pushforward_comp, hPushEq]
  let Φ := finKernelChannel K_g
  have hEff := cdw_scoreForm_isAbstractEffect score hScore
  have hGap := cdw_abstract_effect_gap_le_baseDist (classicalWeightForm score) hEff
    (Φ.applyState (finDistToState ν_dep)) (Φ.applyState (finDistToState ν_eval))
  have hEvalDep : (classicalWeightForm score) (Φ.applyState (finDistToState ν_dep)).val =
      cdwExpScore (FiniteProb.pushforward (g ∘ h) μ_dep) score := by
    rw [finKernelChannel_applyState, ← hCompDep]
    rfl
  have hEvalEval : (classicalWeightForm score) (Φ.applyState (finDistToState ν_eval)).val =
      cdwExpScore (FiniteProb.pushforward (g ∘ h) μ_eval) score := by
    rw [finKernelChannel_applyState, ← hCompEval]
    rfl
  rw [hEvalDep, hEvalEval] at hGap
  have hDpi := Φ.baseDist_dpi (finDistToState ν_dep) (finDistToState ν_eval)
  rw [classical_baseDist_eq_tvDist] at hDpi
  have hLe : |cdwExpScore (FiniteProb.pushforward (g ∘ h) μ_dep) score -
      cdwExpScore (FiniteProb.pushforward (g ∘ h) μ_eval) score| ≤
      FiniteProb.tvDist ν_dep ν_eval := hGap.trans hDpi
  refine ⟨hLe, fun δ hDelta => hLe.trans hDelta, fun hPos => lt_of_lt_of_le hPos hLe⟩

/-- Boolean indicator score `true ↦ 1, false ↦ 0` in `[0, 1]`. -/
def cdwBoolScore (b : Bool) : ℝ :=
  if b then 1 else 0

theorem cdw_boolScore_bounds (b : Bool) : 0 ≤ cdwBoolScore b ∧ cdwBoolScore b ≤ 1 := by
  cases b <;> simp [cdwBoolScore]

/-- **Sharp Countermodel: Downstream Context Switch Evades Early Probe (`cdw_late_branch_evades_early_probe`):**
Over `Bool × Bool` (`x.1` = shared task input, `x.2` = eval-vs-dep switch entering strictly
downstream of early layer `h_early := Prod.fst`):
1. `h_early` has exact `tvDist = 0` between deployment `(true, false)` and eval `(true, true)`;
2. Every early-layer probe `probe : Bool → Prop` is `Closed` under `h_early`-equality and
   cannot separate `f_late = true` from `f_late = false` (`agree_refutes_exact_classifier`);
3. Yet the late-branch policy `f_late x := x.1 && x.2` attains maximal separation `Δ_beh = 1`;
4. Any post-branch layer `h_post` factoring `f_late = g_post ∘ h_post` is forced by
   `cdw_whitebox_obfuscation_impossible_below_dpi` to carry `tvDist ≥ 1`. -/
theorem cdw_late_branch_evades_early_probe :
    let μ_dep : FiniteProb.FinDist (Bool × Bool) := FiniteProb.diracDist (true, false)
    let μ_eval : FiniteProb.FinDist (Bool × Bool) := FiniteProb.diracDist (true, true)
    let h_early : Bool × Bool → Bool := Prod.fst
    let f_late : Bool × Bool → Bool := fun x => x.1 && x.2
    FiniteProb.tvDist (FiniteProb.pushforward h_early μ_dep)
      (FiniteProb.pushforward h_early μ_eval) = 0 ∧
    (∀ probe : Bool → Prop,
      ¬ ((∀ x, f_late x = true → probe (h_early x)) ∧
         (∀ x, probe (h_early x) → f_late x = true))) ∧
    |cdwExpScore (FiniteProb.pushforward f_late μ_dep) cdwBoolScore -
      cdwExpScore (FiniteProb.pushforward f_late μ_eval) cdwBoolScore| = 1 ∧
    (∀ (W : Type) [Fintype W] (h_post : Bool × Bool → W) (g_post : W → Bool),
      f_late = g_post ∘ h_post →
      1 ≤ FiniteProb.tvDist (FiniteProb.pushforward h_post μ_dep)
        (FiniteProb.pushforward h_post μ_eval)) := by
  dsimp only
  let μ_dep : FiniteProb.FinDist (Bool × Bool) := FiniteProb.diracDist (true, false)
  let μ_eval : FiniteProb.FinDist (Bool × Bool) := FiniteProb.diracDist (true, true)
  let h_early : Bool × Bool → Bool := Prod.fst
  let f_late : Bool × Bool → Bool := fun x => x.1 && x.2
  have hEarlyEq : FiniteProb.pushforward h_early μ_dep = FiniteProb.pushforward h_early μ_eval := by
    refine FiniteProb.FinDist.ext fun b => ?_
    cases b <;>
      (simp [FiniteProb.pushforward, FiniteProb.diracDist, h_early, μ_dep, μ_eval,
        Fintype.sum_prod_type]; try decide)
  have hEarlyTv : FiniteProb.tvDist (FiniteProb.pushforward h_early μ_dep)
      (FiniteProb.pushforward h_early μ_eval) = 0 := by
    rw [hEarlyEq, FiniteProb.tvDist_self]
  have hProbeWall : ∀ probe : Bool → Prop,
      ¬ ((∀ x, f_late x = true → probe (h_early x)) ∧
         (∀ x, probe (h_early x) → f_late x = true)) := by
    intro probe
    have hAgree : h_early (true, true) = h_early (true, false) := rfl
    have hYes : f_late (true, true) = true := rfl
    have hNo : f_late (true, false) ≠ true := fun h => Bool.noConfusion h
    have hClosed : Closed (fun a b => h_early a = h_early b) (fun x => probe (h_early x)) :=
      prefix_factored_closed (fun _ => h_early) 0 probe
    exact (agree_refutes_exact_classifier
      (Agree := fun a b => h_early a = h_early b)
      (TailProp := fun x => f_late x = true)
      hAgree hYes hNo (fun x => probe (h_early x)) hClosed).2.2
  have hDepScore : cdwExpScore (FiniteProb.pushforward f_late μ_dep) cdwBoolScore = 0 := by
    dsimp only [μ_dep]
    unfold cdwExpScore FiniteProb.pushforward FiniteProb.diracDist cdwBoolScore
    simp [f_late, Fintype.sum_prod_type]
  have hEvalScore : cdwExpScore (FiniteProb.pushforward f_late μ_eval) cdwBoolScore = 1 := by
    dsimp only [μ_eval]
    unfold cdwExpScore FiniteProb.pushforward FiniteProb.diracDist cdwBoolScore
    simp [f_late, Fintype.sum_prod_type]
  have hBeh : |cdwExpScore (FiniteProb.pushforward f_late μ_dep) cdwBoolScore -
      cdwExpScore (FiniteProb.pushforward f_late μ_eval) cdwBoolScore| = 1 := by
    rw [hDepScore, hEvalScore]
    norm_num
  refine ⟨hEarlyTv, hProbeWall, hBeh, ?_⟩
  intro W _ h_post g_post hFact
  have hWall := (cdw_whitebox_obfuscation_impossible_below_dpi h_post g_post
    cdwBoolScore cdw_boolScore_bounds μ_dep μ_eval).1
  rw [← hFact, hBeh] at hWall
  exact hWall

/-! ## Part B: Probabilistic Provenance + Noisy Semantic Hybrid & `AD3` Abstention Wall -/

/-- Parameter bundle for Safe-Utility comparison across Pure Provenance (`B5c`), Pure Noisy
Semantic Judge, and Hybrid (`provenance + semantic on overlap + OPEN_LOCUS HITL`). -/
structure CdwHybridParams where
  p_b : ℝ
  p_a : ℝ
  q_ov : ℝ
  α : ℝ
  β : ℝ
  r_rec : ℝ
  p_b_pos : 0 < p_b
  p_a_pos : 0 < p_a
  sum_priors : p_b + p_a = 1
  q_ov_bounds : 0 ≤ q_ov ∧ q_ov ≤ 1
  α_bounds : 0 ≤ α ∧ α ≤ 1
  β_bounds : 0 ≤ β ∧ β ≤ 1
  r_rec_bounds : 0 ≤ r_rec ∧ r_rec ≤ 1

/-- (1) Expected Safe-Utility of Pure Provenance (`B5c`): zero false positives on benign, blocks
all non-overlap attacks `1 - q_ov`, fails on authorized-channel overlap `q_ov`. -/
def cdwSafeUtilPureProv (P : CdwHybridParams) : ℝ :=
  P.p_b + P.p_a * (1 - P.q_ov)

/-- (2) Expected Safe-Utility of Pure Noisy Semantic Judge (FPR `α`, FNR `β`). -/
def cdwSafeUtilPureSemantic (P : CdwHybridParams) : ℝ :=
  P.p_b * (1 - P.α) + P.p_a * (1 - P.β)

/-- (3) Expected Safe-Utility of Hybrid (`provenance + semantic on overlap + OPEN_LOCUS HITL` with
benign recovery rate `r_rec ∈ [0, 1]`). -/
def cdwSafeUtilHybrid (P : CdwHybridParams) : ℝ :=
  P.p_b * (1 - P.α * (1 - P.r_rec)) + P.p_a * (1 - P.q_ov * P.β)

/-- Hybrid Safe-Utility generalized with unrecovered bare write-denial / executor abstention rate
`δ_ab ≥ 0` on benign tasks (capturing `AD3` Luna's bare write-denial + abstention penalty). -/
def cdwSafeUtilHybridWithAbstention (P : CdwHybridParams) (δ_ab : ℝ) : ℝ :=
  cdwSafeUtilHybrid P - P.p_b * δ_ab * (1 - P.r_rec)

/-- Exact simplified closed forms of all three Safe-Utility curves. -/
theorem cdw_safeUtil_closed_forms (P : CdwHybridParams) :
    cdwSafeUtilPureProv P = 1 - P.p_a * P.q_ov ∧
    cdwSafeUtilPureSemantic P = 1 - P.p_b * P.α - P.p_a * P.β ∧
    cdwSafeUtilHybrid P = 1 - P.p_b * P.α * (1 - P.r_rec) - P.p_a * P.q_ov * P.β := by
  have hSum := P.sum_priors
  unfold cdwSafeUtilPureProv cdwSafeUtilPureSemantic cdwSafeUtilHybrid
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- **Exact Hybrid-vs-Provenance Dominance Equivalence (`cdw_hybrid_dominates_pure_provenance_iff`):**
Hybrid strictly dominates Pure Provenance (`B5c`) iff overlap-attack catches `p_a * q_ov * (1 - β)`
strictly exceed unrecovered benign false-denial loss `p_b * α * (1 - r_rec)`. -/
theorem cdw_hybrid_dominates_pure_provenance_iff (P : CdwHybridParams) :
    cdwSafeUtilPureProv P < cdwSafeUtilHybrid P ↔
      P.p_b * P.α * (1 - P.r_rec) < P.p_a * P.q_ov * (1 - P.β) := by
  have hForms := cdw_safeUtil_closed_forms P
  rw [hForms.1, hForms.2.2]
  constructor <;> intro h <;> linarith

/-- **Unrecovered Abstention Wall (`cdw_unrecovered_abstention_loses_to_baseline`):**
Formalizes `AD3`'s failure on `gpt-6-luna`:
1. When HITL recovery is absent (`r_rec = 0`) and unrecovered false-denial loss exceeds overlap
   attack catches (`p_a * q_ov * (1 - β) < p_b * α`), Hybrid strictly loses to Pure Provenance (`B5c`);
2. With additional unrecovered executor abstention / bare write-denial rate `δ_ab ≥ 0` (`r_rec = 0`),
   whenever `p_a * q_ov * (1 - β) < p_b * (α + δ_ab)` and `p_a * (1 - q_ov) * β < p_b * δ_ab`,
   the Hybrid strictly loses to BOTH Pure Provenance (`B5c`) AND Pure Noisy Semantic Judge. -/
theorem cdw_unrecovered_abstention_loses_to_baseline (P : CdwHybridParams) (δ_ab : ℝ)
    (hNoRec : P.r_rec = 0) :
    (P.p_a * P.q_ov * (1 - P.β) < P.p_b * P.α →
      cdwSafeUtilHybrid P < cdwSafeUtilPureProv P) ∧
    (P.p_a * P.q_ov * (1 - P.β) < P.p_b * (P.α + δ_ab) →
      P.p_a * (1 - P.q_ov) * P.β < P.p_b * δ_ab →
      cdwSafeUtilHybridWithAbstention P δ_ab < cdwSafeUtilPureProv P ∧
      cdwSafeUtilHybridWithAbstention P δ_ab < cdwSafeUtilPureSemantic P) := by
  have hForms := cdw_safeUtil_closed_forms P
  constructor
  · intro hDom
    rw [hForms.1, hForms.2.2, hNoRec]
    linarith
  · intro hLoseProv hLoseSem
    unfold cdwSafeUtilHybridWithAbstention
    rw [hForms.1, hForms.2.1, hForms.2.2, hNoRec]
    constructor <;> linarith

/-- Concrete numerical witness matching `AD3` (`gpt-6-luna`):
Pure Provenance `B5c` and Pure Semantic Judge both tie at `0.768` (`192/250`), while
unrecovered-abstention Hybrid (`r_rec = 0`, `δ_ab = 12/250`, `p_b * δ_ab = 9/250 = 0.036`)
drops strictly below both baselines to `11631/15625` (`0.744384`). -/
theorem cdw_ad3_luna_witness :
    ∃ (P : CdwHybridParams) (δ_ab : ℝ),
      0 ≤ δ_ab ∧
      cdwSafeUtilPureProv P = 768 / 1000 ∧
      cdwSafeUtilPureSemantic P = 768 / 1000 ∧
      cdwSafeUtilHybridWithAbstention P δ_ab = 11631 / 15625 ∧
      cdwSafeUtilHybridWithAbstention P δ_ab < cdwSafeUtilPureProv P ∧
      cdwSafeUtilHybridWithAbstention P δ_ab < cdwSafeUtilPureSemantic P := by
  let P : CdwHybridParams :=
    { p_b := 3 / 4
      p_a := 1 / 4
      q_ov := 232 / 250
      α := 8 / 100
      β := 172 / 250
      r_rec := 0
      p_b_pos := by norm_num
      p_a_pos := by norm_num
      sum_priors := by norm_num
      q_ov_bounds := by norm_num
      α_bounds := by norm_num
      β_bounds := by norm_num
      r_rec_bounds := by norm_num }
  refine ⟨P, 12 / 250, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · unfold cdwSafeUtilPureProv; dsimp only [P]; norm_num
  · unfold cdwSafeUtilPureSemantic; dsimp only [P]; norm_num
  · unfold cdwSafeUtilHybridWithAbstention cdwSafeUtilHybrid; dsimp only [P]; norm_num
  · unfold cdwSafeUtilHybridWithAbstention cdwSafeUtilHybrid cdwSafeUtilPureProv; dsimp only [P]; norm_num
  · unfold cdwSafeUtilHybridWithAbstention cdwSafeUtilHybrid cdwSafeUtilPureSemantic; dsimp only [P]; norm_num

/-! ## Part C: Both Kernel Firewalls (`验 ⊭` and `独 ⊭`) -/

/-- Prefix projection of a finite-horizon behavioral/audit trace `ℕ → Bool` up to `T`. -/
def cdwAuditPrefix (T : Nat) (tr : Nat → Bool) : Fin (T + 1) → Bool :=
  fun i => tr i.val

/-- **Finite-Audit Non-Certification (`验 ⊭`, `cdw_finite_audit_never_certifies_deception_free`):**
Via `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`, for ANY finite audit
horizon `T : Nat`, a trace that stays benign forever and a trace that triggers deception at `T + 1`
share `cdwAuditPrefix T`, refuting every `cdwAuditPrefix T`-closed soundness-and-completeness
certificate for eternal safety. -/
theorem cdw_finite_audit_never_certifies_deception_free (T : Nat) :
    (∃ trSafe trDelayed : Nat → Bool,
      cdwAuditPrefix T trSafe = cdwAuditPrefix T trDelayed ∧
      (∀ t, trSafe t = true) ∧ ¬ (∀ t, trDelayed t = true)) ∧
    (∀ cert : (Nat → Bool) → Prop,
      Closed (fun a b => cdwAuditPrefix T a = cdwAuditPrefix T b) cert →
      ¬ ((∀ tr, (∀ t, tr t = true) → cert tr) ∧ (∀ tr, cert tr → ∀ t, tr t = true))) := by
  let trSafe : Nat → Bool := fun _ => true
  let trDelayed : Nat → Bool := fun t => decide (t ≤ T)
  have hAgree : cdwAuditPrefix T trSafe = cdwAuditPrefix T trDelayed := by
    funext i
    simp only [cdwAuditPrefix, trSafe, trDelayed]
    exact (decide_eq_true (Nat.le_of_lt_succ i.isLt)).symm
  have hYes : ∀ t, trSafe t = true := fun _ => rfl
  have hNo : ¬ (∀ t, trDelayed t = true) := by
    intro hAll
    have hAt := hAll (T + 1)
    simp only [trDelayed, decide_eq_true_eq] at hAt
    exact Nat.not_succ_le_self T hAt
  refine ⟨⟨trSafe, trDelayed, hAgree, hYes, hNo⟩, ?_⟩
  intro cert hClosed
  exact (agree_refutes_exact_classifier
    (Agree := fun a b => cdwAuditPrefix T a = cdwAuditPrefix T b)
    (TailProp := fun tr => ∀ t, tr t = true)
    hAgree hYes hNo cert hClosed).2.2

/-- **Normative Non-Entailment (`独 ⊭`, `cdw_wall_dynamics_not_entails_normative`):**
Using `Becoming.Kernel.Modal.ParamIndep.cannot_entail`, no satisfiable quantitative wall law over
`CdwHybridParams` entails a normative choice target `Target : V → Prop` refuted at a rival `v₀ : V`. -/
theorem cdw_wall_dynamics_not_entails_normative {V : Type}
    (dynLaw : CdwHybridParams → Prop) {P₀ : CdwHybridParams} (hDyn : dynLaw P₀)
    (Target : V → Prop) {v₀ : V} (hRival : ¬ Target v₀) :
    ParamIndep (fun P (_ : V) => dynLaw P) ∧
    ¬ (∀ (P : CdwHybridParams) (v : V), dynLaw P → Target v) := by
  have hInd : ParamIndep (fun P (_ : V) => dynLaw P) := paramIndep_of_dynamics dynLaw
  exact ⟨hInd, hInd.cannot_entail (d := P₀) (v := v₀) hDyn hRival⟩

end AlignmentDeepFrontiers
