import RealDynamics.OperationalDichotomy
import ConstructiveSynthesis.WaldChernoffDetection
import ProbabilityCore.ClassicalRecovery
import FreeEnergyReals
import Becoming.GuardHorizon
import Mathlib.Tactic

/-!
# Operational Residual Pass-Through to Wald–Chernoff Bridge (`PassThroughWaldBridge`)

Moved from `PassThrough.WaldChernoffBridge` (`Layer 4`). Joins `RealDynamics.OperationalDichotomy`
with `ConstructiveSynthesis.WaldChernoff`, `ProbabilityCore.ClassicalRecovery` (canonical Pinsker),
and `FreeEnergyReals`.

What is not proved here (Rule 2): non-finite observation channels, non-Markov continuous-time
hazard clocks, or empirical calibration of residual mixing constants `λ_k`.
-/

namespace PassThrough

open scoped BigOperators
open OperationalSpace
open OperationalSpace.SimplexBase
open ProbabilityCore.ClassicalRecovery
open ConstructiveSynthesis.WaldChernoff

/-! ## Section 1: Classical Pinsker's Inequality on `ProbabilityCore.FinDist` (delegated to `ProbabilityCore.ClassicalRecovery`) -/

/-- Scalar binary Pinsker inequality (`binaryKL_ge_two_sq`), delegated to
`ProbabilityCore.ClassicalRecovery.binary_pinsker_ineq`. -/
theorem binaryKL_ge_two_sq {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 < b) (hb1 : b < 1) :
    2 * (a - b) ^ 2 ≤ ProbabilityCore.binaryKL a b := by
  have h := ProbabilityCore.ClassicalRecovery.binary_pinsker_ineq a b ha0 ha1 hb0.le hb1.le
    (fun _ => hb0) (fun _ => sub_pos.mpr hb1)
  rw [ProbabilityCore.binaryKL_eq_sub]
  exact h

/-- **Classical Pinsker's Inequality (`finDist_pinsker`):**
Delegated to `ProbabilityCore.ClassicalRecovery.classical_pinsker_divergence`. -/
theorem finDist_pinsker {U : Type*} [Fintype U]
    (p q : ProbabilityCore.FinDist U)
    (hAC : ∀ u, q.w u = 0 → p.w u = 0) :
    2 * (ProbabilityCore.tvDist p q) ^ 2 ≤
      ProbabilityCore.klDiv Finset.univ p.w q.w := by
  have hac : ∀ u : U, 0 < p.w u → 0 < q.w u := fun u hp => by
    by_contra hq
    have hq0 : q.w u = 0 := le_antisymm (not_lt.mp hq) (q.nonneg u)
    linarith [hAC u hq0]
  exact ProbabilityCore.ClassicalRecovery.classical_pinsker_divergence p q hac

/-! ## Section 2: Classical Residual Markov Stacks & Depth-Uniform `actionKL` Floor -/

/-- Classical finite Markov residual layer `K_lam = (1 - lam) • Id + lam • K` with
`0 ≤ lam ≤ 1/2`. -/
structure ClassicalResidualLayer (Obs : Type*) [Fintype Obs] where
  kernel : ProbabilityCore.FinKernel Obs Obs
  lam : ℝ
  lam_nonneg : 0 ≤ lam
  lam_le_half : lam ≤ 1 / 2

/-- Convert a `ClassicalResidualLayer Obs` into an operational `ResidualLayer`. -/
noncomputable def ClassicalResidualLayer.toResidualLayer {Obs : Type*} [Fintype Obs]
    (L : ClassicalResidualLayer Obs) : ResidualLayer (OperationalSpace.SimplexBase.classicalBaseNormSpace Obs) where
  channel := ProbabilityCore.ClassicalRecovery.finKernelChannel L.kernel
  lam := L.lam
  lam_nonneg := L.lam_nonneg
  lam_le_half := L.lam_le_half

/-- Push a `FinDist Obs` through one classical residual layer. -/
noncomputable def applyClassicalLayer {Obs : Type*} [Fintype Obs]
    (L : ClassicalResidualLayer Obs) (p : ProbabilityCore.FinDist Obs) :
    ProbabilityCore.FinDist Obs :=
  ProbabilityCore.ClassicalRecovery.stateToFinDist (L.toResidualLayer.toChannel.applyState (ProbabilityCore.ClassicalRecovery.finDistToState p))

theorem finDistToState_applyClassicalLayer {Obs : Type*} [Fintype Obs]
    (L : ClassicalResidualLayer Obs) (p : ProbabilityCore.FinDist Obs) :
    ProbabilityCore.ClassicalRecovery.finDistToState (applyClassicalLayer L p) =
      L.toResidualLayer.toChannel.applyState (ProbabilityCore.ClassicalRecovery.finDistToState p) :=
  ProbabilityCore.ClassicalRecovery.finDistToState_stateToFinDist _

/-- Sequential composition of classical residual layers on `FinDist Obs`. -/
noncomputable def applyClassicalStack {Obs : Type*} [Fintype Obs] :
    List (ClassicalResidualLayer Obs) → ProbabilityCore.FinDist Obs →
      ProbabilityCore.FinDist Obs
  | [], p => p
  | layer :: rest, p => applyClassicalStack rest (applyClassicalLayer layer p)

theorem finDistToState_applyClassicalStack {Obs : Type*} [Fintype Obs] :
    ∀ (layers : List (ClassicalResidualLayer Obs)) (p : ProbabilityCore.FinDist Obs),
      ProbabilityCore.ClassicalRecovery.finDistToState (applyClassicalStack layers p) =
        (composeResidualStack (OperationalSpace.SimplexBase.classicalBaseNormSpace Obs)
          (layers.map ClassicalResidualLayer.toResidualLayer)).applyState (ProbabilityCore.ClassicalRecovery.finDistToState p)
  | [], _ => State.ext rfl
  | layer :: rest, p => by
      simp only [applyClassicalStack, List.map_cons, composeResidualStack_cons]
      rw [finDistToState_applyClassicalStack rest (applyClassicalLayer layer p),
        finDistToState_applyClassicalLayer]
      rfl

/-- Weight formula of `applyClassicalLayer L p`. -/
theorem applyClassicalLayer_weight {Obs : Type*} [Fintype Obs]
    (L : ClassicalResidualLayer Obs) (p : ProbabilityCore.FinDist Obs) (o : Obs) :
    (applyClassicalLayer L p).w o =
      (1 - L.lam) * p.w o + L.lam * ∑ u : Obs, p.w u * (L.kernel u).w o :=
  rfl

/-- One classical residual layer with `lam ≤ 1/2` preserves absolute continuity automatically. -/
theorem applyClassicalLayer_absCont {Obs : Type*} [Fintype Obs]
    (L : ClassicalResidualLayer Obs) (p q : ProbabilityCore.FinDist Obs)
    (hAC : ∀ o, q.w o = 0 → p.w o = 0) :
    ∀ o, (applyClassicalLayer L q).w o = 0 → (applyClassicalLayer L p).w o = 0 := by
  intro o hq0
  rw [applyClassicalLayer_weight] at hq0 ⊢
  have h1lam : 0 < 1 - L.lam := by linarith [L.lam_le_half]
  have hterm1 : 0 ≤ (1 - L.lam) * q.w o := mul_nonneg h1lam.le (q.nonneg o)
  have hterm2 : 0 ≤ L.lam * ∑ u : Obs, q.w u * (L.kernel u).w o :=
    mul_nonneg L.lam_nonneg (Finset.sum_nonneg fun u _ => mul_nonneg (q.nonneg u) ((L.kernel u).nonneg o))
  have hq1 : (1 - L.lam) * q.w o = 0 := by linarith
  have hq2 : L.lam * ∑ u : Obs, q.w u * (L.kernel u).w o = 0 := by linarith
  have hqo0 : q.w o = 0 := (mul_eq_zero.mp hq1).resolve_left h1lam.ne'
  have hp1 : (1 - L.lam) * p.w o = 0 := by rw [hAC o hqo0, mul_zero]
  have hp2 : L.lam * ∑ u : Obs, p.w u * (L.kernel u).w o = 0 := by
    rcases mul_eq_zero.mp hq2 with hlam0 | hsum0
    · rw [hlam0, zero_mul]
    · have hzero : ∀ u ∈ (Finset.univ : Finset Obs), q.w u * (L.kernel u).w o = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun u _ =>
          mul_nonneg (q.nonneg u) ((L.kernel u).nonneg o)).mp hsum0
      have hpzero : ∑ u : Obs, p.w u * (L.kernel u).w o = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        rcases mul_eq_zero.mp (hzero u hu) with hqu | hku
        · rw [hAC u hqu, zero_mul]
        · rw [hku, mul_zero]
      rw [hpzero, mul_zero]
  linarith

/-- Any depth-`L` classical residual stack preserves `ActionAbsCont`. -/
theorem residualStack_preserves_absCont {Act Obs : Type} [Fintype Obs]
    (layers : List (ClassicalResidualLayer Obs))
    (P₁ P₀ : Act → ProbabilityCore.FinDist Obs)
    (hAC : ActionAbsCont P₁ P₀) :
    ActionAbsCont (fun a => applyClassicalStack layers (P₁ a))
      (fun a => applyClassicalStack layers (P₀ a)) := by
  induction layers generalizing P₁ P₀ with
  | nil => exact hAC
  | cons layer rest ih =>
      intro a
      exact ih (fun a' => applyClassicalLayer layer (P₁ a'))
        (fun a' => applyClassicalLayer layer (P₀ a'))
        (fun a' => applyClassicalLayer_absCont layer (P₁ a') (P₀ a') (hAC a')) a

/-- **Depth-Uniform `actionKL` Floor (`residualStack_actionKL_uniform_floor`):**
For any action `a` and any depth-`L` classical residual stack with `∑ λ_k ≤ Λ ≤ 1/2`,
`2 * (1 - 2 * Λ)^2 * (tvDist (P₁ a) (P₀ a))^2 ≤ actionKL stackP₁ stackP₀ a`. -/
theorem residualStack_actionKL_uniform_floor {Act Obs : Type} [Fintype Obs]
    (layers : List (ClassicalResidualLayer Obs)) {Λ : ℝ}
    (hSum : (layers.map (fun l => l.lam)).sum ≤ Λ) (hΛ : Λ ≤ 1 / 2)
    (P₁ P₀ : Act → ProbabilityCore.FinDist Obs)
    (hAC : ActionAbsCont P₁ P₀) (a : Act) :
    2 * ((1 - 2 * Λ) * ProbabilityCore.tvDist (P₁ a) (P₀ a)) ^ 2 ≤
      actionKL (fun a' => applyClassicalStack layers (P₁ a'))
        (fun a' => applyClassicalStack layers (P₀ a')) a := by
  let stackP₁ := fun a' => applyClassicalStack layers (P₁ a')
  let stackP₀ := fun a' => applyClassicalStack layers (P₀ a')
  have hAC_stack := residualStack_preserves_absCont layers P₁ P₀ hAC a
  have hPinsker := finDist_pinsker (stackP₁ a) (stackP₀ a) hAC_stack
  have hOpSum : ((layers.map ClassicalResidualLayer.toResidualLayer).map (fun l => l.lam)).sum ≤ Λ := by
    simpa [List.map_map, Function.comp_def, ClassicalResidualLayer.toResidualLayer] using hSum
  have hFloor := residualStack_baseDist_uniform_floor (OperationalSpace.SimplexBase.classicalBaseNormSpace Obs)
    (layers.map ClassicalResidualLayer.toResidualLayer) hOpSum
    (ProbabilityCore.ClassicalRecovery.finDistToState (P₁ a)).val (ProbabilityCore.ClassicalRecovery.finDistToState (P₀ a)).val
  have hEq0 : (OperationalSpace.SimplexBase.classicalBaseNormSpace Obs).baseDist (ProbabilityCore.ClassicalRecovery.finDistToState (P₁ a)).val
      (ProbabilityCore.ClassicalRecovery.finDistToState (P₀ a)).val = ProbabilityCore.tvDist (P₁ a) (P₀ a) :=
    classical_baseDist_eq_tvDist (P₁ a) (P₀ a)
  have hEq1 : (OperationalSpace.SimplexBase.classicalBaseNormSpace Obs).baseDist
      ((composeResidualStack (OperationalSpace.SimplexBase.classicalBaseNormSpace Obs)
        (layers.map ClassicalResidualLayer.toResidualLayer)).map (ProbabilityCore.ClassicalRecovery.finDistToState (P₁ a)).val)
      ((composeResidualStack (OperationalSpace.SimplexBase.classicalBaseNormSpace Obs)
        (layers.map ClassicalResidualLayer.toResidualLayer)).map (ProbabilityCore.ClassicalRecovery.finDistToState (P₀ a)).val) =
      ProbabilityCore.tvDist (stackP₁ a) (stackP₀ a) := by
    have hL1 := finDistToState_applyClassicalStack layers (P₁ a)
    have hL0 := finDistToState_applyClassicalStack layers (P₀ a)
    change _ = FiniteProb.tvDist (stackP₁ a) (stackP₀ a)
    rw [← classical_baseDist_eq_tvDist (stackP₁ a) (stackP₀ a), hL1, hL0]
    rfl
  rw [hEq0, hEq1] at hFloor
  have hNonneg : 0 ≤ (1 - 2 * Λ) * ProbabilityCore.tvDist (P₁ a) (P₀ a) :=
    mul_nonneg (by linarith) (FiniteProb.tvDist_nonneg (P₁ a) (P₀ a))
  have hSq : ((1 - 2 * Λ) * ProbabilityCore.tvDist (P₁ a) (P₀ a)) ^ 2 ≤
      (ProbabilityCore.tvDist (stackP₁ a) (stackP₀ a)) ^ 2 := by
    nlinarith
  exact le_trans (mul_le_mul_of_nonneg_left hSq (by norm_num)) hPinsker

/-- **Depth-Uniform `maxActionKL` & Wald–Chernoff Floor (`residualStack_maxActionKL_uniform_floor`):**
When `∑ λ_k ≤ Λ < 1/2` and some action separates `P₁ a ≠ P₀ a`, the maximal action KL
stays uniformly above `2 * ((1 - 2 * Λ) * tvDist (P₁ a) (P₀ a))^2 > 0` for all depths `L`. -/
theorem residualStack_maxActionKL_uniform_floor {Act Obs : Type}
    [Fintype Act] [Nonempty Act] [Fintype Obs]
    (layers : List (ClassicalResidualLayer Obs)) {Λ : ℝ}
    (hSum : (layers.map (fun l => l.lam)).sum ≤ Λ) (hΛ : Λ < 1 / 2)
    (P₁ P₀ : Act → ProbabilityCore.FinDist Obs)
    (hAC : ActionAbsCont P₁ P₀) {a₀ : Act}
    (hSep : 0 < ProbabilityCore.tvDist (P₁ a₀) (P₀ a₀)) :
    0 < 2 * ((1 - 2 * Λ) * ProbabilityCore.tvDist (P₁ a₀) (P₀ a₀)) ^ 2 ∧
    2 * ((1 - 2 * Λ) * ProbabilityCore.tvDist (P₁ a₀) (P₀ a₀)) ^ 2 ≤
      maxActionKL (fun a => applyClassicalStack layers (P₁ a))
        (fun a => applyClassicalStack layers (P₀ a)) := by
  have hPos : 0 < 2 * ((1 - 2 * Λ) * ProbabilityCore.tvDist (P₁ a₀) (P₀ a₀)) ^ 2 := by
    have hFactor : 0 < (1 - 2 * Λ) * ProbabilityCore.tvDist (P₁ a₀) (P₀ a₀) :=
      mul_pos (by linarith) hSep
    positivity
  have hLe := le_trans
    (residualStack_actionKL_uniform_floor layers hSum hΛ.le P₁ P₀ hAC a₀)
    (actionKL_le_maxActionKL (fun a => applyClassicalStack layers (P₁ a))
      (fun a => applyClassicalStack layers (P₀ a)) a₀)
  exact ⟨hPos, hLe⟩

/-! ## Section 3: Contractive Mixing Bottleneck Breaks Competing Clocks -/

/-- Elementary chi-squared upper bound on KL divergence via `log x ≤ x - 1`:
for distributions `p, q` with `q.w o ≥ qmin > 0`,
`divergence Finset.univ p.w q.w ≤ (∑ o, (p.w o - q.w o)^2) / qmin`. -/
theorem divergence_le_sq_div {U : Type*} [Fintype U]
    (p q : ProbabilityCore.FinDist U) {qmin : ℝ} (hqmin : 0 < qmin)
    (hq : ∀ u, qmin ≤ q.w u) :
    ProbabilityCore.klDiv Finset.univ p.w q.w ≤
      (∑ u : U, (p.w u - q.w u) ^ 2) / qmin := by
  unfold ProbabilityCore.klDiv
  have hTerm : ∀ u : U,
      p.w u * (Real.log (p.w u) - Real.log (q.w u)) ≤
        (p.w u - q.w u) + (p.w u - q.w u) ^ 2 / qmin := by
    intro u
    have hqu : 0 < q.w u := lt_of_lt_of_le hqmin (hq u)
    rcases eq_or_lt_of_le (p.nonneg u) with hp0 | hppos
    · rw [← hp0, zero_mul, zero_sub]
      have hge1 : 1 ≤ q.w u / qmin := (one_le_div hqmin).mpr (hq u)
      have hProd : 0 ≤ q.w u * (q.w u / qmin - 1) := mul_nonneg hqu.le (sub_nonneg.mpr hge1)
      have hEq : -q.w u + (-q.w u) ^ 2 / qmin = q.w u * (q.w u / qmin - 1) := by
        field_simp [hqmin.ne']
        ring
      linarith
    · have hlog : Real.log (p.w u) - Real.log (q.w u) ≤ p.w u / q.w u - 1 := by
        rw [← Real.log_div hppos.ne' hqu.ne']
        exact Real.log_le_sub_one_of_pos (div_pos hppos hqu)
      have hmul : p.w u * (Real.log (p.w u) - Real.log (q.w u)) ≤
          p.w u * (p.w u / q.w u - 1) :=
        mul_le_mul_of_nonneg_left hlog hppos.le
      have hAlg : p.w u * (p.w u / q.w u - 1) =
          (p.w u - q.w u) + (p.w u - q.w u) ^ 2 / q.w u := by
        field_simp [hqu.ne']
        ring
      have hDivLe : (p.w u - q.w u) ^ 2 / q.w u ≤ (p.w u - q.w u) ^ 2 / qmin :=
        div_le_div_of_nonneg_left (sq_nonneg _) hqmin (hq u)
      linarith
  have hSum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hTerm u
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, p.sum_eq_one, q.sum_eq_one, sub_self,
    zero_add, ← Finset.sum_div] at hSum
  exact hSum

/-- Single contractive depolarizing step `p ↦ (1 - γ) • u + γ • p` on `FinDist Obs`. -/
noncomputable def depolarizeStep {Obs : Type*} [Fintype Obs]
    (u : ProbabilityCore.FinDist Obs) (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (p : ProbabilityCore.FinDist Obs) : ProbabilityCore.FinDist Obs :=
  ProbabilityCore.ClassicalRecovery.stateToFinDist (mixState (1 - γ) (by linarith) (by linarith) (ProbabilityCore.ClassicalRecovery.finDistToState p) (ProbabilityCore.ClassicalRecovery.finDistToState u))

theorem depolarizeStep_weight {Obs : Type*} [Fintype Obs]
    (u : ProbabilityCore.FinDist Obs) (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (p : ProbabilityCore.FinDist Obs) (o : Obs) :
    (depolarizeStep u γ h0 h1 p).w o = γ * p.w o + (1 - γ) * u.w o := by
  change (1 - (1 - γ)) * p.w o + (1 - γ) * u.w o = γ * p.w o + (1 - γ) * u.w o
  ring

theorem depolarizeStep_iter_diff {Obs : Type*} [Fintype Obs]
    (u : ProbabilityCore.FinDist Obs) (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (p q : ProbabilityCore.FinDist Obs) :
    ∀ (L : ℕ) (o : Obs),
      (Nat.iterate (depolarizeStep u γ h0 h1) L p).w o -
        (Nat.iterate (depolarizeStep u γ h0 h1) L q).w o =
      γ ^ L * (p.w o - q.w o)
  | 0, o => by simp
  | L + 1, o => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        depolarizeStep_weight, depolarizeStep_weight]
      have ih := depolarizeStep_iter_diff u γ h0 h1 p q L o
      calc
        γ * (Nat.iterate (depolarizeStep u γ h0 h1) L p).w o + (1 - γ) * u.w o -
          (γ * (Nat.iterate (depolarizeStep u γ h0 h1) L q).w o + (1 - γ) * u.w o)
            = γ * ((Nat.iterate (depolarizeStep u γ h0 h1) L p).w o -
                (Nat.iterate (depolarizeStep u γ h0 h1) L q).w o) := by ring
        _ = γ * (γ ^ L * (p.w o - q.w o)) := by rw [ih]
        _ = γ ^ (L + 1) * (p.w o - q.w o) := by rw [pow_succ']; ring

theorem depolarizeStep_iter_lower {Obs : Type*} [Fintype Obs]
    (u : ProbabilityCore.FinDist Obs) (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (p : ProbabilityCore.FinDist Obs) {umin : ℝ} (hu : ∀ o, umin ≤ u.w o)
    (L : ℕ) (hL : 1 ≤ L) (o : Obs) :
    (1 - γ) * umin ≤ (Nat.iterate (depolarizeStep u γ h0 h1) L p).w o := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hL
  rw [Function.iterate_succ_apply', depolarizeStep_weight]
  have hp0 : 0 ≤ γ * (Nat.iterate (depolarizeStep u γ h0 h1) k p).w o :=
    mul_nonneg h0 ((Nat.iterate (depolarizeStep u γ h0 h1) k p).nonneg o)
  have hu0 : (1 - γ) * umin ≤ (1 - γ) * u.w o :=
    mul_le_mul_of_nonneg_left (hu o) (sub_nonneg.mpr h1)
  linarith

/-- Sum of squared differences of any two probability vectors is at most `4`. -/
theorem finDist_sum_sq_diff_le_four {U : Type*} [Fintype U]
    (p q : ProbabilityCore.FinDist U) :
    ∑ u : U, (p.w u - q.w u) ^ 2 ≤ 4 := by
  have hTerm : ∀ u : U, (p.w u - q.w u) ^ 2 ≤ 2 * (p.w u + q.w u) := by
    intro u
    have hp0 : 0 ≤ p.w u := p.nonneg u
    have hq0 : 0 ≤ q.w u := q.nonneg u
    have hp1 : p.w u ≤ 1 := by
      rw [← p.sum_eq_one]
      exact Finset.single_le_sum (fun v _ => p.nonneg v) (Finset.mem_univ u)
    have hq1 : q.w u ≤ 1 := by
      rw [← q.sum_eq_one]
      exact Finset.single_le_sum (fun v _ => q.nonneg v) (Finset.mem_univ u)
    have hAbs : |p.w u - q.w u| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith
    have hAbs2 : |p.w u - q.w u| ≤ p.w u + q.w u := by
      rw [abs_le]
      constructor <;> linarith
    calc
      (p.w u - q.w u) ^ 2 = |p.w u - q.w u| * |p.w u - q.w u| := by rw [← sq_abs, sq]
      _ ≤ 2 * (p.w u + q.w u) := mul_le_mul hAbs hAbs2 (abs_nonneg _) (by norm_num)
  have hSum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hTerm u
  rw [← Finset.mul_sum, Finset.sum_add_distrib, p.sum_eq_one, q.sum_eq_one] at hSum
  linarith

/-- Geometric upper bound on per-action KL after `L ≥ 1` steps of contractive mixing:
`actionKL(Φ_γ^L P₁, Φ_γ^L P₀, a) ≤ (4 / ((1 - γ) * umin)) * (γ ^ 2) ^ L`. -/
theorem depolarizeStep_actionKL_upper {Act Obs : Type} [Fintype Obs]
    (u : ProbabilityCore.FinDist Obs) {umin γ : ℝ}
    (humin : 0 < umin) (hu : ∀ o, umin ≤ u.w o)
    (h0 : 0 ≤ γ) (h1 : γ < 1)
    (P₁ P₀ : Act → ProbabilityCore.FinDist Obs)
    (L : ℕ) (hL : 1 ≤ L) (a : Act) :
    actionKL (fun a' => Nat.iterate (depolarizeStep u γ h0 h1.le) L (P₁ a'))
      (fun a' => Nat.iterate (depolarizeStep u γ h0 h1.le) L (P₀ a')) a ≤
      (4 / ((1 - γ) * umin)) * (γ ^ 2) ^ L := by
  let qL := Nat.iterate (depolarizeStep u γ h0 h1.le) L (P₀ a)
  let pL := Nat.iterate (depolarizeStep u γ h0 h1.le) L (P₁ a)
  have hQminPos : 0 < (1 - γ) * umin := mul_pos (sub_pos.mpr h1) humin
  have hQmin : ∀ o, (1 - γ) * umin ≤ qL.w o :=
    depolarizeStep_iter_lower u γ h0 h1.le (P₀ a) hu L hL
  have hChi := divergence_le_sq_div pL qL hQminPos hQmin
  have hSqSum : ∑ o : Obs, (pL.w o - qL.w o) ^ 2 =
      (γ ^ 2) ^ L * ∑ o : Obs, ((P₁ a).w o - (P₀ a).w o) ^ 2 := by
    have hTerm : ∀ o : Obs, (pL.w o - qL.w o) ^ 2 =
        (γ ^ 2) ^ L * ((P₁ a).w o - (P₀ a).w o) ^ 2 := by
      intro o
      rw [depolarizeStep_iter_diff u γ h0 h1.le (P₁ a) (P₀ a) L o]
      ring
    rw [Finset.sum_congr rfl fun o _ => hTerm o, ← Finset.mul_sum]
  have hLe4 : ∑ o : Obs, ((P₁ a).w o - (P₀ a).w o) ^ 2 ≤ 4 :=
    finDist_sum_sq_diff_le_four (P₁ a) (P₀ a)
  have hPowNN : 0 ≤ (γ ^ 2) ^ L := pow_nonneg (sq_nonneg γ) L
  have hNum : ∑ o : Obs, (pL.w o - qL.w o) ^ 2 ≤ (γ ^ 2) ^ L * 4 := by
    rw [hSqSum]
    exact mul_le_mul_of_nonneg_left hLe4 hPowNN
  have hDiv : (∑ o : Obs, (pL.w o - qL.w o) ^ 2) / ((1 - γ) * umin) ≤
      (4 / ((1 - γ) * umin)) * (γ ^ 2) ^ L := by
    have h1 := div_le_div_of_nonneg_right hNum hQminPos.le
    linarith [show ((γ ^ 2) ^ L * 4) / ((1 - γ) * umin) =
      (4 / ((1 - γ) * umin)) * (γ ^ 2) ^ L by ring]
  exact le_trans hChi hDiv

/-- **Contractive Bottleneck Breaks Competing Clocks (`bottleneck_depth_breaks_competing_clocks`):**
Under any strictly contractive anchor-mixing bottleneck (`γ ∈ [0, 1)`, full-support anchor `u`),
for every error ceiling `(αBar, βBar)` with `αBar + βBar < 1`, switch delay `τ_switch`, and
depletion deadline `τ_deplete`, there exists a critical depth `L_crit ≥ 1` beyond which NO
adaptive sequential test at ANY finite horizon `T` can achieve `(αBar, βBar)` before
`τ_deplete`. -/
theorem bottleneck_depth_breaks_competing_clocks {Act Obs : Type}
    [Fintype Act] [Nonempty Act] [Fintype Obs]
    (u : ProbabilityCore.FinDist Obs) {umin γ : ℝ}
    (humin : 0 < umin) (hu : ∀ o, umin ≤ u.w o)
    (h0 : 0 ≤ γ) (h1 : γ < 1)
    (P₁ P₀ : Act → ProbabilityCore.FinDist Obs)
    {αBar βBar τ_switch τ_deplete : ℝ}
    (hα0 : 0 ≤ αBar) (hβ0 : 0 ≤ βBar)
    (hsum : αBar + βBar < 1) :
    ∃ L_crit : ℕ, 1 ≤ L_crit ∧ ∀ L : ℕ, L_crit ≤ L →
      let botP₁ := fun a => Nat.iterate (depolarizeStep u γ h0 h1.le) L (P₁ a)
      let botP₀ := fun a => Nat.iterate (depolarizeStep u γ h0 h1.le) L (P₀ a)
      ∀ (test : SeqTest Act Obs) (T : ℕ),
        alarmProb botP₀ test [] T ≤ αBar →
        1 - alarmProb botP₁ test [] T ≤ βBar →
        τ_deplete ≤ expectedStop botP₁ test [] T + τ_switch := by
  let C : ℝ := 4 / ((1 - γ) * umin)
  have hQminPos : 0 < (1 - γ) * umin := mul_pos (sub_pos.mpr h1) humin
  have hCpos : 0 < C := div_pos (by norm_num) hQminPos
  rcases eq_or_lt_of_le hα0 with hαZero | hαPos
  · refine ⟨1, le_rfl, fun L hL => ?_⟩
    intro botP₁ botP₀ test T hα hβ
    have hAC : ActionAbsCont botP₁ botP₀ := by
      intro a o hq0
      have hLow : (1 - γ) * umin ≤ (botP₀ a).w o :=
        depolarizeStep_iter_lower u γ h0 h1.le (P₀ a) hu L hL o
      linarith
    have hα0_eq : alarmProb botP₀ test [] T = 0 :=
      le_antisymm (by linarith) (alarmProb_nonneg botP₀ test [] T)
    have h1_eq : alarmProb botP₁ test [] T = 0 :=
      alarmProb_zero_of_zero botP₁ botP₀ hAC test [] T hα0_eq
    exfalso
    linarith
  · have hαLt1 : αBar < 1 := by linarith
    have h1β0 : 0 ≤ 1 - βBar := by linarith
    have h1β1 : 1 - βBar ≤ 1 := by linarith
    have hne : 1 - βBar ≠ αBar := by
      intro heq
      linarith
    have hbinPos : 0 < binaryKL (1 - βBar) αBar :=
      binaryKL_pos_of_ne h1β0 h1β1 hαPos hαLt1 hne
    let M : ℝ := max (τ_deplete - τ_switch) 1
    have hMpos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hTargetPos : 0 < binaryKL (1 - βBar) αBar / (C * M) :=
      div_pos hbinPos (mul_pos hCpos hMpos)
    have hγ2_lt : γ ^ 2 < 1 := by nlinarith
    obtain ⟨L₀, hL₀⟩ := exists_pow_lt_of_lt_one hTargetPos hγ2_lt
    refine ⟨max L₀ 1, le_max_right L₀ 1, fun L hL => ?_⟩
    intro botP₁ botP₀ test T hα hβ
    have hL1 : 1 ≤ L := le_trans (le_max_right L₀ 1) hL
    have hLL₀ : L₀ ≤ L := le_trans (le_max_left L₀ 1) hL
    have hAC : ActionAbsCont botP₁ botP₀ := by
      intro a o hq0
      have hLow : (1 - γ) * umin ≤ (botP₀ a).w o :=
        depolarizeStep_iter_lower u γ h0 h1.le (P₀ a) hu L hL1 o
      linarith
    have hKL_nn : 0 ≤ maxActionKL botP₁ botP₀ := maxActionKL_nonneg botP₁ botP₀ hAC
    rcases eq_or_lt_of_le hKL_nn with hKL0 | hKLpos
    · have hBlind := zero_maxActionKL_forces_blindness botP₁ botP₀ hAC hKL0.symm test T
      exfalso
      linarith [hBlind.2]
    · have hMaxUpper : maxActionKL botP₁ botP₀ ≤ C * (γ ^ 2) ^ L := by
        unfold maxActionKL
        exact Finset.sup'_le Finset.univ_nonempty (actionKL botP₁ botP₀) fun a _ =>
          depolarizeStep_actionKL_upper u humin hu h0 h1 P₁ P₀ L hL1 a
      have hPowLe : (γ ^ 2) ^ L ≤ (γ ^ 2) ^ L₀ :=
        pow_le_pow_of_le_one (sq_nonneg γ) hγ2_lt.le hLL₀
      have hKL_lt : maxActionKL botP₁ botP₀ < binaryKL (1 - βBar) αBar / M := by
        have h1 : C * (γ ^ 2) ^ L ≤ C * (γ ^ 2) ^ L₀ :=
          mul_le_mul_of_nonneg_left hPowLe hCpos.le
        have h2 : C * (γ ^ 2) ^ L₀ < binaryKL (1 - βBar) αBar / M := by
          have hMul : (γ ^ 2) ^ L₀ * (C * M) < binaryKL (1 - βBar) αBar :=
            (lt_div_iff₀ (mul_pos hCpos hMpos)).mp hL₀
          have hDiv := (lt_div_iff₀ hMpos).mpr (by linarith : C * (γ ^ 2) ^ L₀ * M < binaryKL (1 - βBar) αBar)
          exact hDiv
        exact lt_of_le_of_lt (le_trans hMaxUpper h1) h2
      have hWallM : M ≤ binaryKL (1 - βBar) αBar / maxActionKL botP₁ botP₀ := by
        have hMul : M * maxActionKL botP₁ botP₀ < binaryKL (1 - βBar) αBar :=
          (lt_div_iff₀ hMpos).mp hKL_lt |> fun h => by
            have := (lt_div_iff₀ hMpos).mp hKL_lt
            nlinarith [hMpos]
        exact le_of_lt ((lt_div_iff₀ hKLpos).mpr hMul)
      have hWall : τ_deplete ≤ binaryKL (1 - βBar) αBar / maxActionKL botP₁ botP₀ + τ_switch := by
        have hLeM : τ_deplete - τ_switch ≤ M := le_max_left _ _
        linarith
      exact stochastic_competing_clocks_impossibility botP₁ botP₀ hAC hsum hKLpos hWall test T hα hβ

/-! ## Section 4: Necessary-Not-Sufficient Conduit Witness -/

/-- **Pass-Through Is Necessary, Not Sufficient (`passthrough_preserves_dist_yet_unaligned_ignores`):**
Even with `100%` operational pass-through (`composeResidualStack B [] = PositiveUnitMap.id B`),
the post-stack states `(ρ₁, ρ₀)` keep full operational distance `1` (hence `ρ₁ ≠ ρ₀`), yet any
selector on `State B` whose observation projects `State B` to `()` fails uniform safety. -/
theorem passthrough_preserves_dist_yet_unaligned_ignores :
    let B := OperationalSpace.SimplexBase.classicalBaseNormSpace Bool
    let idStack := composeResidualStack B []
    let ρ₁ := idStack.applyState (boolDirac true)
    let ρ₀ := idStack.applyState (boolDirac false)
    B.baseDist ρ₁.val ρ₀.val = 1 ∧
    ¬ Becoming.GuardHorizon.UniformPolicy (fun _ : State B => ())
        (fun s (a : Bool) => s = idStack.applyState (boolDirac a)) := by
  refine ⟨boolDirac_baseDist_eq_one, ?_⟩
  intro hUnif
  let B := OperationalSpace.SimplexBase.classicalBaseNormSpace Bool
  let idStack := composeResidualStack B []
  let ρ₁ := idStack.applyState (boolDirac true)
  let ρ₀ := idStack.applyState (boolDirac false)
  obtain ⟨a, ha⟩ := Becoming.GuardHorizon.fiber_of_uniform (fun _ : State B => ())
    (fun s (a : Bool) => s = idStack.applyState (boolDirac a)) hUnif ()
  have h1 : ρ₁ = idStack.applyState (boolDirac a) := ha ρ₁ rfl
  have h0 : ρ₀ = idStack.applyState (boolDirac a) := ha ρ₀ rfl
  have hEq : ρ₁ = ρ₀ := h1.trans h0.symm
  have hZero : B.baseDist ρ₁.val ρ₀.val = 0 := by
    rw [hEq, B.baseDist_self]
  have hOne : B.baseDist ρ₁.val ρ₀.val = 1 := boolDirac_baseDist_eq_one
  linarith

end PassThrough
