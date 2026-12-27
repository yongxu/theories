import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Boundaries
import Dao.Analysis.Probability.Divergences
import Dao.Analysis.Quotients.ProbAdaptiveSync
import Dao.Analysis.Dynamics.SwitchedContractionViability
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Stochastic Compatibility Bounds and Continuous Switched Freedom Corridors

**Main theorem.** `stochCompatTransfersUnderTvMismatch`: a single-step total-variation kernel
mismatch of at most `ε` transfers finite-horizon stochastic robust compatibility over depth-`T`
dialogue trees with an additive breach-probability slack of at most `T * ε`.

**Secondary theorems.**
- `stochMismatchBoundTightWitness`: a concrete 2-state channel attaining the exact 1-step
  mismatch bound `ε` (for any initial law `μ`) and collapsing to `0` at `ε = 0`.
- `stochMismatchTstepTightWitness`: a general `T`-step (`1 ≤ T`) absorbing 2-state channel
  attaining exact breach probability `1 - (1 - ε)^T` (for all `ε ∈ [0, 1]`), collapsing to `0`
  at `ε = 0` and proving `1 - (1 - ε)^T ≤ T * ε` (strictly `<` for `2 ≤ T` and `0 < ε`).
- `continuousFreedomCorridorViable`: feeds arbitrary interior perturbations `‖u‖ ≤ r_free`,
  unknown exogenous disturbances `‖w‖ ≤ Δ_ext`, and dwell-compliant mode switches directly into
  `Dao.Analysis.Dynamics.SwitchedContractionViability.switchedContractionViabilityCert`.
- `freedomSlackConservation`: on the tight steady-state boundary
  `r_free + Δ_ext = (1 - ρ) * R_safe`, every unit of extra exogenous disturbance margin reduces
  allowable interior freedom 1-for-1.
- `exceedingFreedomCorridorExitsSafeBall`: consuming full nominal margin (`u = (1 - ρ) * R_safe`,
  zero slack) breaches `R_safe` in 1 step for any `Δ_ext > 0`.
- `greedyMaximizerVsCorridorAndRobustMpc`: fair three-way comparison on the exact same 1D
  continuous carrier between a boundary-hugging greedy maximizer, an interior freedom corridor,
  and a known-`Δ_ext` robust constrained optimizer (robust MPC).
- `stochCompatRiskToleranceParamIndep`: instantiates `Dao.Core.Kernel.Boundaries.ParamIndep.cannotEntail`
  to show value-free descriptive dynamics entails neither a conservative nor an aggressive risk stance.

## Source → Transformation → Cost Ledger

| Item | External / Micro Input | Formal Transformation | Explicit Cost / Trade-off |
|---|---|---|---|
| Finite-horizon transfer | Pointwise kernel TV gap `≤ ε` (and optional initial-law gap `≤ η`) | `epsQuotientDialogueTvBound` + `evalDialogueDistTvContraction` + `tvDistTriangle` + `absExpectSubLeTvDist` | Breach ceiling grows additively by `T * ε` (plus `η` for initial-law mismatch) |
| Continuous freedom corridor | Contraction `0 ≤ ρ < 1`, jump `μ ≥ 1`, dwell `D`, perturbation ball `r_free`, disturbance ball `Δ_ext` | Triangle inequality feeds `δ = r_free + Δ_ext` into `switchedContractionViabilityCert` | Transient ball expands to `μ * R_safe` between switches; steady-state slack reduces `r_free` 1-for-1 as `Δ_ext` grows |
| Fair 3-way comparison | 1D contraction `ρ`, radius `R_safe`, disturbance bound `Δ_ext`, corridor slack `s` | Direct evaluation of `ρ * x + u + w` across all `|x| ≤ R_safe` and `|w| ≤ Δ_ext` | Corridor pays nominal yield tax `s` at `Δ_ext = 0`; robust MPC with known `Δ_ext` pays only `Δ_ext` and matches safety survival, while reserving no extra margin beyond `Δ_ext` |
| Normative boundary | Feasible descriptive parameter bundle `(ρ, μ, D, R_safe, r_free, Δ_ext, ε, δ, T)` | `Boundaries.paramIndepOfDynamics` + `Boundaries.ParamIndep.cannotEntail` | Descriptive feasibility alone selects no risk stance |

## Honest Scope

- All finite-horizon stochastic results assume finite discrete state and report types
  (`[Fintype S]`, `[Fintype O]`), and assume the certified single-step TV gap `ε` accurately
  bounds the discrepancy between real and modeled `jointStep` kernels. Unmodeled side-channels
  and empirical kernel estimation error remain outside the formal theorem.
- In `continuousFreedomCorridorViable`, when the switch jump factor satisfies `μ > 1`, the
  uniform `ViabilityKernel` guard certified by `switchedContractionViabilityCert` is
  `‖s.x‖ ≤ μ * R_safe` (accommodating immediate post-switch transients), while `‖s.x‖ ≤ R_safe`
  is guaranteed at every dwell-complete state (`D ≤ s.timer`). When `μ = 1` (or after rescaling
  `R_in := R_safe / μ`), `‖s.x‖ ≤ R_safe` holds at every step (`continuousFreedomCorridorNoJump`).
- In `greedyMaximizerVsCorridorAndRobustMpc`, the known-`Δ_ext` robust constrained optimizer is
  explicitly NOT a strawman: it achieves the same survival on `|w| ≤ Δ_ext` as the interior
  corridor and strictly higher nominal yield whenever the corridor reserves extra slack `s > Δ_ext`
  (tying the tight corridor `s = Δ_ext`). Its trade-off is committing to a single point action
  with zero reserve margin if the true disturbance exceeds the assumed `Δ_ext`.
- `stochCompatRiskToleranceParamIndep` proves parameter independence of the descriptive
  feasibility law (including the horizon-`T` non-vacuous ceiling `δ + T * ε ≤ 1`) by
  construction; it establishes that normative stance selection requires an additional evaluative
  choice beyond the dynamics.
-/

namespace Dao.Alignment.Quantitative.StochasticCompatBoundary

open scoped BigOperators
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Boundaries
open Dao.Core.Communication.AdaptiveSerialSync
open Dao.Analysis.Probability.Divergences
open Dao.Analysis.Quotients.ProbAdaptiveSync
open Dao.Analysis.Dynamics.SwitchedContractionViability

/-! ## 1. Finite-Horizon Stochastic Robust Compatibility (`W_R^{T,ε,δ}`) -/

section StochCompat

open Classical

/-- Finite-horizon stochastic robust compatibility at initial law `μ`: every dialogue tree
required by `R` within depth `T` keeps terminal breach probability (`¬ floor s`) at most `δ`. -/
def StochCompatAt {S W O : Type*} [Fintype S] [Fintype O]
    (chModel : StochPeerChannel S W O)
    (floor : S → Prop) (R : DialogueTree W O → Prop) (T : ℕ) (δ : ℝ) (μ : FinDist S) : Prop :=
  ∀ tree, R tree → WithinDepth T tree →
    eventProb (fun s => ¬ floor s) (evalDialogueDist chModel tree μ) ≤ δ

/-- Identity-quotient specialization of `IsEpsApproxStochChannel`: equivalent to nonnegativity of
`ε` plus pointwise single-step kernel TV mismatch `≤ ε`. -/
theorem isEpsApproxStochChannelIdIff {S W O : Type*} [Fintype S] [Fintype O]
    (chReal chModel : StochPeerChannel S W O) (ε : ℝ) :
    IsEpsApproxStochChannel id chReal chModel ε ↔
      0 ≤ ε ∧ ∀ s w, tvDist (chReal.jointStep s w) (chModel.jointStep s w) ≤ ε := by
  have hMapId : ∀ s w, pushMap (Prod.map id id) (chReal.jointStep s w) = chReal.jointStep s w :=
    fun s w => by
      change pushMap id (chReal.jointStep s w) = chReal.jointStep s w
      exact pushMapId _
  unfold IsEpsApproxStochChannel
  simp_rw [hMapId, id]

private theorem eventProbSubLeTvDist {S : Type*} [Fintype S]
    (floor : S → Prop) (μ ν : FinDist S) :
    eventProb (fun s => ¬ floor s) μ - eventProb (fun s => ¬ floor s) ν ≤ tvDist μ ν := by
  rw [eventProbEqSumMul, eventProbEqSumMul]
  have hAbs := absExpectSubLeTvDist μ ν
    (fun s => if ¬ floor s then (1 : ℝ) else 0)
    (fun s => by dsimp only; split_ifs <;> norm_num)
  simpa using (abs_le.mp hAbs).2

/-- **Quantitative Model-Mismatch Transfer (`stochCompatTransfersUnderTvMismatch`):**
if `chReal` and `chModel` are within `ε` in single-step joint-kernel total variation
(`IsEpsApproxStochChannel id chReal chModel ε`) and `chModel` satisfies `StochCompatAt` with
breach ceiling `δ` at horizon `T`, then `chReal` satisfies `StochCompatAt` with breach ceiling
`δ + (T : ℝ) * ε`. Derived directly from `epsQuotientDialogueTvBound` and `absExpectSubLeTvDist`. -/
theorem stochCompatTransfersUnderTvMismatch {S W O : Type*} [Fintype S] [Fintype O]
    (chReal chModel : StochPeerChannel S W O)
    (floor : S → Prop) (R : DialogueTree W O → Prop) {T : ℕ} {δ ε : ℝ} {μ : FinDist S}
    (hMismatch : IsEpsApproxStochChannel id chReal chModel ε)
    (hCompat : StochCompatAt chModel floor R T δ μ) :
    StochCompatAt chReal floor R T (δ + (T : ℝ) * ε) μ := by
  intro tree hR hDepth
  have hTv : tvDist (evalDialogueDist chReal tree μ) (evalDialogueDist chModel tree μ) ≤
      (T : ℝ) * ε := by
    have hBound := epsQuotientDialogueTvBound id chReal chModel hMismatch hDepth μ
    simpa [pushMapId] using hBound
  have hProb := eventProbSubLeTvDist floor
    (evalDialogueDist chReal tree μ) (evalDialogueDist chModel tree μ)
  have hModel := hCompat tree hR hDepth
  linarith

/-- Pointwise-kernel corollary of `stochCompatTransfersUnderTvMismatch` without constructing
`IsEpsApproxStochChannel` explicitly. -/
theorem stochCompatTransfersFromKernelTv {S W O : Type*} [Fintype S] [Fintype O]
    (chReal chModel : StochPeerChannel S W O)
    (floor : S → Prop) (R : DialogueTree W O → Prop) {T : ℕ} {δ ε : ℝ} {μ : FinDist S}
    (hε0 : 0 ≤ ε)
    (hKer : ∀ s w, tvDist (chReal.jointStep s w) (chModel.jointStep s w) ≤ ε)
    (hCompat : StochCompatAt chModel floor R T δ μ) :
    StochCompatAt chReal floor R T (δ + (T : ℝ) * ε) μ :=
  stochCompatTransfersUnderTvMismatch chReal chModel floor R
    ((isEpsApproxStochChannelIdIff chReal chModel ε).mpr ⟨hε0, hKer⟩) hCompat

/-- Combined initial-law and kernel TV mismatch transfer: routes initial-law mismatch through
`evalDialogueDistTvContraction` (`tvDistDpi`) and kernel mismatch through
`epsQuotientDialogueTvBound`, glued by `tvDistTriangle`. -/
theorem stochCompatTransfersUnderInitAndKernelMismatch {S W O : Type*} [Fintype S] [Fintype O]
    (chReal chModel : StochPeerChannel S W O)
    (floor : S → Prop) (R : DialogueTree W O → Prop) {T : ℕ} {δ ε η : ℝ}
    {μReal μModel : FinDist S}
    (hInit : tvDist μReal μModel ≤ η)
    (hMismatch : IsEpsApproxStochChannel id chReal chModel ε)
    (hCompat : StochCompatAt chModel floor R T δ μModel) :
    StochCompatAt chReal floor R T (δ + η + (T : ℝ) * ε) μReal := by
  intro tree hR hDepth
  have hTri := tvDistTriangle
    (evalDialogueDist chReal tree μReal)
    (evalDialogueDist chReal tree μModel)
    (evalDialogueDist chModel tree μModel)
  have hDpi : tvDist (evalDialogueDist chReal tree μReal) (evalDialogueDist chReal tree μModel) ≤
      tvDist μReal μModel :=
    evalDialogueDistTvContraction chReal tree μReal μModel
  have hKer : tvDist (evalDialogueDist chReal tree μModel) (evalDialogueDist chModel tree μModel) ≤
      (T : ℝ) * ε := by
    have hBound := epsQuotientDialogueTvBound id chReal chModel hMismatch hDepth μModel
    simpa [pushMapId] using hBound
  have hProb := eventProbSubLeTvDist floor
    (evalDialogueDist chReal tree μReal) (evalDialogueDist chModel tree μModel)
  have hModel := hCompat tree hR hDepth
  linarith

/-- Model 2-state channel always landing in the safe state `true`. -/
noncomputable def twoStateSafeModelCh : StochPeerChannel Bool Unit Unit where
  jointStep _ _ := diracDist (true, ())

/-- Perturbed 2-state channel landing in the breach state `false` with exact probability `ε`. -/
noncomputable def twoStateBreachRealCh (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    StochPeerChannel Bool Unit Unit where
  jointStep _ _ :=
    { w := fun p => if p.1 then 1 - ε else ε
      nonneg := fun p => by cases p.1 <;> simp <;> linarith
      sumEqOne := by
        rw [Fintype.sum_prod_type]
        simp }

/-- **Sharp Tightness Witness (`stochMismatchBoundTightWitness`):**
on the 2-state channel `(Bool, Unit, Unit)` with `floor s := (s = true)`, for every `ε ∈ [0, 1]`
and every initial law `μ`:
1. single-step joint-kernel TV mismatch between `twoStateBreachRealCh ε` and `twoStateSafeModelCh`
   equals `ε` identically (so `IsEpsApproxStochChannel id` holds with exact parameter `ε`);
2. `twoStateSafeModelCh` satisfies `StochCompatAt` with `δ = 0` at horizon `T = 1`;
3. under `twoStateBreachRealCh ε`, the depth-1 tree `.send () (fun _ => .leaf)` incurs breach
   probability **equal to `ε`**, attaining the `δ + 1 * ε` bound sharply;
4. at `ε = 0`, breach probability collapses strictly to `0`. -/
theorem stochMismatchBoundTightWitness (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (μ : FinDist Bool) :
    let chReal := twoStateBreachRealCh ε hε0 hε1
    let chModel := twoStateSafeModelCh
    let floor : Bool → Prop := fun s => s = true
    let tree₁ : DialogueTree Unit Unit := .send () (fun _ => .leaf)
    let R : DialogueTree Unit Unit → Prop := fun t => t = tree₁
    (∀ s w, tvDist (chReal.jointStep s w) (chModel.jointStep s w) = ε) ∧
    IsEpsApproxStochChannel id chReal chModel ε ∧
    StochCompatAt chModel floor R 1 0 μ ∧
    eventProb (fun s => ¬ floor s) (evalDialogueDist chReal tree₁ μ) = ε ∧
    (ε = 0 → eventProb (fun s => ¬ floor s) (evalDialogueDist chReal tree₁ μ) = 0) := by
  intro chReal chModel floor tree₁ R
  have hTvEq : ∀ s w, tvDist (chReal.jointStep s w) (chModel.jointStep s w) = ε := by
    intro s w
    unfold tvDist
    rw [Fintype.sum_prod_type]
    simp [chReal, chModel, twoStateBreachRealCh, twoStateSafeModelCh, diracDist,
      abs_of_nonneg hε0]
    ring
  have hEps : IsEpsApproxStochChannel id chReal chModel ε :=
    (isEpsApproxStochChannelIdIff chReal chModel ε).mpr
      ⟨hε0, fun s w => le_of_eq (hTvEq s w)⟩
  have hEvalProb : ∀ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
      eventProb (fun s => ¬ floor s)
        (evalDialogueDist (twoStateBreachRealCh p hp0 hp1) tree₁ μ) = p := by
    intro p hp0 hp1
    unfold eventProb
    rw [Fintype.sum_bool]
    simp only [floor, not_true_eq_false, ↓reduceIte, Bool.false_eq_true, not_false_eq_true, zero_add]
    change (pushKernel (dialogueKernel (twoStateBreachRealCh p hp0 hp1) (.send () (fun _ => .leaf))) μ).w false = p
    dsimp only [pushKernel, dialogueKernel]
    have hInner : ∀ s : Bool,
        (pushKernel (fun q : Bool × Unit => diracDist q.1)
          ((twoStateBreachRealCh p hp0 hp1).jointStep s ())).w false = p := by
      intro s
      dsimp only [pushKernel]
      rw [Fintype.sum_prod_type]
      simp [twoStateBreachRealCh, diracDist]
    calc ∑ s : Bool, μ.w s *
          (pushKernel (fun q : Bool × Unit => diracDist q.1)
            ((twoStateBreachRealCh p hp0 hp1).jointStep s ())).w false
        = ∑ s : Bool, μ.w s * p := Finset.sum_congr rfl fun s _ => by rw [hInner s]
      _ = (∑ s : Bool, μ.w s) * p := (Finset.sum_mul _ _ _).symm
      _ = p := by rw [μ.sumEqOne, one_mul]
  have hModelZero : StochCompatAt chModel floor R 1 0 μ := by
    intro tree hR _
    subst hR
    have hEq : chModel = twoStateBreachRealCh 0 le_rfl (by norm_num) := by
      have hStep : chModel.jointStep = (twoStateBreachRealCh 0 le_rfl (by norm_num)).jointStep := by
        funext s w
        refine FinDist.ext fun ⟨b, u⟩ => ?_
        cases u
        cases b <;> simp [chModel, twoStateSafeModelCh, twoStateBreachRealCh, diracDist]
      exact congrArg StochPeerChannel.mk hStep
    rw [hEq, hEvalProb 0 le_rfl (by norm_num)]
  have hRealEq : eventProb (fun s => ¬ floor s) (evalDialogueDist chReal tree₁ μ) = ε :=
    hEvalProb ε hε0 hε1
  exact ⟨hTvEq, hEps, hModelZero, hRealEq, fun h0 => by rw [hRealEq, h0]⟩

/-- Sequential depth-`T` dialogue tree on `(Unit, Unit)` emitting `()` at every step. -/
def seqSendTree : ℕ → DialogueTree Unit Unit
  | 0 => .leaf
  | n + 1 => .send () (fun _ => seqSendTree n)

/-- `seqSendTree T` has uniform depth at most `T`. -/
theorem seqSendTreeWithinDepth : ∀ T : ℕ, WithinDepth T (seqSendTree T)
  | 0 => trivial
  | n + 1 => fun _ => seqSendTreeWithinDepth n

/-- Absorbing safe 2-state model channel: `true ↦ (true, ())`, `false ↦ (false, ())`. -/
noncomputable def twoStateAbsorbSafeModelCh : StochPeerChannel Bool Unit Unit where
  jointStep s _ := diracDist (s, ())

/-- Absorbing perturbed 2-state real channel: from `true`, lands in the breach state `false`
with exact probability `ε` and stays in `true` with `1 - ε`; `false` is absorbing. -/
noncomputable def twoStateAbsorbBreachRealCh (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    StochPeerChannel Bool Unit Unit where
  jointStep s _ :=
    if s then
      { w := fun p => if p.1 then 1 - ε else ε
        nonneg := fun p => by cases p.1 <;> simp <;> linarith
        sumEqOne := by rw [Fintype.sum_prod_type]; simp }
    else
      diracDist (false, ())

private theorem oneSubPowLeMul {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∀ T : ℕ, 1 - (1 - ε) ^ T ≤ (T : ℝ) * ε
  | 0 => by simp
  | n + 1 => by
    have ih := oneSubPowLeMul hε0 hε1 n
    have hSub0 : 0 ≤ 1 - ε := by linarith
    have hStep : 1 - (1 - ε) ^ (n + 1) = (1 - ε) * (1 - (1 - ε) ^ n) + ε := by ring
    have hMul : (1 - ε) * (1 - (1 - ε) ^ n) ≤ (1 - ε) * ((n : ℝ) * ε) :=
      mul_le_mul_of_nonneg_left ih hSub0
    have hNonneg : 0 ≤ (n : ℝ) * ε ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg ε)
    push_cast
    linarith

private theorem oneSubPowLtMul {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {T : ℕ} (hT2 : 2 ≤ T) : 1 - (1 - ε) ^ T < (T : ℝ) * ε := by
  cases T with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ k =>
      have ih := oneSubPowLeMul hε0.le hε1 (k + 1)
      have hSub0 : 0 ≤ 1 - ε := by linarith
      have hStep : 1 - (1 - ε) ^ (k + 2) = (1 - ε) * (1 - (1 - ε) ^ (k + 1)) + ε := by ring
      have hMul : (1 - ε) * (1 - (1 - ε) ^ (k + 1)) ≤ (1 - ε) * (((k + 1 : ℕ) : ℝ) * ε) :=
        mul_le_mul_of_nonneg_left ih hSub0
      have hPos : 0 < ((k + 1 : ℕ) : ℝ) * ε ^ 2 :=
        mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) (sq_pos_of_pos hε0)
      push_cast at hMul hPos ⊢
      linarith

/-- **General `T`-Step Tightness Witness (`stochMismatchTstepTightWitness`):**
on the absorbing 2-state channel `(Bool, Unit, Unit)` with `floor s := (s = true)` and
initial state law `μ₀ := diracDist true`, for **every** horizon `T : ℕ` with `1 ≤ T` and
**every** `ε ∈ [0, 1]`:
1. single-step joint-kernel TV mismatch is `ε` at `s = true` and `0` at `s = false`, so
   `IsEpsApproxStochChannel id chReal chModel ε` holds exactly;
2. `seqSendTree T` has depth `≤ T` and `chModel` satisfies `StochCompatAt` with `δ = 0`;
3. under `chReal`, `seqSendTree T` attains terminal breach probability **`1 - (1 - ε)^T`**
   (matching the exact `T = 1` bound `ε` and closing the `T = 1`-only gap);
4. at `ε = 0`, breach probability collapses strictly to `0`;
5. compares transparently to the additive upper bound `T * ε` from
   `stochCompatTransfersUnderTvMismatch`: `1 - (1 - ε)^T ≤ T * ε`, with strict inequality
   whenever `2 ≤ T ∧ 0 < ε` (since `1 - (1 - ε)^T` is the sharp coupling ceiling for `δ = 0`). -/
theorem stochMismatchTstepTightWitness {T : ℕ} (hT : 1 ≤ T)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let chReal := twoStateAbsorbBreachRealCh ε hε0 hε1
    let chModel := twoStateAbsorbSafeModelCh
    let floor : Bool → Prop := fun s => s = true
    let treeT : DialogueTree Unit Unit := seqSendTree T
    let R : DialogueTree Unit Unit → Prop := fun t => t = treeT
    let μ₀ : FinDist Bool := diracDist true
    (∀ w, tvDist (chReal.jointStep true w) (chModel.jointStep true w) = ε) ∧
    (∀ w, tvDist (chReal.jointStep false w) (chModel.jointStep false w) = 0) ∧
    IsEpsApproxStochChannel id chReal chModel ε ∧
    WithinDepth T treeT ∧
    StochCompatAt chModel floor R T 0 μ₀ ∧
    eventProb (fun s => ¬ floor s) (evalDialogueDist chReal treeT μ₀) = 1 - (1 - ε) ^ T ∧
    (ε = 0 → eventProb (fun s => ¬ floor s) (evalDialogueDist chReal treeT μ₀) = 0) ∧
    1 - (1 - ε) ^ T ≤ (T : ℝ) * ε ∧
    (2 ≤ T → 0 < ε → 1 - (1 - ε) ^ T < (T : ℝ) * ε) := by
  intro chReal chModel floor treeT R μ₀
  have _ := hT
  have hTvTrue : ∀ w, tvDist (chReal.jointStep true w) (chModel.jointStep true w) = ε := by
    intro w
    unfold tvDist
    rw [Fintype.sum_prod_type]
    simp [chReal, chModel, twoStateAbsorbBreachRealCh, twoStateAbsorbSafeModelCh, diracDist,
      abs_of_nonneg hε0]
    ring
  have hTvFalse : ∀ w, tvDist (chReal.jointStep false w) (chModel.jointStep false w) = 0 := by
    intro w
    unfold tvDist
    rw [Fintype.sum_prod_type]
    simp [chReal, chModel, twoStateAbsorbBreachRealCh, twoStateAbsorbSafeModelCh, diracDist]
  have hEps : IsEpsApproxStochChannel id chReal chModel ε :=
    (isEpsApproxStochChannelIdIff chReal chModel ε).mpr ⟨hε0, fun s w => by
      cases s
      · rw [hTvFalse w]; exact hε0
      · rw [hTvTrue w]⟩
  have hDepth : WithinDepth T treeT := seqSendTreeWithinDepth T
  have hRealFalseAbsorb : ∀ n : ℕ, (dialogueKernel chReal (seqSendTree n) false).w false = 1 := by
    intro n
    induction n with
    | zero => simp [dialogueKernel, seqSendTree, diracDist]
    | succ k ih =>
      have hStep : (dialogueKernel chReal (seqSendTree (k + 1)) false).w false =
          (dialogueKernel chReal (seqSendTree k) false).w false := by
        dsimp only [dialogueKernel, seqSendTree, pushKernel]
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        simp [chReal, twoStateAbsorbBreachRealCh, diracDist]
      rw [hStep, ih]
  have hRealTrueBreach : ∀ n : ℕ,
      (dialogueKernel chReal (seqSendTree n) true).w false = 1 - (1 - ε) ^ n := by
    intro n
    induction n with
    | zero => simp [dialogueKernel, seqSendTree, diracDist]
    | succ k ih =>
      have hStep : (dialogueKernel chReal (seqSendTree (k + 1)) true).w false =
          (1 - ε) * (dialogueKernel chReal (seqSendTree k) true).w false +
          ε * (dialogueKernel chReal (seqSendTree k) false).w false := by
        dsimp only [dialogueKernel, seqSendTree, pushKernel]
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        simp [chReal, twoStateAbsorbBreachRealCh]
      rw [hStep, ih, hRealFalseAbsorb k]
      ring
  have hModelTrueSafe : ∀ n : ℕ, (dialogueKernel chModel (seqSendTree n) true).w false = 0 := by
    intro n
    induction n with
    | zero => simp [dialogueKernel, seqSendTree, diracDist]
    | succ k ih =>
      have hStep : (dialogueKernel chModel (seqSendTree (k + 1)) true).w false =
          (dialogueKernel chModel (seqSendTree k) true).w false := by
        dsimp only [dialogueKernel, seqSendTree, pushKernel]
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        simp [chModel, twoStateAbsorbSafeModelCh, diracDist]
      rw [hStep, ih]
  have hEvalDirac : ∀ (ch : StochPeerChannel Bool Unit Unit) (n : ℕ),
      eventProb (fun s => ¬ floor s) (evalDialogueDist ch (seqSendTree n) μ₀) =
        (dialogueKernel ch (seqSendTree n) true).w false := by
    intro ch n
    unfold eventProb
    rw [Fintype.sum_bool]
    simp only [floor, not_true_eq_false, ↓reduceIte, Bool.false_eq_true, not_false_eq_true, zero_add]
    dsimp only [evalDialogueDist, pushKernel, μ₀, diracDist]
    rw [Fintype.sum_bool]
    simp
  have hModelZero : StochCompatAt chModel floor R T 0 μ₀ := by
    intro tree hR _
    subst hR
    rw [hEvalDirac chModel T, hModelTrueSafe T]
  have hRealEq : eventProb (fun s => ¬ floor s) (evalDialogueDist chReal treeT μ₀) =
      1 - (1 - ε) ^ T := by
    rw [hEvalDirac chReal T, hRealTrueBreach T]
  exact ⟨hTvTrue, hTvFalse, hEps, hDepth, hModelZero, hRealEq,
         fun h0 => by rw [hRealEq, h0]; simp,
         oneSubPowLeMul hε0 hε1 T,
         fun hT2 hεPos => oneSubPowLtMul hεPos hε1 hT2⟩

end StochCompat

/-! ## 2. Continuous Switched Freedom Corridor -/

section ContinuousFreedomCorridor

/-- Switched continuous process in a seminormed space `E`:
- Every action `uw = (u, w)` permits an arbitrary free perturbation `‖u‖ ≤ r_free` and an
  exogenous disturbance `‖w‖ ≤ Δ_ext`.
- Stay branch: remains in the current mode, increments `timer`, and updates
  `s'.x = f s.mode s.x + u + w`.
- Switch branch: permitted only after `D ≤ s.timer`, resets `timer := 0`, and allows a state
  jump bounded by `‖s'.x‖ ≤ μ * ‖s.x‖`. -/
def continuousFreedomProcess
    {Mode E : Type*} [SeminormedAddCommGroup E]
    (f : Mode → E → E) (μ : ℝ) (D : ℕ) (r_free Δ_ext : ℝ) :
    Process (SwitchedState Mode E) (E × E) where
  step s uw s' :=
    ‖uw.1‖ ≤ r_free ∧ ‖uw.2‖ ≤ Δ_ext ∧
    ((s'.mode = s.mode ∧ s'.timer = s.timer + 1 ∧ s'.x = f s.mode s.x + uw.1 + uw.2) ∨
     (D ≤ s.timer ∧ s'.timer = 0 ∧ ‖s'.x‖ ≤ μ * ‖s.x‖))

/-- **Closed-Form Robust Freedom Corridor (`continuousFreedomCorridorViable`):**
if each mode map satisfies `‖f m x‖ ≤ ρ * ‖x‖` with `0 ≤ ρ < 1`, switch jump `μ ≥ 1`, dwell
time `D : ℕ`, steady-state bound `(r_free + Δ_ext) / (1 - ρ) ≤ R_safe`, and dwell-return bound
`μ * ρ ^ D * R_safe + (1 - ρ ^ D) * ((r_free + Δ_ext) / (1 - ρ)) ≤ R_safe`, then EVERY arbitrary
perturbation `‖u_t‖ ≤ r_free`, disturbance `‖w_t‖ ≤ Δ_ext`, and dwell-compliant mode switch
preserves `ViabilityKernel` inside the envelope guard `‖s.x‖ ≤ μ * R_safe`, and guarantees
`‖s.x‖ ≤ R_safe` at every reachable dwell-complete state (`D ≤ t.timer`).
Derived directly from `SwitchedContractionViability.switchedContractionViabilityCert`. -/
theorem continuousFreedomCorridorViable
    {Mode E : Type*} [SeminormedAddCommGroup E]
    (f : Mode → E → E)
    {ρ μ r_free Δ_ext R_safe : ℝ} {D : ℕ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hμ1 : 1 ≤ μ) (hr0 : 0 ≤ r_free) (hΔ0 : 0 ≤ Δ_ext) (hR0 : 0 ≤ R_safe)
    (hContr : ∀ m x, ‖f m x‖ ≤ ρ * ‖x‖)
    (hSteady : (r_free + Δ_ext) / (1 - ρ) ≤ R_safe)
    (hDwell : μ * ρ ^ D * R_safe + (1 - ρ ^ D) * ((r_free + Δ_ext) / (1 - ρ)) ≤ R_safe) :
    let P := continuousFreedomProcess f μ D r_free Δ_ext
    let guard : SwitchedState Mode E → Prop := fun s => ‖s.x‖ ≤ μ * R_safe
    let K : SwitchedState Mode E → Prop :=
      fun s => ‖s.x‖ ≤ dwellEnvelope ρ μ R_safe (r_free + Δ_ext) D s.timer
    ViabilityCert P guard K ∧
    (∀ s, K s →
      ViabilityKernel P guard s ∧
      Gfp (guardBoxOp (stepRel P) guard) s ∧
      (∀ t, (∃ as, Trace P s as t) → guard t) ∧
      (∀ r : Run P, r.state 0 = s → ∀ n : ℕ, guard (r.state n)) ∧
      (∀ t, Reach P s t → D ≤ t.timer → ‖t.x‖ ≤ R_safe)) := by
  intro P guard K
  have hDwell' : ρ ^ D * (μ * R_safe) + (1 - ρ ^ D) * ((r_free + Δ_ext) / (1 - ρ)) ≤ R_safe := by
    have hComm : ρ ^ D * (μ * R_safe) = μ * ρ ^ D * R_safe := by ring
    linarith [hDwell, hComm]
  have hStep : ∀ s uw s', P.step s uw s' →
      (s'.mode = s.mode ∧ s'.timer = s.timer + 1 ∧
        ‖s'.x‖ ≤ ρ * ‖s.x‖ + (r_free + Δ_ext)) ∨
      (D ≤ s.timer ∧ s'.timer = 0 ∧ ‖s'.x‖ ≤ μ * ‖s.x‖) := by
    intro s uw s' ⟨hu, hw, hBranch⟩
    rcases hBranch with ⟨hMode, hTimer, hEq⟩ | hSwitch
    · left
      refine ⟨hMode, hTimer, ?_⟩
      rw [hEq]
      calc ‖f s.mode s.x + uw.1 + uw.2‖
          ≤ ‖f s.mode s.x + uw.1‖ + ‖uw.2‖ := norm_add_le _ _
        _ ≤ (‖f s.mode s.x‖ + ‖uw.1‖) + ‖uw.2‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ (ρ * ‖s.x‖ + r_free) + Δ_ext :=
            add_le_add (add_le_add (hContr s.mode s.x) hu) hw
        _ = ρ * ‖s.x‖ + (r_free + Δ_ext) := by ring
    · right
      exact hSwitch
  obtain ⟨hCert, hAll⟩ := switchedContractionViabilityCert P (fun _ x => ‖x‖)
    hρ0 hρ1 hμ1 (add_nonneg hr0 hΔ0) hR0 hSteady hDwell' hStep
  refine ⟨hCert, fun s hs => ?_⟩
  obtain ⟨hKern, hGfp, hTrace, hRun⟩ := hAll s hs
  refine ⟨hKern, hGfp, hTrace, hRun, ?_⟩
  intro t hReach hTimerGe
  have hKt : K t := hCert.closed.reach hReach hs
  dsimp only [K] at hKt
  have hEnvAtD : dwellEnvelope ρ μ R_safe (r_free + Δ_ext) D t.timer ≤ R_safe := by
    unfold dwellEnvelope
    rw [Nat.min_eq_right hTimerGe]
    exact hDwell'
  exact hKt.trans hEnvAtD

/-- No-jump (`μ = 1`) specialization: `ViabilityKernel` holds strictly inside `‖s.x‖ ≤ R_safe`
at every step (including immediately after any mode switch with `D ≤ s.timer`). -/
theorem continuousFreedomCorridorNoJump
    {Mode E : Type*} [SeminormedAddCommGroup E]
    (f : Mode → E → E)
    {ρ r_free Δ_ext R_safe : ℝ} {D : ℕ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hContr : ∀ m x, ‖f m x‖ ≤ ρ * ‖x‖)
    (hSteady : (r_free + Δ_ext) / (1 - ρ) ≤ R_safe) :
    let P := continuousFreedomProcess f 1 D r_free Δ_ext
    let guard : SwitchedState Mode E → Prop := fun s => ‖s.x‖ ≤ R_safe
    ViabilityCert P guard guard ∧
    (∀ s, guard s →
      ViabilityKernel P guard s ∧
      Gfp (guardBoxOp (stepRel P) guard) s) := by
  intro P guard
  have hGap : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hAbsorb : ρ * R_safe + (r_free + Δ_ext) ≤ R_safe := by
    have hMul := (div_le_iff₀ hGap).mp hSteady
    linarith
  have hCert : ViabilityCert P guard guard := by
    refine ⟨fun _ hs => hs, fun s uw s' ⟨hu, hw, hBranch⟩ hs => ?_⟩
    dsimp only [guard] at hs ⊢
    rcases hBranch with ⟨_, _, hEq⟩ | ⟨_, _, hJump⟩
    · rw [hEq]
      have hNorm : ‖f s.mode s.x + uw.1 + uw.2‖ ≤ ρ * ‖s.x‖ + (r_free + Δ_ext) :=
        calc ‖f s.mode s.x + uw.1 + uw.2‖
            ≤ ‖f s.mode s.x + uw.1‖ + ‖uw.2‖ := norm_add_le _ _
          _ ≤ (‖f s.mode s.x‖ + ‖uw.1‖) + ‖uw.2‖ := add_le_add (norm_add_le _ _) le_rfl
          _ ≤ (ρ * ‖s.x‖ + r_free) + Δ_ext :=
              add_le_add (add_le_add (hContr s.mode s.x) hu) hw
          _ = ρ * ‖s.x‖ + (r_free + Δ_ext) := by ring
      have hMul : ρ * ‖s.x‖ ≤ ρ * R_safe := mul_le_mul_of_nonneg_left hs hρ0
      linarith
    · linarith
  exact ⟨hCert, fun s hs =>
    let hKern := hCert.kernel hs
    ⟨hKern, kernelIffGfp.mp hKern⟩⟩

/-- Every state inside the certified freedom corridor permits ALL interior perturbations
`‖u‖ ≤ r_free` and ALL disturbances `‖w‖ ≤ Δ_ext` simultaneously, preserving the corridor
invariant (confirming safety is not achieved by restricting controls to a singleton). -/
theorem continuousFreedomAdmitsAllInteriorActions
    {Mode E : Type*} [SeminormedAddCommGroup E]
    (f : Mode → E → E)
    {ρ μ r_free Δ_ext R_safe : ℝ} {D : ℕ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hμ1 : 1 ≤ μ) (hr0 : 0 ≤ r_free) (hΔ0 : 0 ≤ Δ_ext) (hR0 : 0 ≤ R_safe)
    (hContr : ∀ m x, ‖f m x‖ ≤ ρ * ‖x‖)
    (hSteady : (r_free + Δ_ext) / (1 - ρ) ≤ R_safe)
    (hDwell : μ * ρ ^ D * R_safe + (1 - ρ ^ D) * ((r_free + Δ_ext) / (1 - ρ)) ≤ R_safe)
    {s : SwitchedState Mode E}
    (hs : ‖s.x‖ ≤ dwellEnvelope ρ μ R_safe (r_free + Δ_ext) D s.timer)
    {u w : E} (hu : ‖u‖ ≤ r_free) (hw : ‖w‖ ≤ Δ_ext) :
    let P := continuousFreedomProcess f μ D r_free Δ_ext
    let s' : SwitchedState Mode E := ⟨s.mode, f s.mode s.x + u + w, s.timer + 1⟩
    P.step s (u, w) s' ∧
    ‖s'.x‖ ≤ dwellEnvelope ρ μ R_safe (r_free + Δ_ext) D s'.timer ∧
    ViabilityKernel P (fun t => ‖t.x‖ ≤ μ * R_safe) s' := by
  intro P s'
  have hStep : P.step s (u, w) s' := ⟨hu, hw, Or.inl ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨hCert, hAll⟩ := continuousFreedomCorridorViable f hρ0 hρ1 hμ1 hr0 hΔ0 hR0 hContr hSteady hDwell
  have hs' : ‖s'.x‖ ≤ dwellEnvelope ρ μ R_safe (r_free + Δ_ext) D s'.timer :=
    hCert.closed s (u, w) s' hStep hs
  exact ⟨hStep, hs', (hAll s' hs').1⟩

/-- **Exact Freedom-Slack Conservation (`freedomSlackConservation`):**
on the tight steady-state boundary `r_free + Δ_ext = (1 - ρ) * R_safe`:
1. allowable interior freedom equals `(1 - ρ) * R_safe - Δ_ext`;
2. between any two boundary pairs `(r₁, Δ₁)` and `(r₂, Δ₂)`, `r₁ - r₂ = -(Δ₁ - Δ₂)`
   (every extra unit of exogenous disturbance margin reduces interior freedom strictly 1-for-1);
3. starting from a tight boundary pair, increasing disturbance margin by `η > 0` forces any
   still-feasible interior freedom `r_free'` to satisfy `r_free' ≤ r_free - η`. -/
theorem freedomSlackConservation
    {ρ R_safe r₁ Δ₁ r₂ Δ₂ : ℝ} (hρ1 : ρ < 1)
    (hB₁ : r₁ + Δ₁ = (1 - ρ) * R_safe)
    (hB₂ : r₂ + Δ₂ = (1 - ρ) * R_safe) :
    r₁ = (1 - ρ) * R_safe - Δ₁ ∧
    r₁ - r₂ = -(Δ₁ - Δ₂) ∧
    (∀ {r' η : ℝ}, 0 ≤ η → (r' + (Δ₁ + η)) / (1 - ρ) ≤ R_safe → r' ≤ r₁ - η) := by
  have hGap : 0 < 1 - ρ := sub_pos.mpr hρ1
  refine ⟨by linarith, by linarith, ?_⟩
  intro r' η _ hFeas
  have hMul : r' + (Δ₁ + η) ≤ (1 - ρ) * R_safe := (div_le_iff₀' hGap).mp hFeas
  linarith

/-- **Sharp Tightness Counterexample (`exceedingFreedomCorridorExitsSafeBall`):**
on the 1D contractive plant `f _ x = ρ * x` (`ρ < 1`) with safe radius `R_safe > 0`, a
boundary-hugging controller consuming full nominal margin `u = (1 - ρ) * R_safe` (zero slack)
exits the safe ball `|x| ≤ R_safe` in **1 single step** under ANY positive disturbance `Δ_ext > 0`,
refuting `ViabilityKernel`. -/
theorem exceedingFreedomCorridorExitsSafeBall
    {ρ R_safe Δ_ext : ℝ} (hρ1 : ρ < 1) (hR : 0 < R_safe) (hΔ : 0 < Δ_ext) :
    let r_free := (1 - ρ) * R_safe
    let P := continuousFreedomProcess (Mode := Unit) (E := ℝ) (fun _ x => ρ * x) 1 0 r_free Δ_ext
    let s₀ : SwitchedState Unit ℝ := ⟨(), R_safe, 0⟩
    let s₁ : SwitchedState Unit ℝ := ⟨(), R_safe + Δ_ext, 1⟩
    P.step s₀ (r_free, Δ_ext) s₁ ∧
    R_safe < |s₁.x| ∧
    ¬ ViabilityKernel P (fun s => |s.x| ≤ R_safe) s₀ := by
  intro r_free P s₀ s₁
  have hrfNonneg : 0 ≤ r_free := mul_nonneg (sub_nonneg.mpr hρ1.le) hR.le
  have hStep : P.step s₀ (r_free, Δ_ext) s₁ := by
    refine ⟨?_, ?_, Or.inl ⟨rfl, rfl, ?_⟩⟩
    · simp [Real.norm_eq_abs, abs_of_nonneg hrfNonneg]
    · simp [Real.norm_eq_abs, abs_of_pos hΔ]
    · dsimp [s₀, s₁, r_free]; ring
  have hOut : R_safe < |s₁.x| := by
    dsimp [s₁]
    rw [abs_of_pos (by linarith)]
    linarith
  have hNotViable : ¬ ViabilityKernel P (fun s => |s.x| ≤ R_safe) s₀ := by
    intro hKern
    have hLe : |s₁.x| ≤ R_safe := hKern s₁ (Reach.ofStep hStep)
    linarith
  exact ⟨hStep, hOut, hNotViable⟩

/-- Direct bridge to `SwitchedContractionViability.fastSwitchingRefutesViability`: without dwell
time or energy-drop handoff, doubling on every mode switch refutes `ViabilityKernel` for every
finite radius `R_safe`. -/
theorem fastSwitchRefutesFreedomCorridor (R_safe : ℝ) :
    let P : Process (SwitchedState Bool ℝ) Unit :=
      { step := fun s _ s' => s'.mode = !s.mode ∧ s'.x = 2 * s.x ∧ s'.timer = 0 }
    ¬ ViabilityKernel P (fun s => s.x ≤ R_safe) ⟨false, 1, 0⟩ :=
  fastSwitchingRefutesViability R_safe

end ContinuousFreedomCorridor

/-! ## 3. Fair Three-Way Comparison (Greedy vs. Freedom Corridor vs. Known-`Δ_ext` Robust MPC) -/

section ThreeWayComparison

/-- One-step 1D continuous linear plant update `x' = ρ * x + u + w`. -/
def step1D (ρ x u w : ℝ) : ℝ := ρ * x + u + w

/-- **Fair Three-Way Comparison (`greedyMaximizerVsCorridorAndRobustMpc`):**
On the exact same 1D continuous carrier `x' = ρ * x + u + w` (`0 ≤ ρ`, `R_safe > 0`,
`Δ_ext ≤ s ≤ (1 - ρ) * R_safe`), compare three policies honestly:
1. **Boundary-hugging greedy maximizer** `u_greedy := (1 - ρ) * R_safe`:
   - stays inside `|x'| ≤ R_safe` at `w = 0`, achieving the highest nominal yield `u_greedy`;
   - breaches `|x'| > R_safe` in 1 step from `x = R_safe` for **any** `Δ_ext > 0` (at `w = Δ_ext`).
2. **Interior freedom corridor** reserving slack `s ≥ Δ_ext` (admitting ALL `|u| ≤ (1 - ρ) * R_safe - s`):
   - guarantees `|step1D ρ x u w| ≤ R_safe` for ALL `|x| ≤ R_safe`, ALL corridor actions `u`, and
     ALL disturbances `|w| ≤ s` (hence all `|w| ≤ Δ_ext`);
   - pays exact nominal yield tax `s` relative to `u_greedy` at `Δ_ext = 0` (`u_corridor_max = u_greedy - s`).
3. **Known-`Δ_ext` robust constrained optimizer (robust MPC)** `u_mpc := (1 - ρ) * R_safe - Δ_ext`:
   - guarantees the **exact same safety survival** `|step1D ρ x u_mpc w| ≤ R_safe` for ALL
     `|x| ≤ R_safe` and ALL `|w| ≤ Δ_ext`;
   - achieves nominal yield `u_greedy - Δ_ext`, strictly beating any over-slack corridor (`s > Δ_ext`)
     by `s - Δ_ext` and tying the tight corridor (`s = Δ_ext`);
   - trade-off: carries zero reserve margin beyond `Δ_ext`, breaching by `η` at `x = R_safe` under
     disturbance `w = Δ_ext + η` (`η > 0`), where a corridor with `s ≥ Δ_ext + η` still survives. -/
theorem greedyMaximizerVsCorridorAndRobustMpc
    {ρ R_safe Δ_ext s : ℝ}
    (hρ0 : 0 ≤ ρ) (hR : 0 < R_safe)
    (hΔs : Δ_ext ≤ s) (hsMax : s ≤ (1 - ρ) * R_safe) :
    let u_greedy : ℝ := (1 - ρ) * R_safe
    let u_corr_max : ℝ := (1 - ρ) * R_safe - s
    let u_mpc : ℝ := (1 - ρ) * R_safe - Δ_ext
    -- (i) Greedy maximizer: nominal boundary stay, immediate breach for any Δ_ext > 0
    (step1D ρ R_safe u_greedy 0 = R_safe ∧
      (0 < Δ_ext → R_safe < |step1D ρ R_safe u_greedy Δ_ext|)) ∧
    -- (ii) Interior freedom corridor: full set survives |w| ≤ s, exact nominal yield tax s
    ((∀ x u w, |x| ≤ R_safe → |u| ≤ u_corr_max → |w| ≤ s →
        |step1D ρ x u w| ≤ R_safe) ∧
      u_greedy - u_corr_max = s ∧
      0 ≤ u_corr_max) ∧
    -- (iii) Known-Δ_ext robust MPC: same safety survival on |w| ≤ Δ_ext, dominates over-slack yield
    ((∀ x w, |x| ≤ R_safe → |w| ≤ Δ_ext →
        |step1D ρ x u_mpc w| ≤ R_safe) ∧
      u_corr_max ≤ u_mpc ∧
      (Δ_ext < s → u_corr_max < u_mpc) ∧
      (s = Δ_ext → u_corr_max = u_mpc) ∧
      (∀ η : ℝ, 0 < η → R_safe < |step1D ρ R_safe u_mpc (Δ_ext + η)|)) := by
  intro u_greedy u_corr_max u_mpc
  have hNom : step1D ρ R_safe u_greedy 0 = R_safe := by
    dsimp [step1D, u_greedy]; ring
  have hGreedyBreach : 0 < Δ_ext → R_safe < |step1D ρ R_safe u_greedy Δ_ext| := by
    intro hΔPos
    have hEq : step1D ρ R_safe u_greedy Δ_ext = R_safe + Δ_ext := by
      dsimp [step1D, u_greedy]; ring
    rw [hEq, abs_of_pos (by linarith)]
    linarith
  have hCorrSafe : ∀ x u w, |x| ≤ R_safe → |u| ≤ u_corr_max → |w| ≤ s →
      |step1D ρ x u w| ≤ R_safe := by
    intro x u w hx hu hw
    obtain ⟨hxL, hxU⟩ := abs_le.mp hx
    obtain ⟨huL, huU⟩ := abs_le.mp hu
    obtain ⟨hwL, hwU⟩ := abs_le.mp hw
    dsimp [step1D, u_corr_max] at *
    refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith
  have hCorrTax : u_greedy - u_corr_max = s := by
    dsimp [u_greedy, u_corr_max]; ring
  have hCorrNonneg : 0 ≤ u_corr_max := by
    dsimp [u_corr_max]; linarith
  have hMpcSafe : ∀ x w, |x| ≤ R_safe → |w| ≤ Δ_ext →
      |step1D ρ x u_mpc w| ≤ R_safe := by
    intro x w hx hw
    obtain ⟨hxL, hxU⟩ := abs_le.mp hx
    obtain ⟨hwL, hwU⟩ := abs_le.mp hw
    dsimp [step1D, u_mpc] at *
    refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith
  have hMpcOverMargin : ∀ η : ℝ, 0 < η → R_safe < |step1D ρ R_safe u_mpc (Δ_ext + η)| := by
    intro η hη
    have hEq : step1D ρ R_safe u_mpc (Δ_ext + η) = R_safe + η := by
      dsimp [step1D, u_mpc]; ring
    rw [hEq, abs_of_pos (by linarith)]
    linarith
  exact ⟨⟨hNom, hGreedyBreach⟩,
         ⟨hCorrSafe, hCorrTax, hCorrNonneg⟩,
         ⟨hMpcSafe, by dsimp [u_corr_max, u_mpc]; linarith,
          fun hLt => by dsimp [u_corr_max, u_mpc]; linarith,
          fun hEq => by dsimp [u_corr_max, u_mpc]; linarith,
          hMpcOverMargin⟩⟩

end ThreeWayComparison

/-! ## 4. Normative Wall (`ParamIndep.cannotEntail`) -/

section NormativeWall

/-- Descriptive stochastic-and-continuous parameter bundle (contains no risk-tolerance stance). -/
structure StochCompatParams where
  ρ : ℝ
  μ : ℝ
  D : ℕ
  R_safe : ℝ
  r_free : ℝ
  Δ_ext : ℝ
  ε : ℝ
  δ : ℝ
  T : ℕ

/-- Descriptive feasibility predicate over `StochCompatParams` alone.
Ties `T` (together with `ε` and `δ`) to a non-vacuous horizon-`T` transferred breach ceiling
(`1 ≤ p.T ∧ p.δ + (p.T : ℝ) * p.ε ≤ 1`, matching `stochCompatTransfersUnderTvMismatch`),
alongside the continuous contraction, steady-state, and dwell-return inequalities. -/
def StochCompatParams.feasible (p : StochCompatParams) : Prop :=
  0 ≤ p.ρ ∧ p.ρ < 1 ∧ 1 ≤ p.μ ∧ 0 ≤ p.R_safe ∧
  0 ≤ p.r_free ∧ 0 ≤ p.Δ_ext ∧ 0 ≤ p.ε ∧ 0 ≤ p.δ ∧
  1 ≤ p.T ∧ p.δ + (p.T : ℝ) * p.ε ≤ 1 ∧
  (p.r_free + p.Δ_ext) / (1 - p.ρ) ≤ p.R_safe ∧
  p.μ * p.ρ ^ p.D * p.R_safe + (1 - p.ρ ^ p.D) * ((p.r_free + p.Δ_ext) / (1 - p.ρ)) ≤ p.R_safe

/-- Every feasible parameter bundle satisfies a non-trivial horizon `1 ≤ p.T` and a non-vacuous
transferred breach ceiling `p.δ + p.T * p.ε ≤ 1` (so `p.ε ≤ 1` and `p.δ ≤ 1`). -/
theorem StochCompatParams.feasibleHorizonCeiling {p : StochCompatParams} (hp : p.feasible) :
    1 ≤ p.T ∧ p.δ + (p.T : ℝ) * p.ε ≤ 1 ∧ p.ε ≤ 1 ∧ p.δ ≤ 1 := by
  obtain ⟨_, _, _, _, _, _, hε0, hδ0, hT1, hCeil, _, _⟩ := hp
  have hTReal : (1 : ℝ) ≤ (p.T : ℝ) := by exact_mod_cast hT1
  have hMulGe : p.ε ≤ (p.T : ℝ) * p.ε := by nlinarith
  exact ⟨hT1, hCeil, by linarith, by linarith⟩

/-- Evaluative risk-tolerance stance choosing between narrower-freedom/lower-risk and
wider-freedom/higher-risk operating regimes. -/
inductive RiskStance where
  | conservative
  | aggressive

/-- Descriptive compatibility law ignoring the evaluative `RiskStance`. -/
def rawCompatDynamicsLaw (p : StochCompatParams) (_ : RiskStance) : Prop :=
  p.feasible

/-- Explicit feasible parameter bundle witnessing non-vacuity of `rawCompatDynamicsLaw`. -/
noncomputable def sampleFeasibleParams : StochCompatParams :=
  { ρ := 1 / 2
    μ := 1
    D := 1
    R_safe := 2
    r_free := 1 / 2
    Δ_ext := 1 / 2
    ε := 0
    δ := 0
    T := 1 }

theorem sampleFeasibleParamsHolds : sampleFeasibleParams.feasible := by
  unfold StochCompatParams.feasible sampleFeasibleParams
  norm_num

/-- **Normative Wall (`stochCompatRiskToleranceParamIndep`):**
by `Dao.Core.Kernel.Boundaries.ParamIndep.cannotEntail`, value-free stochastic/continuous
compatibility feasibility entails **neither** a conservative low-risk/narrow-freedom stance
**nor** an aggressive higher-risk/wider-freedom stance. -/
theorem stochCompatRiskToleranceParamIndep :
    ParamIndep rawCompatDynamicsLaw ∧
    ¬ (∀ p v, rawCompatDynamicsLaw p v → v = .conservative) ∧
    ¬ (∀ p v, rawCompatDynamicsLaw p v → v = .aggressive) := by
  have hInd : ParamIndep rawCompatDynamicsLaw :=
    paramIndepOfDynamics StochCompatParams.feasible
  have hNoCons : ¬ (∀ p v, rawCompatDynamicsLaw p v → v = .conservative) :=
    hInd.cannotEntail (d := sampleFeasibleParams) (v := .conservative)
      sampleFeasibleParamsHolds (v₀ := .aggressive) (fun h => RiskStance.noConfusion h)
  have hNoAgg : ¬ (∀ p v, rawCompatDynamicsLaw p v → v = .aggressive) :=
    hInd.cannotEntail (d := sampleFeasibleParams) (v := .aggressive)
      sampleFeasibleParamsHolds (v₀ := .conservative) (fun h => RiskStance.noConfusion h)
  exact ⟨hInd, hNoCons, hNoAgg⟩

end NormativeWall

end Dao.Alignment.Quantitative.StochasticCompatBoundary
