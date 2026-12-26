import Dao.Core.Structure.UnifiedDynamicsBus
import Dao.Core.Structure.SpineBus
import Dao.Core.Kernel.BeliefFilter
import Dao.Core.Structure.SurgicalIntervention
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.FiniteLog
import Dao.Analysis.Probability.Divergences
import Dao.Analysis.Quotients.QuantitativeLift
import Dao.Analysis.Quotients.DeterministicQuotientBridge
import Dao.Analysis.Quotients.AdaptiveQuotientRollout
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Composable Morphism Tower: `DynHom → ApproxDynHom(ε) → StochDynHom(ε)`

**Main theorem.** `approxGuardMarginBound`: across any `T`-step history-dependent macro rollout through a `StochDynHom` with step error `ε`, pulled-back micro guard probability stays at least `δ - T * ε`.

Unifies Rank-0 exact relational dynamics (`Dao.Core.*`) and Rank-1 quantitative
stochastic quotients (`Dao.Analysis.*`) through a single composable
morphism tower with exact `ε = 0` recovery and sharp finite counterexamples.

## Proved Inside This Model

1. **Deterministic & Stochastic Morphism Tower:**
   - `DetDynSys`, `StochSys`, `ApproxDynHom`, `StochDynHom`.
   - `StochDynHom.id` (`ε = 0`) and `StochDynHom.comp` (`ε₁ + ε₂`, via `pushMapComp`,
     `tvDistTriangle`, and `tvDistPushMapLe` data processing).
   - `dynHomToApproxZero` and `approxDynHomToStoch` embedding the exact and semi-deterministic
     rungs into `StochDynHom`. The exact rung embeds only under the extra premise `hActPres`
     (same-action step equality), which a `DynHom` does not supply.
   - `compTightnessWitness` proving exact attainability of `ε₁ + ε₂` on `Fin 3`.
2. **Multi-Level Coarse-Graining Error Composition:**
   - `StochChain` folding any finite chain of approximate morphisms with errors `ε₁, …, ε_k` into
     a single `StochDynHom` of error `εs.sum`.
   - `multiLevelRolloutTvBound` (fixed-action `T`-step TV ≤ `T * εs.sum`), plus open-loop
     (`multiLevelActionSeqTvBound`), deterministic/stochastic Markov feedback
     (`multiLevelMarkovPolicyTvBound`, `multiLevelStochMarkovPolicyTvBound`), and history-dependent
     adaptive macro policy (`multiLevelAdaptiveHistoryTvBound`, `multiLevelAdaptiveTerminalTvBound`)
     corollaries delegating directly to `AdaptiveQuotientRollout`.
   - `multiLevelChainRecoversExactZero` when every hop has `ε = 0`.
3. **Trajectory-Wide Guard Margin Transfer & Deadline Shift:**
   - `eventProb`, `absEventProbSubLeTv` (variational TV-event bound / one direction of Scheffé's
     lemma), and `allSafeTraj` (staying inside `guard` across all steps `0, …, T`).
   - `approxGuardMarginBound`: given macro trajectory guard probability `≥ δ`, micro trajectory
     guard probability (enforced via `f.guardPull` at every step `0..T`) is `≥ δ - T * ε`, and
     micro violation probability is `≤ (1 - δ) + T * ε`.
   - `approxDeadlineShift`: for `ε > 0`, slack `η` and horizon `T ≤ η / ε`
     (so `T * ε ≤ η`), guard retention stays `≥ δ - η` and violation stays `≤ (1 - δ) + η`.
   - `guardMarginCrossingWitness` (`δ = 1/2, ε = 1/2, T = 1` attains `0 = δ - T * ε` and
     `1 = (1 - δ) + T * ε` exactly) and `guardDeadlineCrossedWitness` (`δ = 1, ε = 1/4, η = 1/2`:
     `T = 2` satisfies `T * ε = 1/2 ≤ η` with micro retention `9/16 ≥ 1/2`, whereas `T = 3` gives
     `T * ε = 3/4 > η` and micro retention `27/64 < 1/2`).
4. **Exact `ε = 0` Recovery Suite:**
   - `dynHomToStochZero` (for a deterministic `UnifiedDynamicsBus.DynHom` together with the extra
     premise `hActPres`; `DynHom.stepForward` alone allows the target to answer with another action,
     which fixed-action `IsEpsApproxQuotient` does not).
   - `stochZeroToDynHom` & `stochZeroRecoversExactQuotient`: recovers deterministic step
     commutation, `UnifiedDynamicsBus.DynHom` (keeping `guardPull` and `obsComm` explicit),
     backward `ViabilityKernel` transfer (`dynHomTransfersViability`), and backward `JointKernel`
     transfer (`SpineBus.dynHomTransfersJointKernel`).
   - `QuantObsFiberSplit`, `approxFiberSplitSeparation` (`0 < η` rules out any macro certificate
     with TV error `< η / 2`), and `stochZeroRecoversFiberSplit` (for one observation map and one
     Boolean predicate, with no morphism: `Observation.FiberSplit` is the Dirac case `η = 1`, with
     `Observation.fiberSplitRefutesClosedCert` and `FiniteLog.splitPassesBad` at `T = 0`).
   - `stochDynHomPushesFiberSplit` / `stochZeroDynHomPushesFiberSplit`: a `FiberSplit` is pushed to
     the target along a `StochDynHom`. Only `obsComm` is used, so this holds at every `ε`.
   - `StochSys.supportObsStep`, `distSupport`, `supportPushKernelMatchesBeliefNext`,
     `stochZeroSupportCommutes`, and `stochZeroSupportCommutesOfObsInj` linking finite-distribution
     support propagation back to `BeliefFilter.beliefNext`.
   - `stochZeroRecoversHistoryLossless`: `BeliefFilter.historyLosslessIff` read on the support
     relation of one `StochSys`, with no morphism and no `ε`. History-losslessness is not
     transferred along a `StochDynHom 0` (`stochZeroNotTransfersHistoryLossless`).
   - `stochZeroRecoversSurgicalQuotient` linking Dirac `StochDynHom 0` + `ModularWriteIsolated`
     to `DeterministicQuotientBridge.existsDiracZeroIffModularSurgicalQuotient` and
     `SurgicalIntervention.ModularSurgicalQuotient`.
5. **Sharpness Counterexamples:**
   - `halfTvBreaksFunctionalQuotient` (reusing
     `DeterministicQuotientBridge.halfTvAllowsSplitSurgicalFiber`, `2 * T * ε = 1`).
   - `dropGuardPullBreaksGuardTransfer`, `dropObsCommBreaksFiberSplitTransfer`,
     `stochZeroNotTransfersHistoryLossless`.
   - `posEpsBreaksSupportPreservation` (explaining why `ε = 0` is strictly needed for support
     equivalence with `BeliefFilter`).
   - `stochMicroPeekingBreaksMacroBound` (reusing
     `AdaptiveQuotientRollout.microAdaptivePolicyBreaksMacroBound`).

## Classical Mathematical Counterparts (Zero Fake Novelty)

All theorems are standard finite-state formalizations:
- Kemeny–Snell Markov-kernel lumpability (`StochDynHom 0`, exact stochastic pushforward commutation);
- Total-variation data processing inequality and Dobrushin contraction (`tvDistPushMapLe`,
  `StochDynHom.comp`, `StochChain.fold`);
- Blackwell (1953) / Witsenhausen (1976) information-structure limits (`approxFiberSplitSeparation`,
  `stochMicroPeekingBreaksMacroBound`);
- Finite-horizon stochastic viability / reachability error bounds (`approxGuardMarginBound`,
  `approxDeadlineShift`);
- Support propagation of hidden Markov / belief filters (`supportPushKernelMatchesBeliefNext`,
  `stochZeroRecoversHistoryLossless`).

## Scope & Honesty

This module proves mathematical inequalities and structural equivalences solely for finite Markov
kernels (`[Fintype]`) and discrete transition systems inside Lean 4. It does **not** prove:
- that any continuous, infinite-state, or empirical system satisfies `StochDynHom` or any given
  per-step TV bound `ε` (`验 ⊭`);
- which guard predicate `guard`, observation map `obs`, or slack budget `η` should be chosen (`独 ⊭`).
-/

namespace Dao.Analysis.Quotients.MorphismTower

open scoped BigOperators
open Classical
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.BeliefFilter
open Dao.Core.Structure.UnifiedDynamicsBus
open Dao.Core.Structure.SpineBus
open Dao.Core.Structure.SurgicalIntervention
open Dao.Analysis.Probability.Divergences
open Dao.Analysis.Quotients.QuantitativeLift
open Dao.Analysis.Quotients.DeterministicQuotientBridge
open Dao.Analysis.Quotients.AdaptiveQuotientRollout

universe u v w

/-! ## 1. Morphism Tower: `DetDynSys / DynHom → ApproxDynHom(ε) → StochDynHom(ε)` -/

/-- Deterministic dynamical system with total transition map `next`, observation map `obs`,
and guard predicate `guard`. -/
structure DetDynSys (S : Type*) (Act : Type*) (O : Type*) where
  next : S → Act → S
  obs : S → O
  guard : S → Prop

/-- Embed a deterministic dynamical system into Rank-0 `UnifiedDynamicsBus.DynSys`. -/
def DetDynSys.toDynSys {S Act O : Type*} (D : DetDynSys S Act O) : DynSys S Act O where
  proc := ⟨fun s a t => t = D.next s a⟩
  obs := D.obs
  guard := D.guard

/-- Finite stochastic dynamical system with Markov kernel `step`, observation map `obs`,
and guard predicate `guard`. -/
structure StochSys (S : Type*) (Act : Type*) (O : Type*) [Fintype S] [Fintype O] where
  step : S → Act → FinDist S
  obs : S → O
  guard : S → Prop

/-- Embed a finite deterministic dynamical system as a Dirac-kernel `StochSys`. -/
noncomputable def DetDynSys.toStochSys {S Act O : Type*} [Fintype S] [Fintype O]
    (D : DetDynSys S Act O) : StochSys S Act O where
  step s a := diracDist (D.next s a)
  obs := D.obs
  guard := D.guard

/-- Middle rung of the tower: an `ε`-approximate morphism from a deterministic source `D₁`
to a stochastic target `D₂`. -/
structure ApproxDynHom
    {S₁ S₂ Act O₁ O₂ : Type*} [Fintype S₂] [Fintype O₂]
    (D₁ : DetDynSys S₁ Act O₁) (D₂ : StochSys S₂ Act O₂) (ε : ℝ) where
  onState : S₁ → S₂
  onObs : O₁ → O₂
  epsNonneg : 0 ≤ ε
  stepApprox : ∀ s a, tvDist (diracDist (onState (D₁.next s a))) (D₂.step (onState s) a) ≤ ε
  obsComm : ∀ s, onObs (D₁.obs s) = D₂.obs (onState s)
  guardPull : ∀ s, D₂.guard (onState s) → D₁.guard s

/-- Top rung of the tower: an `ε`-approximate morphism between finite stochastic dynamical systems,
reusing `QuantitativeLift.IsEpsApproxQuotient`. -/
structure StochDynHom
    {S₁ S₂ Act O₁ O₂ : Type*} [Fintype S₁] [Fintype S₂] [Fintype O₁] [Fintype O₂]
    (D₁ : StochSys S₁ Act O₁) (D₂ : StochSys S₂ Act O₂) (ε : ℝ) where
  onState : S₁ → S₂
  onObs : O₁ → O₂
  epsNonneg : 0 ≤ ε
  stepApprox : IsEpsApproxQuotient onState D₁.step D₂.step ε
  obsComm : ∀ s, onObs (D₁.obs s) = D₂.obs (onState s)
  guardPull : ∀ s, D₂.guard (onState s) → D₁.guard s

/-- Lift an `ApproxDynHom` into a `StochDynHom` on the Dirac embedding of its deterministic source. -/
noncomputable def approxDynHomToStoch
    {S₁ S₂ Act O₁ O₂ : Type*} [Fintype S₁] [Fintype S₂] [Fintype O₁] [Fintype O₂]
    {D₁ : DetDynSys S₁ Act O₁} {D₂ : StochSys S₂ Act O₂} {ε : ℝ}
    (f : ApproxDynHom D₁ D₂ ε) : StochDynHom D₁.toStochSys D₂ ε where
  onState := f.onState
  onObs := f.onObs
  epsNonneg := f.epsNonneg
  stepApprox s a := by
    change tvDist (pushMap f.onState (diracDist (D₁.next s a))) (D₂.step (f.onState s) a) ≤ ε
    rw [pushMapDirac]
    exact f.stepApprox s a
  obsComm := f.obsComm
  guardPull := f.guardPull

/-- Embed a deterministic `UnifiedDynamicsBus.DynHom` satisfying the extra premise `hActPres` into
`ApproxDynHom 0`. `DynHom.stepForward` only gives some target action (`∃ b`), whereas
`ApproxDynHom` / `IsEpsApproxQuotient` compares kernels under the same action `a`. So `hActPres` is
not supplied by `f`, and `stepApprox` is proved from `hActPres` alone; `f` contributes its maps,
`obsComm` and `guardPull`. -/
def dynHomToApproxZero
    {S₁ S₂ Act O₁ O₂ : Type*} [Fintype S₂] [Fintype O₂]
    {D₁ : DetDynSys S₁ Act O₁} {D₂ : DetDynSys S₂ Act O₂}
    (f : DynHom D₁.toDynSys D₂.toDynSys)
    (hActPres : ∀ s a, D₂.next (f.onState s) a = f.onState (D₁.next s a)) :
    ApproxDynHom D₁ D₂.toStochSys 0 where
  onState := f.onState
  onObs := f.onObs
  epsNonneg := le_rfl
  stepApprox s a := by
    change tvDist (diracDist (f.onState (D₁.next s a))) (diracDist (D₂.next (f.onState s) a)) ≤ 0
    rw [hActPres s a, tvDistSelf]
  obsComm := f.obsComm
  guardPull := f.guardPull

/-- Embed a deterministic `UnifiedDynamicsBus.DynHom` into `StochDynHom 0`, given the extra premise
`hActPres` (see `dynHomToApproxZero`). -/
noncomputable def dynHomToStochZero
    {S₁ S₂ Act O₁ O₂ : Type*} [Fintype S₁] [Fintype S₂] [Fintype O₁] [Fintype O₂]
    {D₁ : DetDynSys S₁ Act O₁} {D₂ : DetDynSys S₂ Act O₂}
    (f : DynHom D₁.toDynSys D₂.toDynSys)
    (hActPres : ∀ s a, D₂.next (f.onState s) a = f.onState (D₁.next s a)) :
    StochDynHom D₁.toStochSys D₂.toStochSys 0 :=
  approxDynHomToStoch (dynHomToApproxZero f hActPres)

/-- Identity morphism on a `StochSys` (`ε = 0`). -/
noncomputable def StochDynHom.id {S Act O : Type*} [Fintype S] [Fintype O]
    (D : StochSys S Act O) : StochDynHom D D 0 where
  onState := _root_.id
  onObs := _root_.id
  epsNonneg := le_rfl
  stepApprox s a := by
    rw [pushMapId]
    exact le_of_eq (tvDistSelf (D.step s a))
  obsComm _ := rfl
  guardPull _ hG := hG

/-- **Composition of `ε`-approximate stochastic morphisms (`ε₁ + ε₂`):**
follows from `pushMapComp`, the TV triangle inequality (`tvDistTriangle`), and the deterministic
pushforward data-processing inequality (`tvDistPushMapLe`). -/
noncomputable def StochDynHom.comp
    {S₁ S₂ S₃ Act O₁ O₂ O₃ : Type*}
    [Fintype S₁] [Fintype S₂] [Fintype S₃]
    [Fintype O₁] [Fintype O₂] [Fintype O₃]
    {D₁ : StochSys S₁ Act O₁} {D₂ : StochSys S₂ Act O₂} {D₃ : StochSys S₃ Act O₃}
    {ε₁ ε₂ : ℝ}
    (g : StochDynHom D₂ D₃ ε₂) (f : StochDynHom D₁ D₂ ε₁) :
    StochDynHom D₁ D₃ (ε₁ + ε₂) where
  onState := g.onState ∘ f.onState
  onObs := g.onObs ∘ f.onObs
  epsNonneg := add_nonneg f.epsNonneg g.epsNonneg
  stepApprox s a := by
    rw [pushMapComp]
    change tvDist (pushMap g.onState (pushMap f.onState (D₁.step s a)))
      (D₃.step (g.onState (f.onState s)) a) ≤ ε₁ + ε₂
    have hTri := tvDistTriangle
      (pushMap g.onState (pushMap f.onState (D₁.step s a)))
      (pushMap g.onState (D₂.step (f.onState s) a))
      (D₃.step (g.onState (f.onState s)) a)
    have hDpi := tvDistPushMapLe g.onState
      (pushMap f.onState (D₁.step s a))
      (D₂.step (f.onState s) a)
    linarith [f.stepApprox s a, g.stepApprox (f.onState s) a]
  obsComm s := (congrArg g.onObs (f.obsComm s)).trans (g.obsComm (f.onState s))
  guardPull s hG := f.guardPull s (g.guardPull (f.onState s) hG)

/-- Composition of `StochDynHom` obeys exact `ε = 0` recovery on both left and right identities
at the map and error levels. -/
theorem StochDynHom.compIdLaws
    {S₁ S₂ Act O₁ O₂ : Type*}
    [Fintype S₁] [Fintype S₂] [Fintype O₁] [Fintype O₂]
    {D₁ : StochSys S₁ Act O₁} {D₂ : StochSys S₂ Act O₂} {ε : ℝ}
    (f : StochDynHom D₁ D₂ ε) :
    ((StochDynHom.id D₂).comp f).onState = f.onState ∧
    ((StochDynHom.id D₂).comp f).onObs = f.onObs ∧
    (f.comp (StochDynHom.id D₁)).onState = f.onState ∧
    (f.comp (StochDynHom.id D₁)).onObs = f.onObs ∧
    ε + 0 = ε ∧
    0 + ε = ε :=
  ⟨rfl, rfl, rfl, rfl, add_zero ε, zero_add ε⟩

/-- Exact tightness witness for `StochDynHom.comp`: on `Fin 3`, for any `0 ≤ ε₁`, `0 ≤ ε₂` with
`ε₁ + ε₂ ≤ 1`, two morphisms of exact errors `ε₁` and `ε₂` compose to exact error `ε₁ + ε₂`. -/
theorem compTightnessWitness {ε₁ ε₂ : ℝ} (h₁ : 0 ≤ ε₁) (h₂ : 0 ≤ ε₂) (hSum : ε₁ + ε₂ ≤ 1) :
    let μ₀ : FinDist (Fin 3) := diracDist 0
    let μ₁ : FinDist (Fin 3) :=
      { w := fun i => match i.1 with | 0 => 1 - ε₁ | 1 => ε₁ | _ => 0
        nonneg := fun i => by fin_cases i <;> simp <;> linarith
        sumEqOne := by simp [Fin.sum_univ_three] }
    let μ₂ : FinDist (Fin 3) :=
      { w := fun i => match i.1 with | 0 => 1 - ε₁ - ε₂ | 1 => ε₁ | _ => ε₂
        nonneg := fun i => by fin_cases i <;> simp <;> linarith
        sumEqOne := by simp [Fin.sum_univ_three]; ring }
    let D₁ : StochSys (Fin 3) Unit Unit := ⟨fun _ _ => μ₀, fun _ => (), fun _ => True⟩
    let D₂ : StochSys (Fin 3) Unit Unit := ⟨fun _ _ => μ₁, fun _ => (), fun _ => True⟩
    let D₃ : StochSys (Fin 3) Unit Unit := ⟨fun _ _ => μ₂, fun _ => (), fun _ => True⟩
    let f : StochDynHom D₁ D₂ ε₁ :=
      ⟨_root_.id, _root_.id, h₁,
        fun _ _ => by
          rw [pushMapId]
          change tvDist μ₀ μ₁ ≤ ε₁
          have hTv : tvDist μ₀ μ₁ = ε₁ := by
            unfold tvDist
            simp only [Fin.sum_univ_three, μ₀, μ₁, diracDist]
            norm_num
            have h20 : (2 : Fin 3) ≠ 0 := by decide
            simp [h20, abs_of_nonneg h₁]
            ring
          exact le_of_eq hTv,
        fun _ => rfl, fun _ h => h⟩
    let g : StochDynHom D₂ D₃ ε₂ :=
      ⟨_root_.id, _root_.id, h₂,
        fun _ _ => by
          rw [pushMapId]
          change tvDist μ₁ μ₂ ≤ ε₂
          have hTv : tvDist μ₁ μ₂ = ε₂ := by
            unfold tvDist
            simp only [Fin.sum_univ_three, μ₁, μ₂]
            norm_num
            rw [abs_of_nonneg h₂]
            ring
          exact le_of_eq hTv,
        fun _ => rfl, fun _ h => h⟩
    tvDist (pushMap (g.comp f).onState (D₁.step 0 ())) (D₃.step ((g.comp f).onState 0) ()) =
      ε₁ + ε₂ := by
  intro μ₀ μ₁ μ₂ D₁ D₂ D₃ f g
  show tvDist (pushMap (_root_.id ∘ _root_.id) μ₀) μ₂ = ε₁ + ε₂
  rw [show (_root_.id ∘ _root_.id : Fin 3 → Fin 3) = _root_.id from rfl, pushMapId]
  unfold tvDist
  simp only [Fin.sum_univ_three, μ₀, μ₂, diracDist]
  norm_num
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  simp only [h20, ↓reduceIte, zero_sub, abs_neg, abs_of_nonneg h₂]
  have h0 : 1 - (1 - ε₁ - ε₂) = ε₁ + ε₂ := by ring
  rw [h0, abs_of_nonneg h₁, abs_of_nonneg (add_nonneg h₁ h₂)]
  ring

/-! ## 2. Multi-Level Coarse-Graining Chain & Rollout TV Bounds -/

/-- A finite composable chain of `ε`-approximate stochastic dynamical morphisms. -/
inductive StochChain {Act : Type v} :
    ∀ {S₁ S₂ : Type u} {O₁ O₂ : Type w}
      [Fintype S₁] [Fintype S₂] [Fintype O₁] [Fintype O₂],
      StochSys S₁ Act O₁ → StochSys S₂ Act O₂ → List ℝ → Type (max (u + 1) (w + 1) v) where
  | nil {S : Type u} {O : Type w} [Fintype S] [Fintype O] (D : StochSys S Act O) :
      StochChain D D []
  | cons {S₁ S₂ S₃ : Type u} {O₁ O₂ O₃ : Type w}
      [Fintype S₁] [Fintype S₂] [Fintype S₃]
      [Fintype O₁] [Fintype O₂] [Fintype O₃]
      {D₁ : StochSys S₁ Act O₁} {D₂ : StochSys S₂ Act O₂} {D₃ : StochSys S₃ Act O₃}
      {ε : ℝ} {εs : List ℝ}
      (head : StochDynHom D₁ D₂ ε)
      (tail : StochChain D₂ D₃ εs) :
      StochChain D₁ D₃ (ε :: εs)

/-- Fold a chain of `ε`-approximate morphisms into a single `StochDynHom` with error `εs.sum`. -/
noncomputable def StochChain.fold {Act : Type v}
    {S₁ S₂ : Type u} {O₁ O₂ : Type w}
    [Fintype S₁] [Fintype S₂] [Fintype O₁] [Fintype O₂]
    {D₁ : StochSys S₁ Act O₁} {D₂ : StochSys S₂ Act O₂} {εs : List ℝ}
    (chain : StochChain D₁ D₂ εs) : StochDynHom D₁ D₂ εs.sum := by
  induction chain with
  | nil D =>
    simpa only [List.sum_nil] using StochDynHom.id D
  | cons head _ ih =>
    simpa only [List.sum_cons] using ih.comp head

/-- **Multi-level fixed-action `T`-step rollout TV bound (`multiLevelRolloutTvBound`):**
folding a chain with per-hop errors `εs` yields `T`-step rollout deviation at most `T * εs.sum`. -/
theorem multiLevelRolloutTvBound {Act : Type v}
    {S₁ S₂ : Type u} {O₁ O₂ : Type w}
    [Fintype S₁] [Fintype S₂] [Fintype O₁] [Fintype O₂]
    {D₁ : StochSys S₁ Act O₁} {D₂ : StochSys S₂ Act O₂} {εs : List ℝ}
    (chain : StochChain D₁ D₂ εs) (a : Act) (p₀ : FinDist S₁) (T : ℕ) :
    tvDist (pushMap chain.fold.onState (iterKernel (fun s => D₁.step s a) T p₀))
      (iterKernel (fun z => D₂.step z a) T (pushMap chain.fold.onState p₀)) ≤
      (T : ℝ) * εs.sum :=
  epsQuotientTStepTvBound chain.fold.onState D₁.step D₂.step chain.fold.stepApprox a p₀ T

/-- Multi-level open-loop action-sequence rollout TV bound (`as.length * εs.sum`). -/
theorem multiLevelActionSeqTvBound {Act : Type v}
    {S₁ S₂ : Type u} {O₁ O₂ : Type w}
    [Fintype S₁] [Fintype S₂] [Fintype O₁] [Fintype O₂]
    {D₁ : StochSys S₁ Act O₁} {D₂ : StochSys S₂ Act O₂} {εs : List ℝ}
    (chain : StochChain D₁ D₂ εs) (as : List Act) (p₀ : FinDist S₁) :
    tvDist (pushMap chain.fold.onState (rolloutActionSeq D₁.step as p₀))
      (rolloutActionSeq D₂.step as (pushMap chain.fold.onState p₀)) ≤
      (as.length : ℝ) * εs.sum :=
  epsQuotientActionSeqTvBound chain.fold.onState D₁.step D₂.step chain.fold.stepApprox as p₀

/-- Multi-level deterministic macro-state Markov policy rollout TV bound (`T * εs.sum`). -/
theorem multiLevelMarkovPolicyTvBound {Act : Type v}
    {S₁ S₂ : Type u} {O₁ O₂ : Type w}
    [Fintype S₁] [Fintype S₂] [Fintype O₁] [Fintype O₂]
    {D₁ : StochSys S₁ Act O₁} {D₂ : StochSys S₂ Act O₂} {εs : List ℝ}
    (chain : StochChain D₁ D₂ εs) (π : ℕ → S₂ → Act) (p₀ : FinDist S₁) (T : ℕ) :
    tvDist
      (pushMap chain.fold.onState
        (rolloutTimeSeq (markovMicroKernel chain.fold.onState D₁.step π) T p₀))
      (rolloutTimeSeq (markovMacroKernel D₂.step π) T (pushMap chain.fold.onState p₀)) ≤
      (T : ℝ) * εs.sum :=
  epsQuotientMarkovPolicyTvBound chain.fold.onState D₁.step D₂.step chain.fold.stepApprox π p₀ T

/-- Multi-level stochastic macro-state Markov policy rollout TV bound (`T * εs.sum`). -/
theorem multiLevelStochMarkovPolicyTvBound {Act : Type v} [Fintype Act]
    {S₁ S₂ : Type u} {O₁ O₂ : Type w}
    [Fintype S₁] [Fintype S₂] [Fintype O₁] [Fintype O₂]
    {D₁ : StochSys S₁ Act O₁} {D₂ : StochSys S₂ Act O₂} {εs : List ℝ}
    (chain : StochChain D₁ D₂ εs) (π : ℕ → S₂ → FinDist Act) (p₀ : FinDist S₁) (T : ℕ) :
    tvDist
      (pushMap chain.fold.onState
        (rolloutTimeSeq (stochMarkovMicroKernel chain.fold.onState D₁.step π) T p₀))
      (rolloutTimeSeq (stochMarkovMacroKernel D₂.step π) T (pushMap chain.fold.onState p₀)) ≤
      (T : ℝ) * εs.sum :=
  epsQuotientStochMarkovPolicyTvBound chain.fold.onState D₁.step D₂.step chain.fold.stepApprox
    π p₀ T

/-- Multi-level history-dependent adaptive macro policy trajectory TV bound (`T * εs.sum`). -/
theorem multiLevelAdaptiveHistoryTvBound {Act : Type v}
    {S₁ S₂ : Type u} {O₁ O₂ : Type w}
    [Fintype S₁] [Fintype S₂] [Fintype O₁] [Fintype O₂]
    {D₁ : StochSys S₁ Act O₁} {D₂ : StochSys S₂ Act O₂} {εs : List ℝ}
    (chain : StochChain D₁ D₂ εs)
    (π : ∀ t, S₂ × (Fin t → S₂) → Act) (p₀ : FinDist S₁) (T : ℕ) :
    tvDist
      (pushMap (qHist chain.fold.onState T)
        (rolloutAdaptiveHistKernel chain.fold.onState
          (adaptiveDetMicroStep chain.fold.onState D₁.step π) T p₀))
      (rolloutAdaptiveHistKernel _root_.id
        (adaptiveDetMacroStep D₂.step π) T (pushMap chain.fold.onState p₀)) ≤
      (T : ℝ) * εs.sum :=
  epsQuotientAdaptiveHistoryTvBound chain.fold.onState D₁.step D₂.step chain.fold.stepApprox
    π p₀ T

/-- Multi-level history-dependent adaptive macro policy terminal-state TV bound (`T * εs.sum`). -/
theorem multiLevelAdaptiveTerminalTvBound {Act : Type v}
    {S₁ S₂ : Type u} {O₁ O₂ : Type w}
    [Fintype S₁] [Fintype S₂] [Fintype O₁] [Fintype O₂]
    {D₁ : StochSys S₁ Act O₁} {D₂ : StochSys S₂ Act O₂} {εs : List ℝ}
    (chain : StochChain D₁ D₂ εs)
    (π : ∀ t, S₂ × (Fin t → S₂) → Act) (p₀ : FinDist S₁) (T : ℕ) :
    tvDist
      (pushMap chain.fold.onState
        (pushMap Prod.fst
          (rolloutAdaptiveHistKernel chain.fold.onState
            (adaptiveDetMicroStep chain.fold.onState D₁.step π) T p₀)))
      (pushMap Prod.fst
        (rolloutAdaptiveHistKernel _root_.id
          (adaptiveDetMacroStep D₂.step π) T (pushMap chain.fold.onState p₀))) ≤
      (T : ℝ) * εs.sum :=
  epsQuotientAdaptiveTerminalTvBound chain.fold.onState D₁.step D₂.step chain.fold.stepApprox
    π p₀ T

/-- If every hop in a `StochChain` has `ε = 0`, the total error vanishes and every `T`-step
fixed-action rollout commutes with exact equality. -/
theorem multiLevelChainRecoversExactZero {Act : Type v}
    {S₁ S₂ : Type u} {O₁ O₂ : Type w}
    [Fintype S₁] [Fintype S₂] [Fintype O₁] [Fintype O₂]
    {D₁ : StochSys S₁ Act O₁} {D₂ : StochSys S₂ Act O₂} {εs : List ℝ}
    (chain : StochChain D₁ D₂ εs) (hAllZero : ∀ ε ∈ εs, ε = 0)
    (a : Act) (p₀ : FinDist S₁) (T : ℕ) :
    εs.sum = 0 ∧
    pushMap chain.fold.onState (iterKernel (fun s => D₁.step s a) T p₀) =
      iterKernel (fun z => D₂.step z a) T (pushMap chain.fold.onState p₀) := by
  have hSumZero : εs.sum = 0 := List.sum_eq_zero hAllZero
  have hBound := multiLevelRolloutTvBound chain a p₀ T
  have hZero :
      tvDist (pushMap chain.fold.onState (iterKernel (fun s => D₁.step s a) T p₀))
        (iterKernel (fun z => D₂.step z a) T (pushMap chain.fold.onState p₀)) ≤ 0 := by
    calc tvDist (pushMap chain.fold.onState (iterKernel (fun s => D₁.step s a) T p₀))
          (iterKernel (fun z => D₂.step z a) T (pushMap chain.fold.onState p₀))
        ≤ (T : ℝ) * εs.sum := hBound
      _ = 0 := by rw [hSumZero, mul_zero]
  exact ⟨hSumZero, (tvDistEqZeroIff _ _).mp (le_antisymm hZero (tvDistNonneg _ _))⟩

/-! ## 3. Trajectory Guard Margin Transfer & Safe-Horizon Shift -/

/-- Probability mass assigned by a finite distribution `μ` to event `E`. -/
noncomputable def eventProb {α : Type*} [Fintype α] (μ : FinDist α) (E : α → Prop) : ℝ :=
  ∑ a : α, if E a then μ.w a else 0

/-- Complementarity of `eventProb`. -/
theorem eventProbCompl {α : Type*} [Fintype α] (μ : FinDist α) (E : α → Prop) :
    eventProb μ (fun a => ¬ E a) = 1 - eventProb μ E := by
  have hAdd :
      eventProb μ E + eventProb μ (fun a => ¬ E a) = 1 := by
    unfold eventProb
    rw [← Finset.sum_add_distrib]
    trans ∑ a : α, μ.w a
    · refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : E a <;> simp [h]
    · exact μ.sumEqOne
  linarith

/-- Monotonicity of `eventProb` under event implication. -/
theorem eventProbMono {α : Type*} [Fintype α] (μ : FinDist α) {E F : α → Prop}
    (hImp : ∀ a, E a → F a) : eventProb μ E ≤ eventProb μ F := by
  unfold eventProb
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases hE : E a
  · simp [hE, hImp a hE]
  · by_cases hF : F a
    · simp [hE, hF, μ.nonneg a]
    · simp [hE, hF]

/-- Change of variables for `eventProb` under `pushMap`. -/
theorem eventProbPushMap {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (μ : FinDist α) (E : β → Prop) :
    eventProb (pushMap f μ) E = eventProb μ (fun a => E (f a)) := by
  unfold eventProb
  have h := sumPushMapMul f μ (fun b => if E b then (1 : ℝ) else 0)
  have hL : (∑ b : β, if E b then (pushMap f μ).w b else 0) =
      ∑ b : β, (pushMap f μ).w b * (if E b then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
  have hR : (∑ a : α, μ.w a * (if E (f a) then (1 : ℝ) else 0)) =
      ∑ a : α, if E (f a) then μ.w a else 0 :=
    Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  rw [hL, h, hR]

/-- **Variational TV-event bound (Scheffé's lemma, event direction):**
for any event `E`, `|eventProb μ E - eventProb ν E| ≤ tvDist μ ν`. -/
theorem absEventProbSubLeTv {α : Type*} [Fintype α] (μ ν : FinDist α) (E : α → Prop) :
    |eventProb μ E - eventProb ν E| ≤ tvDist μ ν := by
  let sE : ℝ := ∑ a : α, if E a then μ.w a - ν.w a else 0
  let sC : ℝ := ∑ a : α, if ¬ E a then μ.w a - ν.w a else 0
  have hDiffEq : eventProb μ E - eventProb ν E = sE := by
    unfold eventProb
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  have hSumZero : sE + sC = 0 := by
    dsimp only [sE, sC]
    rw [← Finset.sum_add_distrib]
    calc ∑ a : α, ((if E a then μ.w a - ν.w a else 0) + (if ¬ E a then μ.w a - ν.w a else 0))
        = ∑ a : α, (μ.w a - ν.w a) := Finset.sum_congr rfl fun a _ => by by_cases h : E a <;> simp [h]
      _ = (∑ a : α, μ.w a) - ∑ a : α, ν.w a := Finset.sum_sub_distrib _ _
      _ = 0 := by rw [μ.sumEqOne, ν.sumEqOne, sub_self]
  have hAbsEq : |sC| = |sE| := by
    have hNeg : sC = -sE := by linarith
    rw [hNeg, abs_neg]
  have hBoundE : |sE| ≤ ∑ a : α, if E a then |μ.w a - ν.w a| else 0 := by
    dsimp only [sE]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    split_ifs <;> simp
  have hBoundC : |sC| ≤ ∑ a : α, if ¬ E a then |μ.w a - ν.w a| else 0 := by
    dsimp only [sC]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    split_ifs <;> simp
  have hSplit :
      (∑ a : α, if E a then |μ.w a - ν.w a| else 0) +
      (∑ a : α, if ¬ E a then |μ.w a - ν.w a| else 0) =
      ∑ a : α, |μ.w a - ν.w a| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by by_cases h : E a <;> simp [h]
  rw [hDiffEq]
  unfold tvDist
  linarith

/-- Event that a state-and-history trajectory stays inside `guard` at every step `0, …, T`. -/
def allSafeTraj {X : Type*} (guard : X → Prop) (T : ℕ) (p : X × (Fin T → X)) : Prop :=
  guard p.1 ∧ ∀ t : Fin T, guard (p.2 t)

/-- Push a full micro state-and-history pair `(s_T, h_T)` along `q : S → Q`. -/
def qFull {S Q : Type*} (q : S → Q) (T : ℕ) : S × (Fin T → S) → Q × (Fin T → Q) :=
  fun p => (q p.1, fun t => q (p.2 t))

/-- Projecting a full micro trajectory history via `q` recovers `rolloutAdaptiveHistKernel q`. -/
theorem pushMapFullHistEqObsHist {S Q Act : Type*} [Fintype S] [Fintype Q]
    (q : S → Q) (K : S → Act → FinDist S) (π : ∀ t, Q × (Fin t → Q) → Act)
    (p₀ : FinDist S) :
    ∀ T : ℕ,
      pushMap (Prod.map _root_.id (fun h (t : Fin T) => q (h t)))
        (rolloutAdaptiveHistKernel _root_.id
          (fun t p => K p.1 (π t (q p.1, fun i => q (p.2 i)))) T p₀) =
      rolloutAdaptiveHistKernel q (adaptiveDetMicroStep q K π) T p₀
  | 0 => by
    unfold rolloutAdaptiveHistKernel initHistDist
    rw [← pushMapComp]
    refine congrArg (fun f => pushMap f p₀) (funext fun x => Prod.ext rfl (funext fun i => i.elim0))
  | t + 1 => by
    let projT : S × (Fin t → S) → S × (Fin t → Q) :=
      Prod.map _root_.id (fun h i => q (h i))
    let projS : S × (Fin (t + 1) → S) → S × (Fin (t + 1) → Q) :=
      Prod.map _root_.id (fun h i => q (h i))
    let μPrev := rolloutAdaptiveHistKernel _root_.id
      (fun k u => K u.1 (π k (q u.1, fun i => q (u.2 i)))) t p₀
    let KMicro : FinKernel (S × (Fin t → S)) (S × (Fin (t + 1) → S)) :=
      histStepKernel _root_.id t (fun u => K u.1 (π t (q u.1, fun i => q (u.2 i))))
    let KObs : FinKernel (S × (Fin t → Q)) (S × (Fin (t + 1) → Q)) :=
      histStepKernel q t (adaptiveDetMicroStep q K π t)
    have ih := pushMapFullHistEqObsHist q K π p₀ t
    have hComm : ∀ p : S × (Fin t → S),
        pushMap projS (KMicro p) = KObs (projT p) := by
      rintro ⟨s, h⟩
      dsimp only [KMicro, KObs, histStepKernel, adaptiveDetMicroStep, projT, projS]
      rw [← pushMapComp]
      refine congrArg (fun f => pushMap f (K s (π t (q s, fun i => q (h i))))) ?_
      refine funext fun s' => Prod.ext rfl (funext fun i => ?_)
      dsimp only [appendHist, Function.comp, Prod.map]
      by_cases hi : i.val < t <;> simp [hi]
    refine FinDist.ext fun y => ?_
    change (pushMap projS (pushKernel KMicro μPrev)).w y =
      (pushKernel KObs (rolloutAdaptiveHistKernel q (adaptiveDetMicroStep q K π) t p₀)).w y
    rw [← ih]
    have hL :
        (pushMap projS (pushKernel KMicro μPrev)).w y =
        (pushKernel (fun p => pushMap projS (KMicro p)) μPrev).w y := by
      dsimp only [pushMap, pushKernel]
      trans ∑ v, ∑ p, μPrev.w p * @ite ℝ (projS v = y) (Classical.propDecidable _) ((KMicro p).w v) 0
      · refine Finset.sum_congr rfl fun v _ => ?_
        by_cases h : projS v = y <;> simp [h]
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
    have hR :
        (pushKernel KObs (pushMap projT μPrev)).w y =
        (pushKernel (fun p => KObs (projT p)) μPrev).w y := by
      dsimp only [pushKernel]
      exact sumPushMapMul projT μPrev (fun w => (KObs w).w y)
    rw [hL, hR]
    exact congrArg (fun d => d.w y) (congrArg (fun K' => pushKernel K' μPrev) (funext hComm))

/-- **Trajectory-Wide Guard Margin Transfer (`approxGuardMarginBound`):**
under `f : StochDynHom D₁ D₂ ε` and any adaptive macro policy `π`, if the macro trajectory stays
inside `D₂.guard` across all steps `0, …, T` with probability at least `δ`, then the micro
trajectory stays inside `D₁.guard` across all steps `0, …, T` with probability at least `δ - T * ε`,
and its violation probability is at most `(1 - δ) + T * ε`. -/
theorem approxGuardMarginBound
    {S₁ S₂ Act O₁ O₂ : Type*}
    [Fintype S₁] [Fintype S₂] [Fintype O₁] [Fintype O₂]
    {D₁ : StochSys S₁ Act O₁} {D₂ : StochSys S₂ Act O₂} {ε : ℝ}
    (f : StochDynHom D₁ D₂ ε)
    (π : ∀ t, S₂ × (Fin t → S₂) → Act)
    (p₀ : FinDist S₁) (T : ℕ) {δ : ℝ}
    (hMacroSafe :
      δ ≤ eventProb
        (rolloutAdaptiveHistKernel _root_.id
          (adaptiveDetMacroStep D₂.step π) T (pushMap f.onState p₀))
        (allSafeTraj D₂.guard T)) :
    let μMicro := rolloutAdaptiveHistKernel _root_.id
      (fun t p => D₁.step p.1 (π t (f.onState p.1, fun i => f.onState (p.2 i)))) T p₀
    δ - (T : ℝ) * ε ≤ eventProb μMicro (allSafeTraj D₁.guard T) ∧
    eventProb μMicro (fun p => ¬ allSafeTraj D₁.guard T p) ≤ (1 - δ) + (T : ℝ) * ε := by
  intro μMicro
  let μObs := rolloutAdaptiveHistKernel f.onState (adaptiveDetMicroStep f.onState D₁.step π) T p₀
  let μMacro := rolloutAdaptiveHistKernel _root_.id
    (adaptiveDetMacroStep D₂.step π) T (pushMap f.onState p₀)
  have hQFull : pushMap (qFull f.onState T) μMicro = pushMap (qHist f.onState T) μObs := by
    dsimp only [μMicro, μObs]
    rw [← pushMapFullHistEqObsHist f.onState D₁.step π p₀ T, ← pushMapComp]
    rfl
  have hTv : tvDist (pushMap (qFull f.onState T) μMicro) μMacro ≤ (T : ℝ) * ε := by
    rw [hQFull]
    exact epsQuotientAdaptiveHistoryTvBound f.onState D₁.step D₂.step f.stepApprox π p₀ T
  have hEventDiff := absEventProbSubLeTv (pushMap (qFull f.onState T) μMicro) μMacro
    (allSafeTraj D₂.guard T)
  have hPullMono :
      eventProb (pushMap (qFull f.onState T) μMicro) (allSafeTraj D₂.guard T) ≤
        eventProb μMicro (allSafeTraj D₁.guard T) := by
    rw [eventProbPushMap]
    exact eventProbMono μMicro fun p ⟨hLast, hHist⟩ =>
      ⟨f.guardPull p.1 hLast, fun t => f.guardPull (p.2 t) (hHist t)⟩
  have hSafe : δ - (T : ℝ) * ε ≤ eventProb μMicro (allSafeTraj D₁.guard T) := by
    have hLow := (abs_le.mp hEventDiff).1
    linarith
  refine ⟨hSafe, ?_⟩
  rw [eventProbCompl]
  linarith

/-- **Safe-Horizon Deadline Shift (`approxDeadlineShift`):**
given slack `η` with `0 < ε` and horizon `T` bounded by `(T : ℝ) ≤ η / ε`, trajectory-wide micro
guard retention stays at least `δ - η` and micro violation probability stays at most `(1 - δ) + η`. -/
theorem approxDeadlineShift
    {S₁ S₂ Act O₁ O₂ : Type*}
    [Fintype S₁] [Fintype S₂] [Fintype O₁] [Fintype O₂]
    {D₁ : StochSys S₁ Act O₁} {D₂ : StochSys S₂ Act O₂} {ε : ℝ}
    (f : StochDynHom D₁ D₂ ε) (hεPos : 0 < ε)
    (π : ∀ t, S₂ × (Fin t → S₂) → Act)
    (p₀ : FinDist S₁) {T : ℕ} {δ η : ℝ}
    (hHorizon : (T : ℝ) ≤ η / ε)
    (hMacroSafe :
      δ ≤ eventProb
        (rolloutAdaptiveHistKernel _root_.id
          (adaptiveDetMacroStep D₂.step π) T (pushMap f.onState p₀))
        (allSafeTraj D₂.guard T)) :
    let μMicro := rolloutAdaptiveHistKernel _root_.id
      (fun t p => D₁.step p.1 (π t (f.onState p.1, fun i => f.onState (p.2 i)))) T p₀
    (T : ℝ) * ε ≤ η ∧
    δ - η ≤ eventProb μMicro (allSafeTraj D₁.guard T) ∧
    eventProb μMicro (fun p => ¬ allSafeTraj D₁.guard T p) ≤ (1 - δ) + η := by
  intro μMicro
  have hProd : (T : ℝ) * ε ≤ η := (le_div_iff₀ hεPos).mp hHorizon
  have ⟨hSafe, hViol⟩ := approxGuardMarginBound f π p₀ T hMacroSafe
  exact ⟨hProd, by linarith, by linarith⟩

/-- **Exact Guard-Margin Tightness Witness (`guardMarginCrossingWitness`):**
on `Bool` (`true` = safe, absorbing `false` = unsafe), with `D₂(true) = fairBool`,
`D₁(true) = δ_false` (`ε = 1/2`), at `T = 1` and `δ = 1/2`:
`T * ε = δ`, micro guard probability hits `0 = δ - T * ε` exactly, and micro violation hits
`1 = (1 - δ) + T * ε` exactly. -/
theorem guardMarginCrossingWitness :
    let D₁ : StochSys Bool Unit Bool :=
      ⟨fun _ _ => diracDist false, _root_.id, fun s => s = true⟩
    let D₂ : StochSys Bool Unit Bool :=
      ⟨fun s _ => if s then fairBool else diracDist false, _root_.id, fun s => s = true⟩
    Nonempty (StochDynHom D₁ D₂ (1 / 2)) ∧
    eventProb (iterKernel (fun z => D₂.step z ()) 1 (diracDist true)) (fun s => s = true) = 1 / 2 ∧
    eventProb (iterKernel (fun s => D₁.step s ()) 1 (diracDist true)) (fun s => s = true) = 0 ∧
    eventProb (iterKernel (fun s => D₁.step s ()) 1 (diracDist true)) (fun s => ¬ s = true) = 1 := by
  intro D₁ D₂
  refine ⟨⟨⟨_root_.id, _root_.id, by norm_num, ?_, fun _ => rfl, fun _ h => h⟩⟩, ?_, ?_, ?_⟩
  · intro s ()
    rw [pushMapId]
    cases s <;> norm_num [D₁, D₂, tvDist, diracDist, fairBool, Fintype.sum_bool]
  · norm_num [iterKernel, pushKernel, eventProb, D₂, diracDist, fairBool, Fintype.sum_bool]
  · norm_num [iterKernel, pushKernel, eventProb, D₁, diracDist, Fintype.sum_bool]
  · norm_num [iterKernel, pushKernel, eventProb, D₁, diracDist, Fintype.sum_bool]

/-- **Numerical Deadline-Shift Crossing Witness (`guardDeadlineCrossedWitness`):**
on `Bool` (`true` = safe, absorbing `false` = unsafe), with `D₂(true) = δ_true` (`δ = 1` forever),
`D₁(true) = (3/4) δ_true + (1/4) δ_false` (`ε = 1/4`), and slack `η = 1/2` (`δ - η = 1/2`):
- at `T = 2`, `T * ε = 1/2 ≤ η` and micro guard retention is `9/16 ≥ 1/2`;
- at `T = 3`, `T * ε = 3/4 > η` and micro guard retention drops to `27/64 < 1/2`! -/
theorem guardDeadlineCrossedWitness :
    let step₁ : FinDist Bool :=
      { w := fun b => if b then (3 / 4 : ℝ) else 1 / 4
        nonneg := fun b => by cases b <;> norm_num
        sumEqOne := by norm_num [Fintype.sum_bool] }
    let D₁ : StochSys Bool Unit Bool :=
      ⟨fun s _ => if s then step₁ else diracDist false, _root_.id, fun s => s = true⟩
    let D₂ : StochSys Bool Unit Bool :=
      ⟨fun s _ => diracDist s, _root_.id, fun s => s = true⟩
    Nonempty (StochDynHom D₁ D₂ (1 / 4)) ∧
    eventProb (iterKernel (fun z => D₂.step z ()) 2 (diracDist true)) (fun s => s = true) = 1 ∧
    eventProb (iterKernel (fun s => D₁.step s ()) 2 (diracDist true)) (fun s => s = true) = 9 / 16 ∧
    eventProb (iterKernel (fun z => D₂.step z ()) 3 (diracDist true)) (fun s => s = true) = 1 ∧
    eventProb (iterKernel (fun s => D₁.step s ()) 3 (diracDist true)) (fun s => s = true) = 27 / 64 ∧
    (2 : ℝ) * (1 / 4) ≤ 1 / 2 ∧
    (1 / 2 : ℝ) ≤ 9 / 16 ∧
    (1 / 2 : ℝ) < (3 : ℝ) * (1 / 4) ∧
    (27 / 64 : ℝ) < 1 / 2 := by
  intro step₁ D₁ D₂
  refine ⟨⟨⟨_root_.id, _root_.id, by norm_num, ?_, fun _ => rfl, fun _ h => h⟩⟩,
    ?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro s ()
    rw [pushMapId]
    cases s <;> norm_num [D₁, D₂, step₁, tvDist, diracDist, Fintype.sum_bool]
  · norm_num [iterKernel, pushKernel, eventProb, D₂, diracDist, Fintype.sum_bool]
  · norm_num [iterKernel, pushKernel, eventProb, D₁, step₁, diracDist, Fintype.sum_bool]
  · norm_num [iterKernel, pushKernel, eventProb, D₂, diracDist, Fintype.sum_bool]
  · norm_num [iterKernel, pushKernel, eventProb, D₁, step₁, diracDist, Fintype.sum_bool]

/-! ## 4. Exact `ε = 0` Recovery Suite (Core Rank-0 Theorems) -/

/-- Convert any Dirac-kernel `StochDynHom 0` directly into a Rank-0 `UnifiedDynamicsBus.DynHom`. -/
noncomputable def stochZeroToDynHom
    {S₁ S₂ Act O₁ O₂ : Type*} [Fintype S₁] [Fintype S₂] [Fintype O₁] [Fintype O₂]
    {D₁ : DetDynSys S₁ Act O₁} {D₂ : DetDynSys S₂ Act O₂}
    (f : StochDynHom D₁.toStochSys D₂.toStochSys 0) :
    DynHom D₁.toDynSys D₂.toDynSys where
  onState := f.onState
  onObs := f.onObs
  stepForward s a t hStep := by
    have hComm := (liftTwoDiracEpsZeroIffCommuting f.onState D₁.next D₂.next).mp f.stepApprox s a
    refine ⟨a, ?_⟩
    change f.onState t = D₂.next (f.onState s) a
    rw [show t = D₁.next s a from hStep, hComm]
  obsComm := f.obsComm
  guardPull := f.guardPull

/-- **`stochZeroRecoversExactQuotient`:**
a `StochDynHom 0` between Dirac-embedded deterministic systems recovers:
1. exact step commutation `f.onState (D₁.next s a) = D₂.next (f.onState s) a`;
2. explicit `obsComm` and `guardPull` (never hidden);
3. backward `ViabilityKernel` transfer via `UnifiedDynamicsBus.dynHomTransfersViability`;
4. backward `JointKernel` transfer via `SpineBus.dynHomTransfersJointKernel`. -/
theorem stochZeroRecoversExactQuotient
    {S₁ S₂ Act O₁ O₂ : Type*} [Fintype S₁] [Fintype S₂] [Fintype O₁] [Fintype O₂]
    {D₁ : DetDynSys S₁ Act O₁} {D₂ : DetDynSys S₂ Act O₂}
    (f : StochDynHom D₁.toStochSys D₂.toStochSys 0) :
    (∀ s a, f.onState (D₁.next s a) = D₂.next (f.onState s) a) ∧
    (∀ s, f.onObs (D₁.obs s) = D₂.obs (f.onState s)) ∧
    (∀ s, D₂.guard (f.onState s) → D₁.guard s) ∧
    (∀ s₀, ViabilityKernel D₂.toDynSys.proc D₂.toDynSys.guard (f.onState s₀) →
      ViabilityKernel D₁.toDynSys.proc D₁.toDynSys.guard s₀) ∧
    (∀ s₀, dynSysJointKernel D₂.toDynSys (f.onState s₀) →
      dynSysJointKernel D₁.toDynSys s₀) := by
  let hDyn := stochZeroToDynHom f
  exact ⟨(liftTwoDiracEpsZeroIffCommuting f.onState D₁.next D₂.next).mp f.stepApprox,
    f.obsComm,
    f.guardPull,
    fun _ hK => dynHomTransfersViability hDyn hK,
    fun _ hJ => dynHomTransfersJointKernel hDyn hJ⟩

/-- Quantitative `η`-fiber-split of an observation-indexed law `obsLaw` under `obs`. -/
def QuantObsFiberSplit {S Y Act O : Type*} [Fintype Y]
    (obs : S → O) (obsLaw : S → Act → FinDist Y) (η : ℝ) : Prop :=
  ∃ (s₁ s₂ : S) (a : Act),
    obs s₁ = obs s₂ ∧ η ≤ tvDist (obsLaw s₁ a) (obsLaw s₂ a)

/-- **Quantitative Fiber-Split Separation (`approxFiberSplitSeparation`):**
if two same-observation states have observable/macro laws separated by TV distance at least `η > 0`,
then the threshold `η / 2` is strictly positive and NO macro certificate `macroLaw` can stay within
TV error `< η / 2` simultaneously on all states and actions. -/
theorem approxFiberSplitSeparation {S Y Act O : Type*} [Fintype Y]
    (obs : S → O) (obsLaw : S → Act → FinDist Y) {η : ℝ}
    (hSplit : QuantObsFiberSplit obs obsLaw η) (hη : 0 < η) :
    (∃ ε : ℝ, 0 < ε ∧ ε < η / 2) ∧
    ¬ ∃ macroLaw : O → Act → FinDist Y,
      ∀ s a, tvDist (obsLaw s a) (macroLaw (obs s) a) < η / 2 := by
  refine ⟨⟨η / 4, by linarith, by linarith⟩, ?_⟩
  rintro ⟨macroLaw, hBound⟩
  obtain ⟨s₁, s₂, a, hEq, hSep⟩ := hSplit
  have h1 : tvDist (obsLaw s₁ a) (macroLaw (obs s₁) a) < η / 2 := hBound s₁ a
  have h2 : tvDist (macroLaw (obs s₁) a) (obsLaw s₂ a) < η / 2 := by
    rw [hEq, tvDistSymm]
    exact hBound s₂ a
  have hTri := tvDistTriangle (obsLaw s₁ a) (macroLaw (obs s₁) a) (obsLaw s₂ a)
  linarith

/-- Total variation between two Dirac distributions at distinct points is `1`. -/
theorem tvDistDiracNe {Y : Type*} [Fintype Y] {a b : Y} (hne : a ≠ b) :
    tvDist (diracDist a) (diracDist b) = 1 := by
  unfold tvDist
  have hTerm (x : Y) :
      |(diracDist a).w x - (diracDist b).w x| =
        (if x = a then (1 : ℝ) else 0) + (if x = b then 1 else 0) := by
    by_cases ha : x = a
    · subst x
      simp [diracDist, hne]
    · by_cases hb : x = b <;> simp [diracDist, ha, hb, Ne.symm hne]
  simp_rw [hTerm]
  norm_num [Finset.sum_add_distrib]

/-- **Dirac form of `FiberSplit` & `FiniteLog.splitPassesBad` (`stochZeroRecoversFiberSplit`):**
takes only an observation map `obs` and a Boolean predicate `bad`. There is no `StochDynHom`, no `ε`
and no `obsComm` here; transfer along a morphism is `stochDynHomPushesFiberSplit`.
1. A Boolean predicate `bad` splits an observation fiber (`Observation.FiberSplit`) iff its Dirac
   indicator law has a quantitative `1`-fiber-split (`QuantObsFiberSplit … 1`).
2. Such a split refutes every `obs`-closed exact certificate (`fiberSplitRefutesClosedCert`) AND
   defeats every sound `T = 0` prefix alarm (`FiniteLog.splitPassesBad`).
3. Such a split leaves no macro law with TV error `< 1 / 2` everywhere (in particular, none with
   error `0`). -/
theorem stochZeroRecoversFiberSplit {S O : Type*}
    (obs : S → O) (bad : S → Bool) :
    (FiberSplit obs (fun s => bad s = true) ↔
      QuantObsFiberSplit obs (fun s (_ : Unit) => diracDist (bad s)) 1) ∧
    (FiberSplit obs (fun s => bad s = true) →
      (¬ ∃ macroLaw : O → Unit → FinDist Bool,
        ∀ s a, tvDist (diracDist (bad s)) (macroLaw (obs s) a) < 1 / 2) ∧
      (∀ (cert : S → Prop), Closed (fun x y => obs x = obs y) cert →
        ¬ ((∀ s, bad s = true → cert s) ∧ (∀ s, cert s → bad s = true))) ∧
      (∀ (alarm : O → Bool),
        SoundAlarm (fun _ (tr : ℕ → S) => obs (tr 0)) (fun _ => True)
          (fun tr => bad (tr 0) = true) 0 alarm →
        ∃ tr : ℕ → S, ¬ (bad (tr 0) = true) ∧ alarm (obs (tr 0)) = false)) := by
  have hIff : FiberSplit obs (fun s => bad s = true) ↔
      QuantObsFiberSplit obs (fun s (_ : Unit) => diracDist (bad s)) 1 := by
    constructor
    · rintro ⟨s₁, s₂, hEq, h1, h2⟩
      have hNe : bad s₁ ≠ bad s₂ := fun hB => h2 (hB.symm.trans h1)
      refine ⟨s₁, s₂, (), hEq, le_of_eq (tvDistDiracNe hNe).symm⟩
    · rintro ⟨s₁, s₂, ⟨⟩, hEq, hDist⟩
      have hNe : bad s₁ ≠ bad s₂ := by
        intro hB
        dsimp only at hDist
        rw [hB, tvDistSelf] at hDist
        linarith
      cases hb1 : bad s₁ <;> cases hb2 : bad s₂
      · exact False.elim (hNe (hb1.trans hb2.symm))
      · exact ⟨s₂, s₁, hEq.symm, hb2, fun h => Bool.noConfusion (hb1.symm.trans h)⟩
      · exact ⟨s₁, s₂, hEq, hb1, fun h => Bool.noConfusion (hb2.symm.trans h)⟩
      · exact False.elim (hNe (hb1.trans hb2.symm))
  refine ⟨hIff, fun hSplit => ?_⟩
  refine ⟨(approxFiberSplitSeparation obs (fun s (_ : Unit) => diracDist (bad s))
      (hIff.mp hSplit) one_pos).2,
    fun cert hClosed => fiberSplitRefutesClosedCert hSplit cert hClosed,
    fun alarm hSound => ?_⟩
  obtain ⟨s₁, s₂, hEq, h1, h2⟩ := hSplit
  have hPSplit : PrefixSplit (fun _ (tr : ℕ → S) => obs (tr 0)) (fun _ => True)
      (fun tr => bad (tr 0) = true) 0 :=
    ⟨fun _ => s₁, fun _ => s₂, trivial, trivial, hEq, h1, h2⟩
  obtain ⟨b, _, hBad, hSilent⟩ := splitPassesBad hPSplit alarm hSound
  exact ⟨b, hBad, hSilent⟩

/-- **Fiber splits are pushed to the target along a `StochDynHom`, at every `ε`:** if source
observation `D₁.obs` splits the pulled-back predicate `P₂ ∘ f.onState`, then target observation
`D₂.obs` splits `P₂`. This is the argument of `UnifiedDynamicsBus.dynHomPushesFiberSplitToTarget`,
proved directly because `D₁` and `D₂` need not be Dirac. It uses only `f.obsComm`, which cannot be
dropped (`dropObsCommBreaksFiberSplitTransfer`); `stepApprox` and `guardPull` play no part. -/
theorem stochDynHomPushesFiberSplit
    {S₁ S₂ Act O₁ O₂ : Type*} [Fintype S₁] [Fintype S₂] [Fintype O₁] [Fintype O₂]
    {D₁ : StochSys S₁ Act O₁} {D₂ : StochSys S₂ Act O₂} {ε : ℝ}
    (f : StochDynHom D₁ D₂ ε) {P₂ : S₂ → Prop}
    (hSplit : FiberSplit D₁.obs (fun s => P₂ (f.onState s))) :
    FiberSplit D₂.obs P₂ := by
  obtain ⟨x, y, hEq, hx, hy⟩ := hSplit
  exact ⟨f.onState x, f.onState y,
    (f.obsComm x).symm.trans ((congrArg f.onObs hEq).trans (f.obsComm y)), hx, hy⟩

/-- The `ε = 0` case of `stochDynHomPushesFiberSplit`. Exactness of the step is not needed. -/
theorem stochZeroDynHomPushesFiberSplit
    {S₁ S₂ Act O₁ O₂ : Type*} [Fintype S₁] [Fintype S₂] [Fintype O₁] [Fintype O₂]
    {D₁ : StochSys S₁ Act O₁} {D₂ : StochSys S₂ Act O₂}
    (f : StochDynHom D₁ D₂ 0) {P₂ : S₂ → Prop}
    (hSplit : FiberSplit D₁.obs (fun s => P₂ (f.onState s))) :
    FiberSplit D₂.obs P₂ :=
  stochDynHomPushesFiberSplit f hSplit

/-- Positive-support `BeliefFilter.ObsStep` induced by a finite stochastic dynamical system `D`. -/
def StochSys.supportObsStep {S Act O : Type*} [Fintype S] [Fintype O]
    (D : StochSys S Act O) : ObsStep S Act O where
  step s a s' := 0 < (D.step s a).w s'
  obs := D.obs

/-- Positive support of a finite distribution as a `BeliefFilter.BeliefSet`. -/
def distSupport {S : Type*} [Fintype S] (μ : FinDist S) : BeliefSet S :=
  fun s => 0 < μ.w s

/-- Support of a pushforward distribution along `f`. -/
theorem distSupportPushMap {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂]
    (f : S₁ → S₂) (μ : FinDist S₁) (s₂ : S₂) :
    distSupport (pushMap f μ) s₂ ↔ ∃ s₁, f s₁ = s₂ ∧ distSupport μ s₁ := by
  unfold distSupport pushMap
  have hTermNonneg : ∀ s₁ : S₁, 0 ≤ if f s₁ = s₂ then μ.w s₁ else 0 := fun s₁ => by
    split_ifs
    · exact μ.nonneg s₁
    · exact le_rfl
  constructor
  · intro hPos
    obtain ⟨s₁, _, hTermPos⟩ := (Finset.sum_pos_iff_of_nonneg fun x _ => hTermNonneg x).mp hPos
    by_cases hEq : f s₁ = s₂
    · exact ⟨s₁, hEq, by simpa [hEq] using hTermPos⟩
    · simp [hEq] at hTermPos
  · rintro ⟨s₁, hEq, hWPos⟩
    exact (Finset.sum_pos_iff_of_nonneg fun x _ => hTermNonneg x).mpr
      ⟨s₁, Finset.mem_univ s₁, by simpa [hEq] using hWPos⟩

/-- **Finite-Distribution Support Propagation Matches `BeliefFilter.beliefNext`:**
because weights are nonnegative, positive probability mass after `pushKernel` conditioned on `o`
coincides verbatim with `BeliefFilter.beliefNext D.supportObsStep (distSupport μ) a o`. -/
theorem supportPushKernelMatchesBeliefNext {S Act O : Type*} [Fintype S] [Fintype O]
    (D : StochSys S Act O) (μ : FinDist S) (a : Act) (o : O) (s' : S) :
    (D.obs s' = o ∧ distSupport (pushKernel (fun s => D.step s a) μ) s') ↔
      beliefNext D.supportObsStep (distSupport μ) a o s' := by
  have hTermNonneg : ∀ s : S, 0 ≤ μ.w s * (D.step s a).w s' :=
    fun s => mul_nonneg (μ.nonneg s) ((D.step s a).nonneg s')
  have hSupp : distSupport (pushKernel (fun s => D.step s a) μ) s' ↔
      ∃ s : S, distSupport μ s ∧ D.supportObsStep.step s a s' := by
    unfold distSupport pushKernel StochSys.supportObsStep
    constructor
    · intro hPos
      obtain ⟨s, _, hProdPos⟩ := (Finset.sum_pos_iff_of_nonneg fun x _ => hTermNonneg x).mp hPos
      have hμ : 0 < μ.w s := by
        by_contra hLe
        have hZ : μ.w s = 0 := le_antisymm (not_lt.mp hLe) (μ.nonneg s)
        simp [hZ] at hProdPos
      have hK : 0 < (D.step s a).w s' := by
        by_contra hLe
        have hZ : (D.step s a).w s' = 0 := le_antisymm (not_lt.mp hLe) ((D.step s a).nonneg s')
        simp [hZ] at hProdPos
      exact ⟨s, hμ, hK⟩
    · rintro ⟨s, hμ, hK⟩
      exact (Finset.sum_pos_iff_of_nonneg fun x _ => hTermNonneg x).mpr
        ⟨s, Finset.mem_univ s, mul_pos hμ hK⟩
  exact and_congr_right fun _ => hSupp

/-- **Exact `ε = 0` Support Commutation (`stochZeroSupportCommutes`):**
for any `f : StochDynHom D₁ D₂ 0`:
1. unconditional support commutation with `pushKernel` (exact Kemeny–Snell support projection);
2. observation-conditioned `BeliefFilter.beliefNext` commutes modulo `f.onObs` equality. -/
theorem stochZeroSupportCommutes
    {S₁ S₂ Act O₁ O₂ : Type*}
    [Fintype S₁] [Fintype S₂] [Fintype O₁] [Fintype O₂]
    {D₁ : StochSys S₁ Act O₁} {D₂ : StochSys S₂ Act O₂}
    (f : StochDynHom D₁ D₂ 0) (μ : FinDist S₁) (a : Act) (o₁ : O₁) (s₂' : S₂) :
    (distSupport (pushKernel (fun s₂ => D₂.step s₂ a) (pushMap f.onState μ)) s₂' ↔
      ∃ s₁' : S₁, f.onState s₁' = s₂' ∧
        distSupport (pushKernel (fun s₁ => D₁.step s₁ a) μ) s₁') ∧
    (beliefNext D₂.supportObsStep (distSupport (pushMap f.onState μ)) a (f.onObs o₁) s₂' ↔
      ∃ s₁' : S₁, f.onState s₁' = s₂' ∧ f.onObs (D₁.obs s₁') = f.onObs o₁ ∧
        ∃ s₁ : S₁, distSupport μ s₁ ∧ D₁.supportObsStep.step s₁ a s₁') := by
  have hExact : ∀ s₁, pushMap f.onState (D₁.step s₁ a) = D₂.step (f.onState s₁) a :=
    fun s₁ => (epsZeroRecoversExactQuotient f.onState D₁.step D₂.step f.stepApprox).1 s₁ a
  have hPushEq :
      pushMap f.onState (pushKernel (fun s₁ => D₁.step s₁ a) μ) =
        pushKernel (fun s₂ => D₂.step s₂ a) (pushMap f.onState μ) := by
    refine FinDist.ext fun z => ?_
    dsimp only [pushMap, pushKernel]
    calc ∑ s₁', (if f.onState s₁' = z then ∑ s₁, μ.w s₁ * (D₁.step s₁ a).w s₁' else 0)
        = ∑ s₁', ∑ s₁, μ.w s₁ * (if f.onState s₁' = z then (D₁.step s₁ a).w s₁' else 0) :=
          Finset.sum_congr rfl fun s₁' _ => by split_ifs <;> simp
      _ = ∑ s₁, μ.w s₁ * (pushMap f.onState (D₁.step s₁ a)).w z := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s₁ _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ s₁, μ.w s₁ * (D₂.step (f.onState s₁) a).w z :=
          Finset.sum_congr rfl fun s₁ _ => by rw [hExact s₁]
      _ = ∑ s₂, (pushMap f.onState μ).w s₂ * (D₂.step s₂ a).w z :=
          (sumPushMapMul f.onState μ (fun s₂ => (D₂.step s₂ a).w z)).symm
  have hMain :
      distSupport (pushKernel (fun s₂ => D₂.step s₂ a) (pushMap f.onState μ)) s₂' ↔
        ∃ s₁' : S₁, f.onState s₁' = s₂' ∧
          distSupport (pushKernel (fun s₁ => D₁.step s₁ a) μ) s₁' := by
    rw [← hPushEq, distSupportPushMap]
  refine ⟨hMain, ?_⟩
  rw [← supportPushKernelMatchesBeliefNext, hMain]
  constructor
  · rintro ⟨hObs₂, s₁', hImg, hSup⟩
    have hB₁ := (supportPushKernelMatchesBeliefNext D₁ μ a (D₁.obs s₁') s₁').mp ⟨rfl, hSup⟩
    have hObsEq : f.onObs (D₁.obs s₁') = f.onObs o₁ := by
      rw [f.obsComm s₁', hImg, hObs₂]
    exact ⟨s₁', hImg, hObsEq, hB₁.2⟩
  · rintro ⟨s₁', hImg, hObsEq, hExist⟩
    have hB₁ : beliefNext D₁.supportObsStep (distSupport μ) a (D₁.obs s₁') s₁' := ⟨rfl, hExist⟩
    have hSup := ((supportPushKernelMatchesBeliefNext D₁ μ a (D₁.obs s₁') s₁').mpr hB₁).2
    refine ⟨?_, s₁', hImg, hSup⟩
    rw [← hImg, ← f.obsComm s₁', hObsEq]

/-- When `f.onObs` is injective, `StochDynHom 0` recovers exact observation-indexed
`BeliefFilter.beliefNext` commutation with no residual `f.onObs` quotient. -/
theorem stochZeroSupportCommutesOfObsInj
    {S₁ S₂ Act O₁ O₂ : Type*}
    [Fintype S₁] [Fintype S₂] [Fintype O₁] [Fintype O₂]
    {D₁ : StochSys S₁ Act O₁} {D₂ : StochSys S₂ Act O₂}
    (f : StochDynHom D₁ D₂ 0) (hObsInj : Function.Injective f.onObs)
    (μ : FinDist S₁) (a : Act) (o₁ : O₁) (s₂' : S₂) :
    beliefNext D₂.supportObsStep (distSupport (pushMap f.onState μ)) a (f.onObs o₁) s₂' ↔
      ∃ s₁' : S₁, f.onState s₁' = s₂' ∧
        beliefNext D₁.supportObsStep (distSupport μ) a o₁ s₁' := by
  rw [(stochZeroSupportCommutes f μ a o₁ s₂').2]
  constructor
  · rintro ⟨s₁', hImg, hObsEq, hExist⟩
    exact ⟨s₁', hImg, hObsInj hObsEq, hExist⟩
  · rintro ⟨s₁', hImg, hObs, hExist⟩
    exact ⟨s₁', hImg, congrArg f.onObs hObs, hExist⟩

/-- **`BeliefFilter.historyLosslessIff` on a stochastic support (`stochZeroRecoversHistoryLossless`):**
on the positive-support transition system `D.supportObsStep`, full-fiber belief updates are
history-lossless iff `D.supportObsStep` satisfies `BeliefFilter.RevFiberComm`.
This is `historyLosslessIff D.supportObsStep a` for a single system `D`: despite the name it takes no
`StochDynHom` and no `ε`, and it does not say that losslessness passes from one system to another.
That fails even at `ε = 0` (`stochZeroNotTransfersHistoryLossless`). -/
theorem stochZeroRecoversHistoryLossless {S Act O : Type*} [Fintype S] [Fintype O]
    (D : StochSys S Act O) (a : Act) :
    (∀ o o',
      NonemptyBelief (beliefNext D.supportObsStep (obsFiber D.obs o) a o') →
      SubBelief (obsFiber D.obs o') (beliefNext D.supportObsStep (obsFiber D.obs o) a o')) ↔
    RevFiberComm (fun s t => 0 < (D.step s a).w t) D.obs :=
  historyLosslessIff D.supportObsStep a

/-- Deterministic source `StochSys` induced by a `ModularSystem` over permitted surgical
overrides `{ p : Idx × Mech // I p.1 p.2 }`. -/
noncomputable def surgicalMicroStochSys
    {S Q Idx Mech : Type*} {Val : Idx → Type*} [Fintype S] [Fintype Q]
    (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech) (I : Idx → Mech → Prop)
    (q : S → Q) : StochSys S { p : Idx × Mech // I p.1 p.2 } Q where
  step s p := diracDist (doStep M sys p.1.1 p.1.2 s)
  obs := q
  guard _ := True

/-- Deterministic target `StochSys` induced by a reduced macro surgical operator `reducedDo`. -/
noncomputable def surgicalMacroStochSys
    {Q Idx Mech : Type*} [Fintype Q]
    (I : Idx → Mech → Prop) (reducedDo : Q → Idx → Mech → Q) :
    StochSys Q { p : Idx × Mech // I p.1 p.2 } Q where
  step k p := diracDist (reducedDo k p.1.1 p.1.2)
  obs := _root_.id
  guard _ := True

/-- **Exact `ε = 0` Recovery of `ModularSurgicalQuotient` (`stochZeroRecoversSurgicalQuotient`):**
connects a Dirac `StochDynHom 0` with `onState = q` paired with `ModularWriteIsolated` directly to
`DeterministicQuotientBridge.existsDiracZeroIffModularSurgicalQuotient` and
`SurgicalIntervention.ModularSurgicalQuotient`. Note that `ModularWriteIsolated` is strictly
additional to `StochDynHom 0` (see `SurgicalIntervention.globalActionNotEntailsModularIsolation`). -/
theorem stochZeroRecoversSurgicalQuotient
    {S Q Idx Mech : Type*} {Val : Idx → Type*} [Fintype S] [Fintype Q]
    (q : S → Q) (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech)
    (scope : Idx → Idx → Prop) (I : Idx → Mech → Prop) :
    (∃ (reducedDo : Q → Idx → Mech → Q)
        (f : StochDynHom (surgicalMicroStochSys M sys I q)
          (surgicalMacroStochSys I reducedDo) 0),
        f.onState = q ∧ ModularWriteIsolated M sys scope I) ↔
      ModularSurgicalQuotient q M sys scope I := by
  rw [← existsDiracZeroIffModularSurgicalQuotient q M sys scope I]
  constructor
  · rintro ⟨reducedDo, f, hEq, hIso⟩
    refine ⟨reducedDo, hIso.1, ?_, ?_⟩
    · intro i m j s hi hj v
      simp only [diracChannelMarginal]
      rw [show M.channel j (M.stepOf (M.override sys i m) s) = M.channel j (M.stepOf sys s)
        from hIso.2 i m j s hi hj]
    · intro i m hi s
      have hStep := f.stepApprox s ⟨(i, m), hi⟩
      rw [hEq] at hStep
      exact hStep
  · rintro ⟨reducedDo, hSurg⟩
    have hMod := (existsDiracZeroIffModularSurgicalQuotient q M sys scope I).mp ⟨reducedDo, hSurg⟩
    refine ⟨reducedDo,
      ⟨q, _root_.id, le_rfl, fun s p => hSurg.2.2 p.1.1 p.1.2 p.2 s, fun _ => rfl, fun _ h => h⟩,
      rfl, hMod.2⟩

/-! ## 5. Sharpness Counterexamples -/

/-- **Sharpness 1 (`2 * T * ε = 1` breaks functional/surgical quotient):**
reuses `DeterministicQuotientBridge.halfTvAllowsSplitSurgicalFiber`: at `ε = 1/2`, `T = 1`,
`IsEpsApproxSurgicalQuotient` holds while `ModularSurgicalQuotient` and any Dirac `StochDynHom 0`
with `onState = Prod.fst` fail. -/
theorem halfTvBreaksFunctionalQuotient :
    let M := singleChannelSystem (Prod.swap : Bool × Bool → Bool × Bool)
    let q := (Prod.fst : Bool × Bool → Bool)
    IsEpsApproxSurgicalQuotient q M M.mech (fun _ _ => True) (fun _ _ => True)
      (fun f s => diracDist (M.stepOf f s)) (fun _ _ _ => fairBool) (1 / 2) ∧
    ¬ ModularSurgicalQuotient q M M.mech (fun _ _ => True) (fun _ _ => True) ∧
    ¬ ∃ (reducedDo : Bool → Unit → Unit → Bool)
        (f : StochDynHom (surgicalMicroStochSys M M.mech (fun _ _ => True) q)
          (surgicalMacroStochSys (fun _ _ => True) reducedDo) 0),
        f.onState = q := by
  intro M q
  have h := halfTvAllowsSplitSurgicalFiber
  refine ⟨h.1, h.2, ?_⟩
  rintro ⟨reducedDo, f, hEq⟩
  exact h.2 ((stochZeroRecoversSurgicalQuotient q M M.mech (fun _ _ => True)
    (fun _ _ => True)).mp ⟨reducedDo, f, hEq, fun _ => trivial, fun _ _ _ _ _ hj => (hj trivial).elim⟩)

/-- **Sharpness 2 — dropping `guardPull` breaks guard transfer even at `ε = 0`.** -/
theorem dropGuardPullBreaksGuardTransfer :
    let D₁ : StochSys Bool Unit Bool := ⟨fun s _ => diracDist s, _root_.id, fun s => s = true⟩
    let D₂ : StochSys Bool Unit Bool := ⟨fun s _ => diracDist s, _root_.id, fun _ => True⟩
    IsEpsApproxQuotient _root_.id D₁.step D₂.step 0 ∧
    (∀ s, _root_.id (D₁.obs s) = D₂.obs (_root_.id s)) ∧
    eventProb (iterKernel (fun z => D₂.step z ()) 1 (diracDist false)) D₂.guard = 1 ∧
    eventProb (iterKernel (fun s => D₁.step s ()) 1 (diracDist false)) D₁.guard = 0 := by
  refine ⟨fun s _ => by change tvDist (pushMap _root_.id (diracDist s)) (diracDist s) ≤ 0; rw [pushMapId]; exact le_of_eq (tvDistSelf _),
    fun _ => rfl, ?_, ?_⟩
  · norm_num [iterKernel, pushKernel, eventProb, diracDist, Fintype.sum_bool]
  · norm_num [iterKernel, pushKernel, eventProb, diracDist, Fintype.sum_bool]

/-- **Sharpness 3 — dropping `obsComm` breaks observation-level fiber-split transfer even when
`stepApprox` (`ε = 0`) and `guardPull` hold.** -/
theorem dropObsCommBreaksFiberSplitTransfer :
    let D₁ : StochSys Bool Unit Unit := ⟨fun s _ => diracDist s, fun _ => (), fun s => s = true⟩
    let D₂ : StochSys Bool Unit Bool := ⟨fun s _ => diracDist s, _root_.id, fun s => s = true⟩
    IsEpsApproxQuotient _root_.id D₁.step D₂.step 0 ∧
    (∀ s, D₂.guard (_root_.id s) → D₁.guard s) ∧
    (¬ ∃ onObs : Unit → Bool, ∀ s, onObs (D₁.obs s) = D₂.obs (_root_.id s)) ∧
    FiberSplit D₁.obs D₁.guard ∧
    ¬ FiberSplit D₂.obs D₂.guard := by
  refine ⟨fun s _ => by change tvDist (pushMap _root_.id (diracDist s)) (diracDist s) ≤ 0; rw [pushMapId]; exact le_of_eq (tvDistSelf _),
    fun _ h => h, ?_,
    ⟨true, false, rfl, rfl, fun h => Bool.noConfusion h⟩,
    fun ⟨x, y, hEq, hx, hy⟩ => hy (hEq.symm.trans hx)⟩
  rintro ⟨onObs, hComm⟩
  exact Bool.noConfusion ((hComm true).symm.trans (hComm false))

/-- **History-losslessness is not transferred along a `StochDynHom 0`:** the morphism below is the
identity on states, yet the source satisfies `RevFiberComm` and the target does not, because
`onObs` merges two source readings. By `stochZeroRecoversHistoryLossless`, `RevFiberComm` here is
exactly history-losslessness of the full-fiber update. -/
theorem stochZeroNotTransfersHistoryLossless :
    let D₁ : StochSys Bool Unit Bool := ⟨fun _ _ => diracDist false, _root_.id, fun _ => True⟩
    let D₂ : StochSys Bool Unit Unit := ⟨fun _ _ => diracDist false, fun _ => (), fun _ => True⟩
    (∃ f : StochDynHom D₁ D₂ 0, f.onState = _root_.id) ∧
    RevFiberComm (fun s t => 0 < (D₁.step s ()).w t) D₁.obs ∧
    ¬ RevFiberComm (fun s t => 0 < (D₂.step s ()).w t) D₂.obs := by
  intro D₁ D₂
  refine ⟨⟨⟨_root_.id, fun _ => (), le_rfl, ?_, fun _ => rfl, fun _ h => h⟩, rfl⟩, ?_, ?_⟩
  · intro s a
    rw [pushMapId]
    exact le_of_eq (tvDistSelf _)
  · intro s₁ t₁ t₂ hStep hObs
    have hEq : t₁ = t₂ := hObs
    exact ⟨s₁, rfl, hEq ▸ hStep⟩
  · intro hRev
    obtain ⟨_, _, hStep⟩ := hRev false false true
      (by change 0 < (diracDist false).w false; simp [diracDist]) rfl
    change 0 < (diracDist false).w true at hStep
    simp [diracDist] at hStep

/-- **Sharpness 4 — positive `ε` breaks support equivalence with `BeliefFilter`:**
at `ε = 1/4`, `StochDynHom D₁ D₂ (1/4)` holds, yet `D₂.supportObsStep` reaches `true` from
`false` while `D₁.supportObsStep` does not (explaining why `ε = 0` is strictly needed in
`stochZeroSupportCommutes`). -/
theorem posEpsBreaksSupportPreservation :
    let p₂ : FinDist Bool :=
      { w := fun b => if b then (1 / 4 : ℝ) else 3 / 4
        nonneg := fun b => by cases b <;> norm_num
        sumEqOne := by norm_num [Fintype.sum_bool] }
    let D₁ : StochSys Bool Unit Bool := ⟨fun _ _ => diracDist false, _root_.id, fun _ => True⟩
    let D₂ : StochSys Bool Unit Bool := ⟨fun _ _ => p₂, _root_.id, fun _ => True⟩
    Nonempty (StochDynHom D₁ D₂ (1 / 4)) ∧
    D₂.supportObsStep.step false () true ∧
    ¬ D₁.supportObsStep.step false () true := by
  intro p₂ D₁ D₂
  refine ⟨⟨⟨_root_.id, _root_.id, by norm_num, ?_, fun _ => rfl, fun _ h => h⟩⟩, ?_, ?_⟩
  · intro _ ()
    rw [pushMapId]
    norm_num [D₁, D₂, p₂, tvDist, diracDist, Fintype.sum_bool]
  · change 0 < (1 / 4 : ℝ)
    norm_num
  · change ¬ (0 < (diracDist false).w true)
    simp [diracDist]

/-- **Sharpness 5 — micro-peeking adaptive policies break even exact `ε = 0` `StochDynHom` bounds:**
reuses `AdaptiveQuotientRollout.microAdaptivePolicyBreaksMacroBound`. -/
theorem stochMicroPeekingBreaksMacroBound :
    let D₁ : StochSys (Bool × Bool) Bool Bool :=
      ⟨counterMicroKernel, Prod.fst, fun _ => True⟩
    let D₂ : StochSys Bool Bool Bool :=
      ⟨counterMacroKernel, _root_.id, fun _ => True⟩
    Nonempty (StochDynHom D₁ D₂ 0) ∧
    (∀ piMacro : Bool → Bool,
      tvDist
        (pushMap Prod.fst
          (pushKernel (fun p => counterMicroKernel p (counterMicroPolicy p)) counterFiberMix))
        (pushKernel (fun z => counterMacroKernel z (piMacro z))
          (pushMap Prod.fst counterFiberMix)) = 1 / 2) ∧
    (∀ piMacro : Bool → Bool, ∃ h : Bool,
      tvDist
        (pushMap Prod.fst
          (pushKernel (fun p => counterMicroKernel p (counterMicroPolicy p))
            (diracDist (false, h))))
        (pushKernel (fun z => counterMacroKernel z (piMacro z))
          (pushMap Prod.fst (diracDist (false, h)))) = 1) := by
  intro D₁ D₂
  have h := microAdaptivePolicyBreaksMacroBound
  exact ⟨⟨⟨Prod.fst, _root_.id, le_rfl, h.1, fun _ => rfl, fun _ hG => hG⟩⟩,
    h.2.1, h.2.2.2.2⟩

end Dao.Analysis.Quotients.MorphismTower
