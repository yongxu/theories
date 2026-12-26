import Dao.Core.Communication.AdaptiveSerialSync
import Dao.Analysis.Probability.Divergences
import Dao.Analysis.Probability.RationalStochastic
import Dao.Analysis.Quotients.AdaptiveQuotientRollout
import Dao.Analysis.Quotients.QuantitativeLift
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Probabilistic Adaptive Multi-Turn Dialogue Sync

**Main theorem.** `epsQuotientDialogueTvBound`: under an `ε`-approximate stochastic peer channel, any adaptive `DialogueTree` of depth at most `d` incurs output TV deviation at most `d * ε`.

Rank-1 quantitative lift of `Dao.Core.Communication.AdaptiveSerialSync` into finite Markov distributions and
kernels (domain-free):

1. **Stochastic Peer Channels (`StochPeerChannel`, `StochPeerChannel.ofFactored`, `marginalStep`,
   `reportKernel`, `reportMargin`):**
   Pairs a state-report transition kernel `jointStep : S → W → FinDist (S × O)` with its factored
   constructor from `(step : S → W → FinDist S)` and `(report : S → W → S → FinDist O)`,
   extracting the marginal state transition `marginalStep` and induced report marginal
   `reportMargin`.
2. **Adaptive Dialogue Evaluation & Broadcast Embedding (`dialogueKernel`, `evalDialogueDist`,
   `evalDialogueDistSendPosterior`, `evalBroadcastTreeEqRollout`,
   `evalDialogueDistTvContraction`):**
   Evaluates any `DialogueTree W O` into a valid `FinDist S` branching over observed reports
   `o : O` into `next o`, proves `evalDialogueDist ch (broadcastTree ws) μ =
   AdaptiveQuotientRollout.rolloutActionSeq (marginalStep ch) ws μ`, and establishes interactive
   total-variation non-expansion (`tvDist` data-processing inequality).
3. **Stochastic `ε`-Quotient Dialogue Bounds (`IsEpsApproxStochChannel`,
   `epsQuotientDialogueTvBound`, `exactQuotientDialoguePreservesDist`):**
   Proves that under `IsEpsApproxStochChannel q chMicro chMacro ε`, any `DialogueTree W O` of
   depth `≤ d` (`WithinDepth d tree`) incurs total-variation deviation at most `(d : ℝ) * ε`,
   collapsing to exact pushforward commutation at `ε = 0`.
4. **Quantitative Overlap Wall (`stochasticOverlapDialogueWall`):**
   Proves a Le Cam / total-variation separation ceiling: when two initial regime laws `μ₀, μ₁`
   induce report marginals within `δ = tvDist (reportMargin ch w μ₀) (reportMargin ch w μ₁)`,
   no single-step interactive response can separate report-mediated outcome probabilities by more
   than `δ` (collapsing to `0` at `δ = 0`). The state-level bound assumes that second-step success
   depends only on the chosen action. Incompatible regimes cannot achieve average
   single-step interactive target probability above `(1 + δ) / 2` (collapsing to `1 / 2` at
   `δ = 0`), quantitatively lifting `Dao.Core.Communication.AdaptiveSerialSync.overlappingReportBlocksAdaptiveSync`.
5. **Stochastic XOR Witness (`stochXorPeer`, `probAdaptiveBeatsBroadcastWitness`):**
   Constructive two-regime stochastic XOR peer with report flip error `η` (`0 ≤ η ∧ η ≤ 1 / 2`)
   proving every fixed broadcast sequence yields terminal target probability `1 / 2`, whereas the
   depth-2 adaptive protocol `xorAdaptiveTree` achieves `1 - η` (strictly above `1 / 2` when
   `η < 1 / 2`, matching report TV `1 - 2η` and collapsing to `1 / 2` at `η = 1 / 2`).
6. **Computable `F5` Rational Bridge (`RatStochPeerChannel`, `checkRatEpsStochChannel`,
   `ratStochChannelCheckSound`):**
   Bridges the decidable rational simplex checker `checkRatEpsStochChannel` into
   `IsEpsApproxStochChannel`, `epsQuotientDialogueTvBound`, and open-loop rollout bounds.

Boundary note: all state, quotient, action, and report carriers `(S, Q, W, O)` are
assumed to be finite discrete types (`[Fintype]`), and all quantitative bounds assume the modeled
`jointStep` kernels (or certified `ε`-quotient gaps) faithfully capture the physical channel;
unmodeled side-channels, infinite/continuous state spaces, and empirical premise calibration remain
outside the formal finite-simplex guarantee.
-/

namespace Dao.Analysis.Quotients.ProbAdaptiveSync

open scoped BigOperators
open Classical
open Dao.Core.Communication.AdaptiveSerialSync
open Dao.Analysis.Probability.Divergences
open Dao.Analysis.Quotients.QuantitativeLift
open Dao.Analysis.Probability.RationalStochastic
open Dao.Analysis.Quotients.AdaptiveQuotientRollout

/-! ## 1. Stochastic Peer Channels & Factored Construction -/

section ChannelDefs

/-- Stochastic peer channel over state space `S`, action space `W`, and report space `O`,
emitting a joint distribution over `(nextState, report) : S × O` at each `(s, w)`. -/
structure StochPeerChannel (S W O : Type*) [Fintype S] [Fintype O] where
  jointStep : S → W → FinDist (S × O)

/-- Factored constructor building a `StochPeerChannel` from a state transition kernel `step` and
a state-action-next-state report emission kernel `report`. -/
noncomputable def StochPeerChannel.ofFactored {S W O : Type*} [Fintype S] [Fintype O]
    (step : S → W → FinDist S) (report : S → W → S → FinDist O) :
    StochPeerChannel S W O where
  jointStep s w :=
    { w := fun so => (step s w).w so.1 * (report s w so.1).w so.2
      nonneg := fun so =>
        mul_nonneg ((step s w).nonneg so.1) ((report s w so.1).nonneg so.2)
      sumEqOne := by
        rw [Fintype.sum_prod_type]
        calc ∑ s' : S, ∑ o : O, (step s w).w s' * (report s w s').w o
            = ∑ s' : S, (step s w).w s' * ∑ o : O, (report s w s').w o :=
              Finset.sum_congr rfl fun s' _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ s' : S, (step s w).w s' :=
              Finset.sum_congr rfl fun s' _ => by rw [(report s w s').sumEqOne, mul_one]
          _ = 1 := (step s w).sumEqOne }

/-- Marginal state transition kernel `S → W → FinDist S` obtained by marginalizing out reports. -/
noncomputable def marginalStep {S W O : Type*} [Fintype S] [Fintype O]
    (ch : StochPeerChannel S W O) : S → W → FinDist S :=
  fun s w => pushMap Prod.fst (ch.jointStep s w)

/-- For a factored channel `StochPeerChannel.ofFactored step report`, `marginalStep` recovers
`step` identically. -/
theorem marginalStepOfFactored {S W O : Type*} [Fintype S] [Fintype O]
    (step : S → W → FinDist S) (report : S → W → S → FinDist O) :
    marginalStep (StochPeerChannel.ofFactored step report) = step := by
  funext s w
  refine FinDist.ext fun s' => ?_
  dsimp only [marginalStep, StochPeerChannel.ofFactored, pushMap]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single s']
  · simp only [↓reduceIte, ← Finset.mul_sum, (report s w s').sumEqOne, mul_one]
  · intro u _ hu
    exact Finset.sum_eq_zero fun o _ => by simp [hu]
  · intro hMem
    exact absurd (Finset.mem_univ s') hMem

/-- Coordinate formula `(marginalStep ch s w).w s' = ∑ o, (ch.jointStep s w).w (s', o)`. -/
theorem marginalStepWeight {S W O : Type*} [Fintype S] [Fintype O]
    (ch : StochPeerChannel S W O) (s : S) (w : W) (s' : S) :
    (marginalStep ch s w).w s' = ∑ o : O, (ch.jointStep s w).w (s', o) := by
  dsimp only [marginalStep, pushMap]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single s']
  · refine Finset.sum_congr rfl fun o _ => ?_
    simp
  · intro u _ hu
    exact Finset.sum_eq_zero fun o _ => by simp [hu]
  · intro hMem
    exact absurd (Finset.mem_univ s') hMem

/-- One-step report emission kernel `S → Δ(O)` under action `w`. -/
noncomputable def reportKernel {S W O : Type*} [Fintype S] [Fintype O]
    (ch : StochPeerChannel S W O) (w : W) : FinKernel S O :=
  fun s => pushMap Prod.snd (ch.jointStep s w)

/-- Marginal report distribution on `O` induced by initial state law `μ` and action `w`. -/
noncomputable def reportMargin {S W O : Type*} [Fintype S] [Fintype O]
    (ch : StochPeerChannel S W O) (w : W) (μ : FinDist S) : FinDist O :=
  pushKernel (reportKernel ch w) μ

/-- `reportMargin ch w μ` equals the second marginal of `pushKernel (fun s => ch.jointStep s w) μ`. -/
theorem reportMarginEqPushMapSnd {S W O : Type*} [Fintype S] [Fintype O]
    (ch : StochPeerChannel S W O) (w : W) (μ : FinDist S) :
    reportMargin ch w μ = pushMap Prod.snd (pushKernel (fun s => ch.jointStep s w) μ) := by
  refine FinDist.ext fun o => ?_
  dsimp only [reportMargin, reportKernel, pushKernel, pushMap]
  calc ∑ s : S, μ.w s * ∑ p : S × O, (if p.2 = o then (ch.jointStep s w).w p else 0)
      = ∑ s : S, ∑ p : S × O, μ.w s * (if p.2 = o then (ch.jointStep s w).w p else 0) :=
        Finset.sum_congr rfl fun s _ => Finset.mul_sum _ _ _
    _ = ∑ p : S × O, ∑ s : S, μ.w s * (if p.2 = o then (ch.jointStep s w).w p else 0) :=
        Finset.sum_comm
    _ = ∑ p : S × O, if p.2 = o then ∑ s : S, μ.w s * (ch.jointStep s w).w p else 0 :=
        Finset.sum_congr rfl fun p _ => by
          by_cases h : p.2 = o
          · simp [h]
          · simp [h]

/-- Coordinate formula for `reportMargin` of a factored channel. -/
theorem reportMarginOfFactoredWeight {S W O : Type*} [Fintype S] [Fintype O]
    (step : S → W → FinDist S) (report : S → W → S → FinDist O)
    (w : W) (μ : FinDist S) (o : O) :
    (reportMargin (StochPeerChannel.ofFactored step report) w μ).w o =
      ∑ s : S, μ.w s * ∑ s' : S, (step s w).w s' * (report s w s').w o := by
  dsimp only [reportMargin, reportKernel, pushKernel, pushMap, StochPeerChannel.ofFactored]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single o]
  · refine Finset.sum_congr rfl fun s' _ => ?_
    simp
  · intro o' _ ho'
    exact Finset.sum_eq_zero fun s' _ => by simp [ho']
  · intro hMem
    exact absurd (Finset.mem_univ o) hMem

end ChannelDefs

/-! ## 2. Dialogue Evaluation, Broadcast Equivalence & Interactive DPI -/

section DialogueEvaluation

/-- State-to-state transition kernel induced by executing `DialogueTree W O` over `ch`. -/
noncomputable def dialogueKernel {S W O : Type*} [Fintype S] [Fintype O]
    (ch : StochPeerChannel S W O) : DialogueTree W O → FinKernel S S
  | .leaf => diracDist
  | .send w next => fun s =>
      pushKernel (fun p : S × O => dialogueKernel ch (next p.2) p.1) (ch.jointStep s w)

/-- Evaluate a `DialogueTree W O` over a stochastic peer channel `ch` starting from initial state
distribution `μ : FinDist S`, returning a valid terminal `FinDist S`. -/
noncomputable def evalDialogueDist {S W O : Type*} [Fintype S] [Fintype O]
    (ch : StochPeerChannel S W O) (tree : DialogueTree W O) (μ : FinDist S) : FinDist S :=
  pushKernel (dialogueKernel ch tree) μ

/-- Evaluating a `.leaf` dialogue leaves `μ` unchanged. -/
theorem evalDialogueDistLeaf {S W O : Type*} [Fintype S] [Fintype O]
    (ch : StochPeerChannel S W O) (μ : FinDist S) :
    evalDialogueDist ch .leaf μ = μ := by
  refine FinDist.ext fun t => ?_
  dsimp only [evalDialogueDist, dialogueKernel, pushKernel, diracDist]
  rw [Finset.sum_eq_single t]
  · simp
  · intro s _ hs
    simp [Ne.symm hs]
  · intro hMem
    exact absurd (Finset.mem_univ t) hMem

/-- Coordinate formula for `dialogueKernel` at `.send w next`, branching over observed reports `o`. -/
theorem dialogueKernelSendWeight {S W O : Type*} [Fintype S] [Fintype O]
    (ch : StochPeerChannel S W O) (w : W) (next : O → DialogueTree W O) (s t : S) :
    (dialogueKernel ch (.send w next) s).w t =
      ∑ o : O, ∑ s' : S, (ch.jointStep s w).w (s', o) * (dialogueKernel ch (next o) s').w t := by
  dsimp only [dialogueKernel, pushKernel]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- Evaluating `.send w next` branches over the joint `(s', o)` mass induced by `(μ, ch.jointStep)`
into the continuation `next o` from `s'`. -/
theorem evalDialogueDistSendWeight {S W O : Type*} [Fintype S] [Fintype O]
    (ch : StochPeerChannel S W O) (w : W) (next : O → DialogueTree W O)
    (μ : FinDist S) (t : S) :
    (evalDialogueDist ch (.send w next) μ).w t =
      ∑ o : O, ∑ s' : S,
        (∑ s : S, μ.w s * (ch.jointStep s w).w (s', o)) *
          (evalDialogueDist ch (next o) (diracDist s')).w t := by
  have hDirac : ∀ (o : O) (s' : S),
      (evalDialogueDist ch (next o) (diracDist s')).w t =
        (dialogueKernel ch (next o) s').w t := by
    intro o s'
    dsimp only [evalDialogueDist, pushKernel, diracDist]
    rw [Finset.sum_eq_single s']
    · simp
    · intro u _ hu
      simp [hu]
    · intro hMem
      exact absurd (Finset.mem_univ s') hMem
  dsimp only [evalDialogueDist, pushKernel]
  calc ∑ s : S, μ.w s * (dialogueKernel ch (.send w next) s).w t
      = ∑ s : S, μ.w s * ∑ o : O, ∑ s' : S,
          (ch.jointStep s w).w (s', o) * (dialogueKernel ch (next o) s').w t :=
        Finset.sum_congr rfl fun s _ => by rw [dialogueKernelSendWeight]
    _ = ∑ s : S, ∑ o : O, ∑ s' : S,
          μ.w s * ((ch.jointStep s w).w (s', o) * (dialogueKernel ch (next o) s').w t) :=
        Finset.sum_congr rfl fun s _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun o _ => Finset.mul_sum _ _ _
    _ = ∑ o : O, ∑ s : S, ∑ s' : S,
          μ.w s * ((ch.jointStep s w).w (s', o) * (dialogueKernel ch (next o) s').w t) :=
        Finset.sum_comm
    _ = ∑ o : O, ∑ s' : S, ∑ s : S,
          μ.w s * ((ch.jointStep s w).w (s', o) * (dialogueKernel ch (next o) s').w t) :=
        Finset.sum_congr rfl fun o _ => Finset.sum_comm
    _ = ∑ o : O, ∑ s' : S,
          (∑ s : S, μ.w s * (ch.jointStep s w).w (s', o)) *
            (evalDialogueDist ch (next o) (diracDist s')).w t :=
        Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun s' _ => by
          rw [hDirac o s', Finset.sum_mul]
          exact Finset.sum_congr rfl fun s _ => by ring

private theorem reportMarginWeightEq {S W O : Type*} [Fintype S] [Fintype O]
    (ch : StochPeerChannel S W O) (w : W) (μ : FinDist S) (o : O) :
    ∑ s' : S, ∑ s : S, μ.w s * (ch.jointStep s w).w (s', o) = (reportMargin ch w μ).w o := by
  rw [reportMarginEqPushMapSnd]
  dsimp only [pushMap, pushKernel]
  rw [Fintype.sum_prod_type]
  dsimp only
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_eq_single o]
  · refine Finset.sum_congr rfl fun s' _ => ?_
    simp
  · intro o' _ ho'
    exact Finset.sum_eq_zero fun s' _ => by simp [ho']
  · intro hMem
    exact absurd (Finset.mem_univ o) hMem

/-- Conditional posterior state law on `S` given a non-zero-probability report `o : O`. -/
noncomputable def condPostDist {S W O : Type*} [Fintype S] [Fintype O]
    (ch : StochPeerChannel S W O) (w : W) (μ : FinDist S) (o : O)
    (hPos : (reportMargin ch w μ).w o ≠ 0) : FinDist S where
  w s' := (∑ s : S, μ.w s * (ch.jointStep s w).w (s', o)) / (reportMargin ch w μ).w o
  nonneg s' := div_nonneg
    (Finset.sum_nonneg fun s _ => mul_nonneg (μ.nonneg s) ((ch.jointStep s w).nonneg (s', o)))
    ((reportMargin ch w μ).nonneg o)
  sumEqOne := by
    rw [← Finset.sum_div, reportMarginWeightEq, div_self hPos]

/-- Exact Bayesian report-branching decomposition of `evalDialogueDist` at `.send w next`. -/
theorem evalDialogueDistSendPosterior {S W O : Type*} [Fintype S] [Fintype O]
    (ch : StochPeerChannel S W O) (w : W) (next : O → DialogueTree W O)
    (μ : FinDist S) (t : S) :
    (evalDialogueDist ch (.send w next) μ).w t =
      ∑ o : O,
        if h : (reportMargin ch w μ).w o = 0 then 0
        else (reportMargin ch w μ).w o *
          (evalDialogueDist ch (next o) (condPostDist ch w μ o h)).w t := by
  rw [evalDialogueDistSendWeight]
  refine Finset.sum_congr rfl fun o _ => ?_
  by_cases hZero : (reportMargin ch w μ).w o = 0
  · rw [dif_pos hZero]
    have hMarg : ∑ s' : S, ∑ s : S, μ.w s * (ch.jointStep s w).w (s', o) = 0 := by
      rw [reportMarginWeightEq, hZero]
    have hAllZero : ∀ s' ∈ (Finset.univ : Finset S),
        ∑ s : S, μ.w s * (ch.jointStep s w).w (s', o) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun s' _ =>
        Finset.sum_nonneg fun s _ =>
          mul_nonneg (μ.nonneg s) ((ch.jointStep s w).nonneg (s', o))).mp hMarg
    exact Finset.sum_eq_zero fun s' _ => by rw [hAllZero s' (Finset.mem_univ s'), zero_mul]
  · rw [dif_neg hZero]
    have hDirac : ∀ s' : S, (evalDialogueDist ch (next o) (diracDist s')).w t =
        (dialogueKernel ch (next o) s').w t := by
      intro s'
      dsimp only [evalDialogueDist, pushKernel, diracDist]
      rw [Finset.sum_eq_single s']
      · simp
      · intro u _ hu
        simp [hu]
      · intro hMem
        exact absurd (Finset.mem_univ s') hMem
    simp_rw [hDirac]
    dsimp only [evalDialogueDist, pushKernel, condPostDist]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    field_simp [hZero]

private theorem dialogueKernelBroadcastCons {S W O : Type*} [Fintype S] [Fintype O]
    (ch : StochPeerChannel S W O) (w : W) (ws : List W) (s : S) :
    dialogueKernel ch (broadcastTree (O := O) (w :: ws)) s =
      pushKernel (dialogueKernel ch (broadcastTree (O := O) ws)) (marginalStep ch s w) := by
  refine FinDist.ext fun t => ?_
  change (dialogueKernel ch (.send w (fun _ => broadcastTree ws)) s).w t = _
  rw [dialogueKernelSendWeight]
  dsimp only [pushKernel]
  calc ∑ o : O, ∑ s' : S,
        (ch.jointStep s w).w (s', o) * (dialogueKernel ch (broadcastTree ws) s').w t
      = ∑ s' : S, ∑ o : O,
          (ch.jointStep s w).w (s', o) * (dialogueKernel ch (broadcastTree ws) s').w t :=
        Finset.sum_comm
    _ = ∑ s' : S, (∑ o : O, (ch.jointStep s w).w (s', o)) *
          (dialogueKernel ch (broadcastTree ws) s').w t :=
        Finset.sum_congr rfl fun s' _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ s' : S, (marginalStep ch s w).w s' *
          (dialogueKernel ch (broadcastTree ws) s').w t :=
        Finset.sum_congr rfl fun s' _ => by rw [marginalStepWeight]

/-- **Broadcast Tree Embedding Equivalence (`evalBroadcastTreeEqRollout`):**
evaluating an oblivious `broadcastTree ws` over a stochastic peer channel `ch` equals the
open-loop `rolloutActionSeq` of its marginalized kernel `marginalStep ch`. -/
theorem evalBroadcastTreeEqRollout {S W O : Type*} [Fintype S] [Fintype O]
    (ch : StochPeerChannel S W O) :
    ∀ (ws : List W) (μ : FinDist S),
      evalDialogueDist ch (broadcastTree (O := O) ws) μ =
        rolloutActionSeq (marginalStep ch) ws μ
  | [], μ => by
    change evalDialogueDist ch .leaf μ = μ
    exact evalDialogueDistLeaf ch μ
  | w :: ws, μ => by
    have hComp : evalDialogueDist ch (broadcastTree (O := O) (w :: ws)) μ =
        evalDialogueDist ch (broadcastTree (O := O) ws)
          (pushKernel (fun s => marginalStep ch s w) μ) := by
      refine FinDist.ext fun t => ?_
      dsimp only [evalDialogueDist, pushKernel]
      calc ∑ s : S, μ.w s * (dialogueKernel ch (broadcastTree (w :: ws)) s).w t
          = ∑ s : S, μ.w s *
              (pushKernel (dialogueKernel ch (broadcastTree ws)) (marginalStep ch s w)).w t :=
            Finset.sum_congr rfl fun s _ => by rw [dialogueKernelBroadcastCons]
        _ = ∑ s : S, ∑ s' : S, μ.w s *
              ((marginalStep ch s w).w s' * (dialogueKernel ch (broadcastTree ws) s').w t) :=
            Finset.sum_congr rfl fun s _ => by
              dsimp only [pushKernel]
              rw [Finset.mul_sum]
        _ = ∑ s' : S, ∑ s : S, μ.w s *
              ((marginalStep ch s w).w s' * (dialogueKernel ch (broadcastTree ws) s').w t) :=
            Finset.sum_comm
        _ = ∑ s' : S, (∑ s : S, μ.w s * (marginalStep ch s w).w s') *
              (dialogueKernel ch (broadcastTree ws) s').w t :=
            Finset.sum_congr rfl fun s' _ => by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun s _ => by ring
    rw [hComp, evalBroadcastTreeEqRollout ch ws]
    rfl

/-- **Interactive Dialogue Data-Processing Inequality (`evalDialogueDistTvContraction`):**
evaluating any `DialogueTree W O` over `ch` cannot increase total-variation distance between
initial state distributions. -/
@[pillar P2 construction]
theorem evalDialogueDistTvContraction {S W O : Type*} [Fintype S] [Fintype O]
    (ch : StochPeerChannel S W O) (tree : DialogueTree W O) (μ ν : FinDist S) :
    tvDist (evalDialogueDist ch tree μ) (evalDialogueDist ch tree ν) ≤ tvDist μ ν :=
  tvDistDpi (dialogueKernel ch tree) μ ν

end DialogueEvaluation

/-! ## 3. Stochastic `ε`-Quotient Channels & Depth-Bounded Dialogue Bounds -/

section StochasticQuotientDialogue

/-- Stochastic `ε`-approximate peer channel quotient (`0 ≤ ε`): at every `(s, w)`, projecting
the joint `(nextState, report)` pair via `Prod.map q id` stays within `ε` in total variation of
the macro channel's joint law at `(q s, w)`. -/
def IsEpsApproxStochChannel {S Q W O : Type*} [Fintype S] [Fintype Q] [Fintype O]
    (q : S → Q) (chMicro : StochPeerChannel S W O) (chMacro : StochPeerChannel Q W O)
    (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ s w, tvDist (pushMap (Prod.map q id) (chMicro.jointStep s w))
    (chMacro.jointStep (q s) w) ≤ ε

/-- An `ε`-approximate stochastic channel induces an `ε`-approximate quotient on `marginalStep`. -/
theorem isEpsApproxStochChannelMarginal {S Q W O : Type*} [Fintype S] [Fintype Q] [Fintype O]
    (q : S → Q) (chMicro : StochPeerChannel S W O) (chMacro : StochPeerChannel Q W O)
    {ε : ℝ} (hEps : IsEpsApproxStochChannel q chMicro chMacro ε) :
    IsEpsApproxQuotient q (marginalStep chMicro) (marginalStep chMacro) ε := by
  intro s w
  have hL : pushMap q (marginalStep chMicro s w) =
      pushMap Prod.fst (pushMap (Prod.map q id) (chMicro.jointStep s w)) := by
    dsimp only [marginalStep]
    rw [← pushMapComp, ← pushMapComp]
    rfl
  rw [hL]
  exact (tvDistPushMapLe Prod.fst _ _).trans (hEps.2 s w)

private theorem dialogueKernelEpsTvLe {S Q W O : Type*} [Fintype S] [Fintype Q] [Fintype O]
    (q : S → Q) (chMicro : StochPeerChannel S W O) (chMacro : StochPeerChannel Q W O)
    {ε : ℝ} (hEps : IsEpsApproxStochChannel q chMicro chMacro ε) :
    ∀ (d : ℕ) (tree : DialogueTree W O), WithinDepth d tree →
      ∀ s : S,
        tvDist (pushMap q (dialogueKernel chMicro tree s)) (dialogueKernel chMacro tree (q s)) ≤
          (d : ℝ) * ε
  | d, .leaf, _, s => by
    dsimp only [dialogueKernel]
    rw [pushMapDirac, tvDistSelf]
    exact mul_nonneg (Nat.cast_nonneg d) hEps.1
  | 0, .send _ _, hDepth, _ => False.elim hDepth
  | d + 1, .send w next, hDepth, s => by
    have ih : ∀ p : S × O,
        tvDist (pushMap q (dialogueKernel chMicro (next p.2) p.1))
          (dialogueKernel chMacro (next p.2) (Prod.map q id p).1) ≤ (d : ℝ) * ε :=
      fun ⟨s', o⟩ => dialogueKernelEpsTvLe q chMicro chMacro hEps d (next o) (hDepth o) s'
    have hStep := epsqHeteroPushforwardPushKernelTvLe (Prod.map q id) q
      (fun p : S × O => dialogueKernel chMicro (next p.2) p.1)
      (fun p : Q × O => dialogueKernel chMacro (next p.2) p.1)
      ih (chMicro.jointStep s w) (chMacro.jointStep (q s) w)
    have hHead := hEps.2 s w
    dsimp only [dialogueKernel]
    push_cast
    linarith

/-- **Depth-Bounded Stochastic Quotient Dialogue Bound (`epsQuotientDialogueTvBound`, P3 construction):**
under `IsEpsApproxStochChannel q chMicro chMacro ε`, any interactive protocol `tree` of depth
`≤ d` incurs total-variation deviation at most `(d : ℝ) * ε` from initial law `p₀`. -/
@[pillar P3 construction]
theorem epsQuotientDialogueTvBound {S Q W O : Type*} [Fintype S] [Fintype Q] [Fintype O]
    (q : S → Q) (chMicro : StochPeerChannel S W O) (chMacro : StochPeerChannel Q W O)
    {ε : ℝ} (hEps : IsEpsApproxStochChannel q chMicro chMacro ε)
    {d : ℕ} {tree : DialogueTree W O} (hDepth : WithinDepth d tree) (p₀ : FinDist S) :
    tvDist (pushMap q (evalDialogueDist chMicro tree p₀))
      (evalDialogueDist chMacro tree (pushMap q p₀)) ≤ (d : ℝ) * ε := by
  have hRow := dialogueKernelEpsTvLe q chMicro chMacro hEps d tree hDepth
  have hBound := epsqPushforwardPushKernelTvLe q
    (dialogueKernel chMicro tree) (dialogueKernel chMacro tree) hRow p₀ (pushMap q p₀)
  rwa [tvDistSelf, zero_add] at hBound

/-- Every `DialogueTree W O` over a finite report type `[Fintype O]` admits a uniform depth
bound `d : ℕ`. -/
theorem existsWithinDepth {W O : Type*} [Fintype O] :
    ∀ tree : DialogueTree W O, ∃ d : ℕ, WithinDepth d tree
  | .leaf => ⟨0, trivial⟩
  | .send _ next => by
    choose dBranch hdBranch using fun o => existsWithinDepth (next o)
    refine ⟨Finset.univ.sup dBranch + 1, fun o => ?_⟩
    exact withinDepthMono (Finset.le_sup (Finset.mem_univ o)) (hdBranch o)

/-- **Exact `ε = 0` Stochastic Quotient Dialogue Preservation (`exactQuotientDialoguePreservesDist`):**
when `ε = 0`, quotient projection `pushMap q` commutes strictly with `evalDialogueDist` for
every `DialogueTree W O` and every initial distribution `p₀`. -/
theorem exactQuotientDialoguePreservesDist {S Q W O : Type*} [Fintype S] [Fintype Q] [Fintype O]
    (q : S → Q) (chMicro : StochPeerChannel S W O) (chMacro : StochPeerChannel Q W O)
    (hZero : IsEpsApproxStochChannel q chMicro chMacro 0)
    (tree : DialogueTree W O) (p₀ : FinDist S) :
    pushMap q (evalDialogueDist chMicro tree p₀) =
      evalDialogueDist chMacro tree (pushMap q p₀) := by
  obtain ⟨d, hd⟩ := existsWithinDepth tree
  have hTv := epsQuotientDialogueTvBound q chMicro chMacro hZero hd p₀
  rw [mul_zero] at hTv
  exact (tvDistEqZeroIff _ _).mp (le_antisymm hTv (tvDistNonneg _ _))

end StochasticQuotientDialogue

/-! ## 4. Quantitative Overlap Wall (Le Cam / TV Separation Bound) -/

section OverlapWall

/-- Probability mass assigned to predicate `pred` by distribution `μ`. -/
noncomputable def eventProb {α : Type*} [Fintype α] (pred : α → Prop) (μ : FinDist α) : ℝ :=
  ∑ a : α, if pred a then μ.w a else 0

/-- `eventProb` lies in `[0, 1]`. -/
theorem eventProbMemIcc {α : Type*} [Fintype α] (pred : α → Prop) (μ : FinDist α) :
    0 ≤ eventProb pred μ ∧ eventProb pred μ ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun a _ => by split_ifs <;> [exact μ.nonneg a; exact le_rfl], ?_⟩
  calc eventProb pred μ
      ≤ ∑ a : α, μ.w a := Finset.sum_le_sum fun a _ => by
        split_ifs
        · exact le_rfl
        · exact μ.nonneg a
    _ = 1 := μ.sumEqOne

/-- Variational total-variation inequality: for any `[0, 1]`-bounded function `f : α → ℝ`,
`|E_μ[f] - E_ν[f]| ≤ tvDist μ ν`. -/
theorem absExpectSubLeTvDist {α : Type*} [Fintype α]
    (μ ν : FinDist α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    |∑ a : α, μ.w a * f a - ∑ a : α, ν.w a * f a| ≤ tvDist μ ν := by
  have hZero : ∑ a : α, (1 / 2 : ℝ) * (μ.w a - ν.w a) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, μ.sumEqOne, ν.sumEqOne, sub_self, mul_zero]
  have hCenter : (∑ a : α, μ.w a * f a) - ∑ a : α, ν.w a * f a =
      ∑ a : α, (f a - 1 / 2) * (μ.w a - ν.w a) := by
    calc (∑ a : α, μ.w a * f a) - ∑ a : α, ν.w a * f a
        = ∑ a : α, f a * (μ.w a - ν.w a) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ = (∑ a : α, f a * (μ.w a - ν.w a)) - ∑ a : α, (1 / 2 : ℝ) * (μ.w a - ν.w a) := by
          rw [hZero, sub_zero]
      _ = ∑ a : α, (f a - 1 / 2) * (μ.w a - ν.w a) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun a _ => by ring
  rw [hCenter]
  calc |∑ a : α, (f a - 1 / 2) * (μ.w a - ν.w a)|
      ≤ ∑ a : α, |(f a - 1 / 2) * (μ.w a - ν.w a)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : α, |f a - 1 / 2| * |μ.w a - ν.w a| :=
        Finset.sum_congr rfl fun a _ => abs_mul _ _
    _ ≤ ∑ a : α, (1 / 2 : ℝ) * |μ.w a - ν.w a| :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
          (abs_le.mpr ⟨by linarith [(hf a).1], by linarith [(hf a).2]⟩) (abs_nonneg _)
    _ = tvDist μ ν := by
        rw [← Finset.mul_sum]
        rfl

/-- `eventProb` expressed as expectation of the `{0, 1}` indicator. -/
theorem eventProbEqSumMul {α : Type*} [Fintype α] (pred : α → Prop) (μ : FinDist α) :
    eventProb pred μ = ∑ a : α, μ.w a * (if pred a then (1 : ℝ) else 0) := by
  unfold eventProb
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

private theorem eventProbEvalTwoStep {S W O : Type*} [Fintype S] [Fintype O]
    (ch : StochPeerChannel S W O) (w : W) (resp : O → W) (ok : S → Prop) (μ : FinDist S) :
    eventProb ok (evalDialogueDist ch (.send w (fun o => .send (resp o) (fun _ => .leaf))) μ) =
      ∑ s : S, μ.w s * ∑ p : S × O, (ch.jointStep s w).w p *
        eventProb ok (marginalStep ch p.1 (resp p.2)) := by
  have hLeaf : ∀ (a : W) (s' : S),
      eventProb ok (dialogueKernel ch (.send a (fun _ => .leaf)) s') =
        eventProb ok (marginalStep ch s' a) := by
    intro a s'
    have hDist : dialogueKernel ch (.send a (fun _ => .leaf)) s' = marginalStep ch s' a := by
      refine FinDist.ext fun t => ?_
      rw [dialogueKernelSendWeight, marginalStepWeight]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [Finset.sum_eq_single t]
      · simp [dialogueKernel, diracDist]
      · intro u _ hu
        simp [dialogueKernel, diracDist, Ne.symm hu]
      · intro hMem
        exact absurd (Finset.mem_univ t) hMem
    rw [hDist]
  rw [eventProbEqSumMul]
  dsimp only [evalDialogueDist, pushKernel]
  calc ∑ t : S, (∑ s : S, μ.w s * (dialogueKernel ch (.send w (fun o => .send (resp o) (fun _ => .leaf))) s).w t) *
        (if ok t then (1 : ℝ) else 0)
      = ∑ t : S, ∑ s : S, μ.w s *
          ((dialogueKernel ch (.send w (fun o => .send (resp o) (fun _ => .leaf))) s).w t *
            (if ok t then (1 : ℝ) else 0)) :=
        Finset.sum_congr rfl fun t _ => by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun s _ => by ring
    _ = ∑ s : S, μ.w s * ∑ t : S,
          (dialogueKernel ch (.send w (fun o => .send (resp o) (fun _ => .leaf))) s).w t *
            (if ok t then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ s : S, μ.w s * ∑ p : S × O, (ch.jointStep s w).w p *
          eventProb ok (marginalStep ch p.1 (resp p.2)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        congr 1
        dsimp only [dialogueKernel, pushKernel]
        calc ∑ t : S, (∑ p : S × O, (ch.jointStep s w).w p *
                (dialogueKernel ch (.send (resp p.2) (fun _ => .leaf)) p.1).w t) *
              (if ok t then (1 : ℝ) else 0)
            = ∑ t : S, ∑ p : S × O, (ch.jointStep s w).w p *
                ((dialogueKernel ch (.send (resp p.2) (fun _ => .leaf)) p.1).w t *
                  (if ok t then (1 : ℝ) else 0)) :=
              Finset.sum_congr rfl fun t _ => by
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun p _ => by ring
          _ = ∑ p : S × O, (ch.jointStep s w).w p * ∑ t : S,
                (dialogueKernel ch (.send (resp p.2) (fun _ => .leaf)) p.1).w t *
                  (if ok t then (1 : ℝ) else 0) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ p : S × O, (ch.jointStep s w).w p *
                eventProb ok (marginalStep ch p.1 (resp p.2)) :=
              Finset.sum_congr rfl fun p _ => by
                rw [← eventProbEqSumMul, hLeaf (resp p.2) p.1]

/-- **Quantitative Overlap Wall (`stochasticOverlapDialogueWall`, P1 obstruction):**
Quantitative Le Cam / total-variation separation ceiling lifting
`Dao.Core.Communication.AdaptiveSerialSync.overlappingReportBlocksAdaptiveSync`. Given two initial state
distributions `μ₀, μ₁` and probe action `w : W` with report-marginal distance
`δ = tvDist (reportMargin ch w μ₀) (reportMargin ch w μ₁)`:
1. For any report-driven response kernel `resp : FinKernel O Z` and target predicate `ok : Z → Prop`,
   `|eventProb ok (pushKernel resp (reportMargin ch w μ₀)) - eventProb ok (pushKernel resp (reportMargin ch w μ₁))| ≤ δ`
   (collapsing strictly to `0` at `δ = 0`).
2. For any single-step interactive `DialogueTree` response `tree := .send w (fun o => .send (resp o) (fun _ => .leaf))`:
   - whenever the second-step target probability `eventProb ok (marginalStep ch s' a)` depends only
     on the chosen action `a`, `|eventProb ok (evalDialogueDist ch tree μ₀) - eventProb ok (evalDialogueDist ch tree μ₁)| ≤ δ`
     (collapsing to `0` at `δ = 0`);
   - whenever `μ₀, μ₁` lead into incompatible post-probe regimes `Reg₀, Reg₁` where no single
     action `a` can satisfy both (`eventProb ok (marginalStep ch s₀ a) + eventProb ok (marginalStep ch s₁ a) ≤ 1`),
     the average terminal target probability satisfies
     `(1 / 2) * (eventProb ok (evalDialogueDist ch tree μ₀) + eventProb ok (evalDialogueDist ch tree μ₁)) ≤ (1 + δ) / 2`
     (collapsing to `≤ 1 / 2` at `δ = 0`). -/
@[pillar P1 obstruction]
theorem stochasticOverlapDialogueWall {S W O Z : Type*}
    [Fintype S] [Fintype O] [Fintype Z]
    (ch : StochPeerChannel S W O) (w : W) (μ₀ μ₁ : FinDist S) :
    (∀ (resp : FinKernel O Z) (ok : Z → Prop),
      |eventProb ok (pushKernel resp (reportMargin ch w μ₀)) -
          eventProb ok (pushKernel resp (reportMargin ch w μ₁))| ≤
        tvDist (reportMargin ch w μ₀) (reportMargin ch w μ₁)) ∧
    (tvDist (reportMargin ch w μ₀) (reportMargin ch w μ₁) = 0 →
      ∀ (resp : FinKernel O Z) (ok : Z → Prop),
        eventProb ok (pushKernel resp (reportMargin ch w μ₀)) =
          eventProb ok (pushKernel resp (reportMargin ch w μ₁))) ∧
    (∀ (resp : O → W) (ok : S → Prop) (g : W → ℝ),
      (∀ s' a, eventProb ok (marginalStep ch s' a) = g a) →
      |eventProb ok
            (evalDialogueDist ch (.send w (fun o => .send (resp o) (fun _ => .leaf))) μ₀) -
          eventProb ok
            (evalDialogueDist ch (.send w (fun o => .send (resp o) (fun _ => .leaf))) μ₁)| ≤
        tvDist (reportMargin ch w μ₀) (reportMargin ch w μ₁)) ∧
    (∀ (resp : O → W) (ok Reg₀ Reg₁ : S → Prop),
      (∀ s s' o, 0 < μ₀.w s → 0 < (ch.jointStep s w).w (s', o) → Reg₀ s') →
      (∀ s s' o, 0 < μ₁.w s → 0 < (ch.jointStep s w).w (s', o) → Reg₁ s') →
      (∀ s₀ s₁ a, Reg₀ s₀ → Reg₁ s₁ →
        eventProb ok (marginalStep ch s₀ a) + eventProb ok (marginalStep ch s₁ a) ≤ 1) →
      (1 / 2 : ℝ) *
        (eventProb ok
            (evalDialogueDist ch (.send w (fun o => .send (resp o) (fun _ => .leaf))) μ₀) +
          eventProb ok
            (evalDialogueDist ch (.send w (fun o => .send (resp o) (fun _ => .leaf))) μ₁)) ≤
        (1 + tvDist (reportMargin ch w μ₀) (reportMargin ch w μ₁)) / 2) := by
  have hReportSep : ∀ (resp : FinKernel O Z) (ok : Z → Prop),
      |eventProb ok (pushKernel resp (reportMargin ch w μ₀)) -
          eventProb ok (pushKernel resp (reportMargin ch w μ₁))| ≤
        tvDist (reportMargin ch w μ₀) (reportMargin ch w μ₁) := by
    intro resp ok
    rw [eventProbEqSumMul, eventProbEqSumMul]
    have h1 := absExpectSubLeTvDist (pushKernel resp (reportMargin ch w μ₀))
      (pushKernel resp (reportMargin ch w μ₁)) (fun z => if ok z then (1 : ℝ) else 0)
      (fun z => by dsimp only; split_ifs <;> norm_num)
    exact h1.trans (tvDistDpi resp (reportMargin ch w μ₀) (reportMargin ch w μ₁))
  refine ⟨hReportSep, ?_, ?_, ?_⟩
  · intro hZero resp ok
    have hLe := hReportSep resp ok
    rw [hZero] at hLe
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hLe)
  · intro resp ok g hg
    have hEval : ∀ μ : FinDist S,
        eventProb ok
            (evalDialogueDist ch (.send w (fun o => .send (resp o) (fun _ => .leaf))) μ) =
          ∑ o : O, (reportMargin ch w μ).w o * g (resp o) := by
      intro μ
      rw [eventProbEvalTwoStep]
      calc ∑ s : S, μ.w s * ∑ p : S × O, (ch.jointStep s w).w p *
              eventProb ok (marginalStep ch p.1 (resp p.2))
          = ∑ s : S, μ.w s * ∑ p : S × O, (ch.jointStep s w).w p * g (resp p.2) :=
            Finset.sum_congr rfl fun s _ => by
              congr 1
              exact Finset.sum_congr rfl fun p _ => by rw [hg p.1 (resp p.2)]
        _ = ∑ s : S, μ.w s * ∑ o : O, (reportKernel ch w s).w o * g (resp o) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            congr 1
            dsimp only [reportKernel]
            rw [sumPushMapMul Prod.snd (ch.jointStep s w) (fun o => g (resp o))]
        _ = ∑ o : O, (reportMargin ch w μ).w o * g (resp o) := by
            dsimp only [reportMargin, pushKernel]
            calc ∑ s : S, μ.w s * ∑ o : O, (reportKernel ch w s).w o * g (resp o)
                = ∑ s : S, ∑ o : O, μ.w s * ((reportKernel ch w s).w o * g (resp o)) :=
                  Finset.sum_congr rfl fun s _ => Finset.mul_sum _ _ _
              _ = ∑ o : O, ∑ s : S, (μ.w s * (reportKernel ch w s).w o) * g (resp o) := by
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun s _ => by ring
              _ = ∑ o : O, (∑ s : S, μ.w s * (reportKernel ch w s).w o) * g (resp o) :=
                  Finset.sum_congr rfl fun o _ => (Finset.sum_mul _ _ _).symm
    have hgBnd : ∀ o : O, 0 ≤ g (resp o) ∧ g (resp o) ≤ 1 := by
      intro o
      have hSub : ∃ s : S, 0 < μ₀.w s := by
        by_contra hAll
        push Not at hAll
        have hZero : ∑ s : S, μ₀.w s = 0 :=
          Finset.sum_eq_zero fun s _ => le_antisymm (hAll s) (μ₀.nonneg s)
        linarith [μ₀.sumEqOne]
      obtain ⟨s, _⟩ := hSub
      rw [← hg s (resp o)]
      exact eventProbMemIcc ok (marginalStep ch s (resp o))
    rw [hEval μ₀, hEval μ₁]
    exact absExpectSubLeTvDist (reportMargin ch w μ₀) (reportMargin ch w μ₁)
      (fun o => g (resp o)) hgBnd
  · intro resp ok Reg₀ Reg₁ hReg₀ hReg₁ hIncompat
    have hNonemptyReg₀ : ∃ s₀ : S, Reg₀ s₀ := by
      have hs : ∃ s : S, 0 < μ₀.w s := by
        by_contra hAll
        push Not at hAll
        have hZero : ∑ s : S, μ₀.w s = 0 :=
          Finset.sum_eq_zero fun s _ => le_antisymm (hAll s) (μ₀.nonneg s)
        linarith [μ₀.sumEqOne]
      obtain ⟨s, hsPos⟩ := hs
      have hp : ∃ p : S × O, 0 < (ch.jointStep s w).w p := by
        by_contra hAll
        push Not at hAll
        have hZero : ∑ p : S × O, (ch.jointStep s w).w p = 0 :=
          Finset.sum_eq_zero fun p _ => le_antisymm (hAll p) ((ch.jointStep s w).nonneg p)
        linarith [(ch.jointStep s w).sumEqOne]
      obtain ⟨⟨s', o⟩, hpPos⟩ := hp
      exact ⟨s', hReg₀ s s' o hsPos hpPos⟩
    let S₀ : Finset S := Finset.univ.filter Reg₀
    have hS₀ : S₀.Nonempty :=
      ⟨hNonemptyReg₀.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNonemptyReg₀.choose_spec⟩⟩
    let g₀ : W → ℝ := fun a => S₀.sup' hS₀ (fun s₀ => eventProb ok (marginalStep ch s₀ a))
    have hg₀Bnd : ∀ a, 0 ≤ g₀ a ∧ g₀ a ≤ 1 := by
      intro a
      constructor
      · obtain ⟨s₀, hs₀⟩ := hS₀
        exact (eventProbMemIcc ok (marginalStep ch s₀ a)).1.trans
          (Finset.le_sup' (fun s => eventProb ok (marginalStep ch s a)) hs₀)
      · exact Finset.sup'_le hS₀ _ fun s₀ _ => (eventProbMemIcc ok (marginalStep ch s₀ a)).2
    have hg₀Upper : ∀ s₀, Reg₀ s₀ → ∀ a, eventProb ok (marginalStep ch s₀ a) ≤ g₀ a := by
      intro s₀ hs₀ a
      exact Finset.le_sup' (fun s => eventProb ok (marginalStep ch s a))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ s₀, hs₀⟩)
    have hg₁Upper : ∀ s₁, Reg₁ s₁ → ∀ a, eventProb ok (marginalStep ch s₁ a) ≤ 1 - g₀ a := by
      intro s₁ hs₁ a
      have hSup : g₀ a ≤ 1 - eventProb ok (marginalStep ch s₁ a) := by
        refine Finset.sup'_le hS₀ _ fun s₀ hs₀ => ?_
        have hs₀' : Reg₀ s₀ := (Finset.mem_filter.mp hs₀).2
        linarith [hIncompat s₀ s₁ a hs₀' hs₁]
      linarith
    have hBound₀ :
        eventProb ok
            (evalDialogueDist ch (.send w (fun o => .send (resp o) (fun _ => .leaf))) μ₀) ≤
          ∑ o : O, (reportMargin ch w μ₀).w o * g₀ (resp o) := by
      rw [eventProbEvalTwoStep]
      calc ∑ s : S, μ₀.w s * ∑ p : S × O, (ch.jointStep s w).w p *
              eventProb ok (marginalStep ch p.1 (resp p.2))
          ≤ ∑ s : S, μ₀.w s * ∑ p : S × O, (ch.jointStep s w).w p * g₀ (resp p.2) := by
            refine Finset.sum_le_sum fun s _ => ?_
            by_cases hs : 0 < μ₀.w s
            · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ⟨s', o⟩ _ => ?_) (μ₀.nonneg s)
              by_cases hp : 0 < (ch.jointStep s w).w (s', o)
              · exact mul_le_mul_of_nonneg_left (hg₀Upper s' (hReg₀ s s' o hs hp) (resp o))
                  ((ch.jointStep s w).nonneg (s', o))
              · have hp0 : (ch.jointStep s w).w (s', o) = 0 :=
                  le_antisymm (not_lt.mp hp) ((ch.jointStep s w).nonneg (s', o))
                rw [hp0, zero_mul, zero_mul]
            · have hs0 : μ₀.w s = 0 := le_antisymm (not_lt.mp hs) (μ₀.nonneg s)
              rw [hs0, zero_mul, zero_mul]
        _ = ∑ o : O, (reportMargin ch w μ₀).w o * g₀ (resp o) := by
            calc ∑ s : S, μ₀.w s * ∑ p : S × O, (ch.jointStep s w).w p * g₀ (resp p.2)
                = ∑ s : S, μ₀.w s * ∑ o : O, (reportKernel ch w s).w o * g₀ (resp o) := by
                  refine Finset.sum_congr rfl fun s _ => ?_
                  congr 1
                  dsimp only [reportKernel]
                  exact (sumPushMapMul Prod.snd (ch.jointStep s w) (fun o => g₀ (resp o))).symm
              _ = ∑ o : O, (reportMargin ch w μ₀).w o * g₀ (resp o) := by
                  dsimp only [reportMargin, pushKernel]
                  calc ∑ s : S, μ₀.w s * ∑ o : O, (reportKernel ch w s).w o * g₀ (resp o)
                      = ∑ s : S, ∑ o : O, μ₀.w s * ((reportKernel ch w s).w o * g₀ (resp o)) :=
                        Finset.sum_congr rfl fun s _ => Finset.mul_sum _ _ _
                    _ = ∑ o : O, ∑ s : S, (μ₀.w s * (reportKernel ch w s).w o) * g₀ (resp o) := by
                        rw [Finset.sum_comm]
                        exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun s _ => by ring
                    _ = ∑ o : O, (∑ s : S, μ₀.w s * (reportKernel ch w s).w o) * g₀ (resp o) :=
                        Finset.sum_congr rfl fun o _ => (Finset.sum_mul _ _ _).symm
    have hBound₁ :
        eventProb ok
            (evalDialogueDist ch (.send w (fun o => .send (resp o) (fun _ => .leaf))) μ₁) ≤
          ∑ o : O, (reportMargin ch w μ₁).w o * (1 - g₀ (resp o)) := by
      rw [eventProbEvalTwoStep]
      calc ∑ s : S, μ₁.w s * ∑ p : S × O, (ch.jointStep s w).w p *
              eventProb ok (marginalStep ch p.1 (resp p.2))
          ≤ ∑ s : S, μ₁.w s * ∑ p : S × O, (ch.jointStep s w).w p * (1 - g₀ (resp p.2)) := by
            refine Finset.sum_le_sum fun s _ => ?_
            by_cases hs : 0 < μ₁.w s
            · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ⟨s', o⟩ _ => ?_) (μ₁.nonneg s)
              by_cases hp : 0 < (ch.jointStep s w).w (s', o)
              · exact mul_le_mul_of_nonneg_left (hg₁Upper s' (hReg₁ s s' o hs hp) (resp o))
                  ((ch.jointStep s w).nonneg (s', o))
              · have hp0 : (ch.jointStep s w).w (s', o) = 0 :=
                  le_antisymm (not_lt.mp hp) ((ch.jointStep s w).nonneg (s', o))
                rw [hp0, zero_mul, zero_mul]
            · have hs0 : μ₁.w s = 0 := le_antisymm (not_lt.mp hs) (μ₁.nonneg s)
              rw [hs0, zero_mul, zero_mul]
        _ = ∑ o : O, (reportMargin ch w μ₁).w o * (1 - g₀ (resp o)) := by
            calc ∑ s : S, μ₁.w s * ∑ p : S × O, (ch.jointStep s w).w p * (1 - g₀ (resp p.2))
                = ∑ s : S, μ₁.w s * ∑ o : O, (reportKernel ch w s).w o * (1 - g₀ (resp o)) := by
                  refine Finset.sum_congr rfl fun s _ => ?_
                  congr 1
                  dsimp only [reportKernel]
                  exact (sumPushMapMul Prod.snd (ch.jointStep s w)
                    (fun o => 1 - g₀ (resp o))).symm
              _ = ∑ o : O, (reportMargin ch w μ₁).w o * (1 - g₀ (resp o)) := by
                  dsimp only [reportMargin, pushKernel]
                  calc ∑ s : S, μ₁.w s * ∑ o : O, (reportKernel ch w s).w o * (1 - g₀ (resp o))
                      = ∑ s : S, ∑ o : O,
                          μ₁.w s * ((reportKernel ch w s).w o * (1 - g₀ (resp o))) :=
                        Finset.sum_congr rfl fun s _ => Finset.mul_sum _ _ _
                    _ = ∑ o : O, ∑ s : S,
                          (μ₁.w s * (reportKernel ch w s).w o) * (1 - g₀ (resp o)) := by
                        rw [Finset.sum_comm]
                        exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun s _ => by ring
                    _ = ∑ o : O, (∑ s : S, μ₁.w s * (reportKernel ch w s).w o) *
                          (1 - g₀ (resp o)) :=
                        Finset.sum_congr rfl fun o _ => (Finset.sum_mul _ _ _).symm
    have hDiff := absExpectSubLeTvDist (reportMargin ch w μ₀) (reportMargin ch w μ₁)
      (fun o => g₀ (resp o)) (fun o => hg₀Bnd (resp o))
    have hDiffLe := (le_abs_self _).trans hDiff
    have hSum₁ : ∑ o : O, (reportMargin ch w μ₁).w o * (1 - g₀ (resp o)) =
        1 - ∑ o : O, (reportMargin ch w μ₁).w o * g₀ (resp o) := by
      calc ∑ o : O, (reportMargin ch w μ₁).w o * (1 - g₀ (resp o))
          = ∑ o : O, ((reportMargin ch w μ₁).w o - (reportMargin ch w μ₁).w o * g₀ (resp o)) :=
            Finset.sum_congr rfl fun o _ => by ring
        _ = (∑ o : O, (reportMargin ch w μ₁).w o) -
              ∑ o : O, (reportMargin ch w μ₁).w o * g₀ (resp o) := by
            rw [Finset.sum_sub_distrib]
        _ = 1 - ∑ o : O, (reportMargin ch w μ₁).w o * g₀ (resp o) := by
            rw [(reportMargin ch w μ₁).sumEqOne]
    linarith [hBound₀, hBound₁, hDiffLe, hSum₁]

end OverlapWall

/-! ## 5. Concrete Stochastic XOR Witness: Adaptive Strictly Beats Fixed Broadcast -/

section StochXorWitness

/-- Deterministic XOR state update lifted to Dirac distributions on `Bool × Bool`. -/
noncomputable def stochXorStep : (Bool × Bool) → XorAct → FinDist (Bool × Bool) :=
  fun s w => diracDist (xorStep s w)

/-- Noisy 1-bit probe report flipping the hidden regime bit `s.1` with probability `η`. -/
noncomputable def stochXorReport (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) :
    (Bool × Bool) → XorAct → (Bool × Bool) → FinDist Bool
  | s, .probe, _ =>
    { w := fun o => if o = s.1 then 1 - η else η
      nonneg := fun o => by split_ifs <;> linarith
      sumEqOne := by
        cases s.1 <;> simp }
  | _, .writeFalse, _ => diracDist false
  | _, .writeTrue, _ => diracDist false

/-- Concrete two-regime stochastic XOR peer channel with report flip probability `η ∈ [0, 1/2]`. -/
noncomputable def stochXorPeer (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) :
    StochPeerChannel (Bool × Bool) XorAct Bool :=
  StochPeerChannel.ofFactored stochXorStep (stochXorReport η h0 h1)

private theorem xorStepPreservesUniformMarginals (μ : FinDist (Bool × Bool))
    (hReg : pushMap Prod.fst μ = fairBool) (hBit : pushMap Prod.snd μ = fairBool)
    (w : XorAct) :
    pushMap Prod.fst (pushKernel (fun s => stochXorStep s w) μ) = fairBool ∧
    pushMap Prod.snd (pushKernel (fun s => stochXorStep s w) μ) = fairBool := by
  have hPush : pushKernel (fun s => stochXorStep s w) μ = pushMap (fun s => xorStep s w) μ :=
    (pushMapEqPushKernelDirac (fun s => xorStep s w) μ).symm
  rw [hPush]
  have hRegStep : ∀ s, (xorStep s w).1 = s.1 := by
    intro s
    cases w <;> rfl
  have hFst : pushMap Prod.fst (pushMap (fun s => xorStep s w) μ) = fairBool := by
    rw [← pushMapComp]
    have hEq : (Prod.fst ∘ fun s => xorStep s w) = Prod.fst := funext hRegStep
    rw [hEq, hReg]
  refine ⟨hFst, ?_⟩
  cases w with
  | probe =>
    have hId : (fun s => xorStep s .probe) = id := funext fun _ => rfl
    rw [hId, pushMapId, hBit]
  | writeFalse =>
    rw [← pushMapComp]
    have hEq : (Prod.snd ∘ fun s : Bool × Bool => xorStep s .writeFalse) = Prod.fst := by
      funext ⟨r, b⟩
      cases r <;> rfl
    rw [hEq, hReg]
  | writeTrue =>
    rw [← pushMapComp]
    have hEq : (Prod.snd ∘ fun s : Bool × Bool => xorStep s .writeTrue) = fun s => !s.1 := by
      funext ⟨r, b⟩
      cases r <;> rfl
    have hComp : pushMap (fun s : Bool × Bool => !s.1) μ =
        pushMap (fun b : Bool => !b) (pushMap Prod.fst μ) :=
      pushMapComp (fun b : Bool => !b) Prod.fst μ
    rw [hEq, hComp, hReg]
    refine FinDist.ext fun b => ?_
    cases b <;> norm_num [pushMap, fairBool, Fintype.sum_bool]

private theorem rolloutXorUniformMarginals (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) :
    ∀ (ws : List XorAct) (μ : FinDist (Bool × Bool)),
      pushMap Prod.fst μ = fairBool → pushMap Prod.snd μ = fairBool →
      pushMap Prod.snd (rolloutActionSeq (marginalStep (stochXorPeer η h0 h1)) ws μ) = fairBool
  | [], μ, _, hBit => hBit
  | w :: ws, μ, hReg, hBit => by
    have hMarg : marginalStep (stochXorPeer η h0 h1) = stochXorStep :=
      marginalStepOfFactored stochXorStep (stochXorReport η h0 h1)
    have hStep := xorStepPreservesUniformMarginals μ hReg hBit w
    dsimp only [rolloutActionSeq]
    have hRes := rolloutXorUniformMarginals η h0 h1 ws (pushKernel (fun s => stochXorStep s w) μ)
      hStep.1 hStep.2
    simpa [hMarg] using hRes

/-- **Stochastic Adaptive vs. Fixed Broadcast Separation (`probAdaptiveBeatsBroadcastWitness`):**
On `stochXorPeer η h0 h1` (`0 ≤ η ∧ η ≤ 1 / 2`) from the uniform prior `uniformPairBool`:
1. `xorAdaptiveTree` has depth `≤ 2` (`WithinDepth 2 xorAdaptiveTree`);
2. Every fixed broadcast sequence `ws : List XorAct` (and in particular every single fixed action
   `w : XorAct`) yields terminal target probability `(s.2 = true)` equal to `1 / 2`;
3. `xorAdaptiveTree` yields terminal target probability `1 - η`;
4. The probe report marginals for regime `false` (`prodDist (diracDist false) fairBool`) and
   regime `true` (`prodDist (diracDist true) fairBool`) stand at total-variation distance
   `1 - 2 * η`;
5. Whenever `η < 1 / 2`, adaptive execution strictly beats `1 / 2` (`1 / 2 < 1 - η`), whereas at
   `η = 1 / 2` the report TV vanishes (`= 0`) and adaptive performance collapses to `1 / 2`. -/
theorem probAdaptiveBeatsBroadcastWitness (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) :
    let ch := stochXorPeer η h0 h1
    let μ₀ : FinDist (Bool × Bool) := prodDist (diracDist false) fairBool
    let μ₁ : FinDist (Bool × Bool) := prodDist (diracDist true) fairBool
    WithinDepth 2 xorAdaptiveTree ∧
    (∀ ws : List XorAct,
      eventProb (fun s => s.2 = true) (evalDialogueDist ch (broadcastTree ws) uniformPairBool) =
        1 / 2) ∧
    (∀ w : XorAct,
      eventProb (fun s => s.2 = true) (evalDialogueDist ch (broadcastTree [w]) uniformPairBool) =
        1 / 2) ∧
    eventProb (fun s => s.2 = true) (evalDialogueDist ch xorAdaptiveTree uniformPairBool) =
      1 - η ∧
    tvDist (reportMargin ch .probe μ₀) (reportMargin ch .probe μ₁) = 1 - 2 * η ∧
    (η < 1 / 2 →
      (1 / 2 : ℝ) <
        eventProb (fun s => s.2 = true)
          (evalDialogueDist ch xorAdaptiveTree uniformPairBool)) ∧
    (η = 1 / 2 →
      eventProb (fun s => s.2 = true) (evalDialogueDist ch xorAdaptiveTree uniformPairBool) =
        1 / 2 ∧
      tvDist (reportMargin ch .probe μ₀) (reportMargin ch .probe μ₁) = 0) := by
  intro ch μ₀ μ₁
  have hDepth : WithinDepth 2 xorAdaptiveTree := fun o => by cases o <;> exact fun _ => trivial
  have hUnifReg : pushMap Prod.fst uniformPairBool = fairBool := by
    refine FinDist.ext fun b => ?_
    cases b <;> norm_num [pushMap, uniformPairBool, fairBool, Fintype.sum_prod_type]
  have hUnifBit : pushMap Prod.snd uniformPairBool = fairBool := by
    refine FinDist.ext fun b => ?_
    cases b <;> norm_num [pushMap, uniformPairBool, fairBool, Fintype.sum_prod_type]
  have hBroadcast : ∀ ws : List XorAct,
      eventProb (fun s => s.2 = true) (evalDialogueDist ch (broadcastTree ws) uniformPairBool) =
        1 / 2 := by
    intro ws
    rw [evalBroadcastTreeEqRollout ch ws uniformPairBool]
    have hSnd := rolloutXorUniformMarginals η h0 h1 ws uniformPairBool hUnifReg hUnifBit
    have hEv : ∀ d : FinDist (Bool × Bool),
        eventProb (fun s => s.2 = true) d = (pushMap Prod.snd d).w true := fun _ => rfl
    rw [hEv, hSnd]
    norm_num [fairBool]
  have hAdaptive :
      eventProb (fun s => s.2 = true) (evalDialogueDist ch xorAdaptiveTree uniformPairBool) =
        1 - η := by
    have hEv : eventProb (fun s => s.2 = true)
        (evalDialogueDist ch xorAdaptiveTree uniformPairBool) =
        ∑ s : Bool × Bool, uniformPairBool.w s * ∑ p : (Bool × Bool) × Bool,
          (ch.jointStep s .probe).w p *
            eventProb (fun t => t.2 = true)
              (marginalStep ch p.1 (if p.2 then .writeFalse else .writeTrue)) := by
      simpa [xorAdaptiveTree] using
        eventProbEvalTwoStep ch .probe (fun o => if o then .writeFalse else .writeTrue)
          (fun s => s.2 = true) uniformPairBool
    rw [hEv]
    have hMarg : marginalStep ch = stochXorStep :=
      marginalStepOfFactored stochXorStep (stochXorReport η h0 h1)
    rw [hMarg]
    simp only [ch, stochXorPeer, StochPeerChannel.ofFactored, stochXorStep, stochXorReport,
      xorStep, eventProb, diracDist, uniformPairBool, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num
    ring
  have hReportTv : tvDist (reportMargin ch .probe μ₀) (reportMargin ch .probe μ₁) = 1 - 2 * η := by
    have hW₀ : ∀ o : Bool, (reportMargin ch .probe μ₀).w o = if o = false then 1 - η else η := by
      intro o
      dsimp only [ch, stochXorPeer, μ₀]
      rw [reportMarginOfFactoredWeight]
      cases o <;>
        norm_num [stochXorStep, stochXorReport, xorStep, prodDist, diracDist, fairBool,
          Fintype.sum_prod_type, Fintype.sum_bool] <;> ring
    have hW₁ : ∀ o : Bool, (reportMargin ch .probe μ₁).w o = if o = true then 1 - η else η := by
      intro o
      dsimp only [ch, stochXorPeer, μ₁]
      rw [reportMarginOfFactoredWeight]
      cases o <;>
        norm_num [stochXorStep, stochXorReport, xorStep, prodDist, diracDist, fairBool,
          Fintype.sum_prod_type, Fintype.sum_bool] <;> ring
    unfold tvDist
    rw [Fintype.sum_bool, hW₀ true, hW₀ false, hW₁ true, hW₁ false]
    simp only [Bool.true_eq_false, ↓reduceIte, Bool.false_eq_true]
    have hAbs1 : |η - (1 - η)| = 1 - 2 * η := by
      rw [show η - (1 - η) = -(1 - 2 * η) by ring, abs_neg, abs_of_nonneg (by linarith)]
    have hAbs2 : |1 - η - η| = 1 - 2 * η := by
      rw [show 1 - η - η = 1 - 2 * η by ring, abs_of_nonneg (by linarith)]
    rw [hAbs1, hAbs2]
    ring
  refine ⟨hDepth, hBroadcast, fun w => hBroadcast [w], hAdaptive, hReportTv, ?_, ?_⟩
  · intro hLt
    rw [hAdaptive]
    linarith
  · intro hEq
    rw [hAdaptive, hReportTv, hEq]
    constructor <;> norm_num

end StochXorWitness

/-! ## 6. Computable `F5` Rational Simplex Channel Checker Bridge -/

section RatStochChannelBridge

/-- Exact-rational finite stochastic peer channel (`F5` zero-floating-point carrier). -/
structure RatStochPeerChannel (S W O : Type*) [Fintype S] [Fintype O] where
  jointStep : S → W → RatFinDist (S × O)

/-- Factored constructor for `RatStochPeerChannel` from rational transition and report kernels. -/
def RatStochPeerChannel.ofFactored {S W O : Type*} [Fintype S] [Fintype O]
    (step : S → W → RatFinDist S) (report : S → W → S → RatFinDist O) :
    RatStochPeerChannel S W O where
  jointStep s w :=
    { w := fun so => (step s w).w so.1 * (report s w so.1).w so.2
      nonneg := fun so =>
        mul_nonneg ((step s w).nonneg so.1) ((report s w so.1).nonneg so.2)
      sumEqOne := by
        rw [Fintype.sum_prod_type]
        calc ∑ s' : S, ∑ o : O, (step s w).w s' * (report s w s').w o
            = ∑ s' : S, (step s w).w s' * ∑ o : O, (report s w s').w o :=
              Finset.sum_congr rfl fun s' _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ s' : S, (step s w).w s' :=
              Finset.sum_congr rfl fun s' _ => by rw [(report s w s').sumEqOne, mul_one]
          _ = 1 := (step s w).sumEqOne }

/-- Embed a rational `RatStochPeerChannel` into a real `StochPeerChannel`. -/
noncomputable def ratToRealStochChannel {S W O : Type*} [Fintype S] [Fintype O]
    (ch : RatStochPeerChannel S W O) : StochPeerChannel S W O where
  jointStep s w := ratToRealDist (ch.jointStep s w)

/-- Rational marginal state transition kernel `S → W → RatFinDist S`. -/
def ratMarginalStep {S W O : Type*} [Fintype S] [Fintype O] [DecidableEq S]
    (ch : RatStochPeerChannel S W O) : S → W → RatFinDist S :=
  fun s w => ratPushMap Prod.fst (ch.jointStep s w)

/-- Rational marginal step embeds strictly to real `marginalStep`. -/
theorem ratMarginalStepSound {S W O : Type*} [Fintype S] [Fintype O] [DecidableEq S]
    (ch : RatStochPeerChannel S W O) (s : S) (w : W) :
    ratToRealDist (ratMarginalStep ch s w) = marginalStep (ratToRealStochChannel ch) s w :=
  ratPushMapSound Prod.fst (ch.jointStep s w)

/-- Computable `F5` simplex checker for rational `ε`-approximate stochastic peer channels. -/
def checkRatEpsStochChannel {S Q W O : Type*}
    [Fintype S] [Fintype Q] [Fintype W] [Fintype O] [DecidableEq Q] [DecidableEq O]
    (q : S → Q) (chMicro : RatStochPeerChannel S W O) (chMacro : RatStochPeerChannel Q W O)
    (eps : ℚ) : Bool :=
  decide (0 ≤ eps ∧ ∀ s : S, ∀ w : W,
    ratTvDist (ratPushMap (Prod.map q id) (chMicro.jointStep s w))
      (chMacro.jointStep (q s) w) ≤ eps)

/-- **`F5` Stochastic Channel Checker Soundness (`ratStochChannelCheckSound`, P3 construction):**
when `checkRatEpsStochChannel q chMicro chMacro eps` returns `true`:
1. The embedded real channels satisfy `IsEpsApproxStochChannel` at `(eps : ℝ)`;
2. Their marginal step kernels satisfy `IsEpsApproxQuotient` at `(eps : ℝ)`;
3. Every depth-bounded dialogue `WithinDepth d tree` satisfies `epsQuotientDialogueTvBound` with
   bound `(d : ℝ) * (eps : ℝ)`;
4. Every open-loop rollout `rolloutActionSeq` along `marginalStep` satisfies the `(ws.length : ℝ) * (eps : ℝ)` bound;
5. At `eps = 0`, pushforward along `q` commutes strictly with `evalDialogueDist` for every
   `DialogueTree W O`. -/
@[pillar P3 construction]
theorem ratStochChannelCheckSound {S Q W O : Type*}
    [Fintype S] [Fintype Q] [Fintype W] [Fintype O] [DecidableEq Q] [DecidableEq O]
    (q : S → Q) (chMicro : RatStochPeerChannel S W O) (chMacro : RatStochPeerChannel Q W O)
    (eps : ℚ) (hOk : checkRatEpsStochChannel q chMicro chMacro eps = true) :
    IsEpsApproxStochChannel q (ratToRealStochChannel chMicro) (ratToRealStochChannel chMacro)
      (eps : ℝ) ∧
    IsEpsApproxQuotient q (marginalStep (ratToRealStochChannel chMicro))
      (marginalStep (ratToRealStochChannel chMacro)) (eps : ℝ) ∧
    (∀ {d : ℕ} {tree : DialogueTree W O}, WithinDepth d tree → ∀ (p₀ : RatFinDist S),
      tvDist (pushMap q (evalDialogueDist (ratToRealStochChannel chMicro) tree (ratToRealDist p₀)))
        (evalDialogueDist (ratToRealStochChannel chMacro) tree (pushMap q (ratToRealDist p₀))) ≤
        (d : ℝ) * (eps : ℝ)) ∧
    (∀ (ws : List W) (p₀ : RatFinDist S),
      tvDist
        (pushMap q
          (rolloutActionSeq (marginalStep (ratToRealStochChannel chMicro)) ws (ratToRealDist p₀)))
        (rolloutActionSeq (marginalStep (ratToRealStochChannel chMacro)) ws
          (pushMap q (ratToRealDist p₀))) ≤
        (ws.length : ℝ) * (eps : ℝ)) ∧
    (eps = 0 → ∀ (tree : DialogueTree W O) (p₀ : RatFinDist S),
      pushMap q (evalDialogueDist (ratToRealStochChannel chMicro) tree (ratToRealDist p₀)) =
        evalDialogueDist (ratToRealStochChannel chMacro) tree (pushMap q (ratToRealDist p₀))) := by
  unfold checkRatEpsStochChannel at hOk
  obtain ⟨hNonneg, hRat⟩ := decide_eq_true_iff.mp hOk
  have hEps : IsEpsApproxStochChannel q (ratToRealStochChannel chMicro)
      (ratToRealStochChannel chMacro) (eps : ℝ) := by
    refine ⟨Rat.cast_nonneg.mpr hNonneg, fun s w => ?_⟩
    dsimp only [ratToRealStochChannel]
    rw [← ratPushMapSound (Prod.map q id) (chMicro.jointStep s w), ← ratTvDistSound]
    exact Rat.cast_le.mpr (hRat s w)
  have hMarg := isEpsApproxStochChannelMarginal q _ _ hEps
  refine ⟨hEps, hMarg, ?_, ?_, ?_⟩
  · intro d tree hd p₀
    exact epsQuotientDialogueTvBound q _ _ hEps hd (ratToRealDist p₀)
  · intro ws p₀
    exact epsQuotientActionSeqTvBound q _ _ hMarg ws (ratToRealDist p₀)
  · intro hZero tree p₀
    subst hZero
    have hEpsZero : IsEpsApproxStochChannel q (ratToRealStochChannel chMicro)
        (ratToRealStochChannel chMacro) 0 := by
      simpa using hEps
    exact exactQuotientDialoguePreservesDist q _ _ hEpsZero tree (ratToRealDist p₀)

end RatStochChannelBridge

end Dao.Analysis.Quotients.ProbAdaptiveSync
