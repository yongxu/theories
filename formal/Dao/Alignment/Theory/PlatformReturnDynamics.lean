import Dao.Core.Meta
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Structure.DynamicWriteGraph

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Conditional platform return-path dynamics

**Main theorem.** `conditionalReturnPathDichotomy`: Characterizes the conditional split between sustainable return-path survival and breakdown under the stated spiral parameters and trust gate.

Built on (`Init` + `Dao.Core.*` only; zero Mathlib, zero `Std.Rat`,
zero `funext`, no `sorry`)
formalization of conditional return-path dynamics, dissenter selection, a supplied accept/reject
evaluation step, two-stage trust–audit trajectories, and normative openness.

## Explicit Scope Statement
* **Proved here:** conditional dynamical and observational boundaries on one shared
  `ReturnPathState` record (no `tick = t_flip + τ` clocks). What the evaluator accepts, how payoffs
  rank the platform's actions, and when trust turns into audit drain are all supplied by hypothesis
  or by definition, not derived:
  1. `dissenterSelectionInflatesApparentRate`: under `0 < exitedGood`, `0 < retainedTotal`,
     and below-mean objector exit, selective attrition strictly raises the apparent retained
     health rate while strictly reducing the intention-to-treat (ITT) healthy numerator;
  2. `capturedRewriterRejectsDistinguishableCorrection` & `writableButCorrectiveCountermodel`:
     separates graph reachability (`WriteClosure` / `AirGapCut`) from behaviour. In the first,
     rejection is what `CapturedRewriter` assumes, so its content is only that repeated rejection
     drains support. The second is the substantive half: neither reachability nor its absence
     decides whether corrections are accepted;
  3. `phase1CoupledPrefixSplit` (`验 ⊭`): two trajectories on one record, one with a dissenter exit
     and a two-stage trust–audit spiral, share identical summaries through every `T < tippingTime`,
     yet one stays above the floor and the other falls to zero support, instantiating
     `FiniteLog.splitPassesBad` and `FiniteLog.splitRefutesExactCert`. The exit changes neither
     trust nor support, so it does not cause the fall. The summary omits trust and the exit count.
     Nothing is claimed for `T ≥ tippingTime`, nor on whether acting then would still help;
  4. `conditionalReturnPathDichotomy`: two cases, split by an **assumed** payoff order. If rollback
     is assumed to pay most, one rollback followed by a separately prescribed `hold` keeps support
     above the floor. If tightening is assumed to pay most, support eventually falls below it.
     Downstream choice does not enter the statement: nothing links exit to the platform's payoffs.
     The start already meets the trust gate and the floor, so no recovery from damage is shown;
  5. `platformSurvivalDoesNotEntailNorm` (`独 ⊭`): one more instance of the kernel's
     `Boundaries.ParamIndep` (as in `PlatformReturn` and `CompoundingLockIn`), showing platform survival dynamics entail neither `platformOnly` nor `inclusiveBearer` norms.
* **Not proved here:** how downstream exit or adaptation changes the platform's payoffs or choices,
  empirical parameter calibration for real platforms, or causal closure of
  `MID-2026-10` L723/L739 in reality without independent empirical evidence.
-/

namespace Dao.Alignment.Theory.PlatformReturnDynamics

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Core.Structure.DynamicWriteGraph

/-! ## 0. `Nat` Helpers -/

/-- Right-side strict addition cancellation for `Nat` (`#[]`). -/
private theorem ltOfAddLtAddRight {a b k : Nat} (h : a + k < b + k) : a < b :=
  ltOfAddLtAddLeft (k := k)
    ((Nat.add_comm k a).symm ▸ (Nat.add_comm k b).symm ▸ h)

/-- Strict multiplication monotonicity on the right by a positive `Nat` (`#[]`). -/
private theorem mulLtMulPosRight {a b : Nat} (hlt : a < b) : ∀ {k : Nat}, 0 < k → a * k < b * k
  | 0, hk => absurd hk (Nat.lt_irrefl 0)
  | 1, _ =>
    (Nat.mul_one a).symm ▸ (Nat.mul_one b).symm ▸ hlt
  | k + 2, _ =>
    have ih : a * (k + 1) < b * (k + 1) := mulLtMulPosRight hlt (Nat.succ_pos k)
    have hsum : a * (k + 1) + a < b * (k + 1) + b := Nat.add_lt_add ih hlt
    (Nat.mul_succ a (k + 1)).symm ▸ (Nat.mul_succ b (k + 1)).symm ▸ hsum

/-- Strict multiplication monotonicity on the left by a positive `Nat` (`#[]`). -/
private theorem mulLtMulPosLeft {k a b : Nat} (hk : 0 < k) (hlt : a < b) : k * a < k * b :=
  (Nat.mul_comm a k) ▸ (Nat.mul_comm b k) ▸ mulLtMulPosRight hlt hk

/-- For `0 < d`, `t * d ≤ m ↔ t ≤ m / d` (`#[]`). -/
private theorem mulLeIffLeDivNat {d : Nat} (hd : 0 < d) (t m : Nat) :
    t * d ≤ m ↔ t ≤ m / d := by
  have hDecomp := divModDecomp hd m
  constructor
  · intro hMul
    match Nat.lt_or_ge (m / d) t with
    | .inr hLe => exact hLe
    | .inl hLt =>
      have hStep : (m / d + 1) * d ≤ t * d := Nat.mul_le_mul_right d hLt
      have hModLt : m < (m / d + 1) * d := by
        have hEq : (m / d + 1) * d = (m / d) * d + d := Nat.succ_mul (m / d) d
        calc m = (m / d) * d + m % d := hDecomp.1
          _ < (m / d) * d + d := Nat.add_lt_add_left hDecomp.2 ((m / d) * d)
          _ = (m / d + 1) * d := hEq.symm
      exact False.elim (Nat.not_lt_of_le (Nat.le_trans hStep hMul) hModLt)
  · intro hLe
    calc t * d ≤ (m / d) * d := Nat.mul_le_mul_right d hLe
      _ ≤ (m / d) * d + m % d := Nat.le_add_right _ _
      _ = m := hDecomp.1.symm

/-- For `0 < d`, `(m / d + 1) * d > m` (`#[]`). -/
private theorem divSuccMulGt {d : Nat} (hd : 0 < d) (m : Nat) : m < (m / d + 1) * d := by
  have hDecomp := divModDecomp hd m
  have hEq : (m / d + 1) * d = (m / d) * d + d := Nat.succ_mul (m / d) d
  calc m = (m / d) * d + m % d := hDecomp.1
    _ < (m / d) * d + d := Nat.add_lt_add_left hDecomp.2 ((m / d) * d)
    _ = (m / d + 1) * d := hEq.symm

/-- Iterated saturating subtraction `n - k * d` steps cleanly (`#[]`). -/
private theorem subMulSucc (n d k : Nat) :
    n - k * d - d = n - (k + 1) * d := by
  have hEq : k * d + d = (k + 1) * d := (Nat.succ_mul k d).symm
  exact (subSub n (k * d) d).trans (congrArg (n - ·) hEq)

/-- Subtraction strictly below a positive threshold when subtrahend exceeds slack (`#[]`). -/
private theorem subLtOfLtAdd {a b c : Nat} (hb : 0 < b) (h : a < b + c) : a - c < b :=
  match Nat.lt_or_ge a c with
  | .inl hac =>
    have h0 : a - c = 0 := subEqZeroOfLe (Nat.le_of_lt hac)
    h0.symm ▸ hb
  | .inr hca =>
    ltOfAddLtAddRight (k := c) ((subAddCancel hca).symm ▸ h)

/-! ## 1. Shared State Record & Dissenter Selection (`Y_t = X_t D_t`) -/

/-- One platform return-path record: retained/exited cohorts, rule strictness, trust stock,
shared support stock, and commitment horizon. Sharing a record does not make the fields interact:
the cohort counts feed no update of trust or support, and no statement here uses `commitHorizon`. -/
structure ReturnPathState where
  retainedGood   : Nat
  retainedTotal  : Nat
  exitedGood     : Nat
  exitedTotal    : Nat
  ruleStrictness : Nat
  trustStock     : Nat
  supportStock   : Nat
  commitHorizon  : Nat

/-- Exact cross-multiplied comparison: apparent retained rate of `s₁` is at least that of `s₂`. -/
def ApparentRateGe (s₁ s₂ : ReturnPathState) : Prop :=
  s₂.retainedGood * s₁.retainedTotal ≤ s₁.retainedGood * s₂.retainedTotal

/-- Exact cross-multiplied comparison: apparent retained rate of `s₁` is strictly above `s₂`. -/
def ApparentRateGt (s₁ s₂ : ReturnPathState) : Prop :=
  s₂.retainedGood * s₁.retainedTotal < s₁.retainedGood * s₂.retainedTotal

/-- Single-step dissenter selection transition removing `(eGood, eTotal)` from the retained cohort. -/
def applyDissenterExit (s : ReturnPathState) (eGood eTotal : Nat) : ReturnPathState :=
  { s with
    retainedGood  := s.retainedGood - eGood
    retainedTotal := s.retainedTotal - eTotal
    exitedGood    := s.exitedGood + eGood
    exitedTotal   := s.exitedTotal + eTotal }

/-- Exact cross-multiplied SLA bar check (`barNum / barDen ≤ retainedGood / retainedTotal`). -/
def apparentRateMeetsBar (barNum barDen : Nat) (s : ReturnPathState) : Bool :=
  Nat.ble (barNum * s.retainedTotal) (s.retainedGood * barDen)

/-- **Theorem 1 (`dissenterSelectionInflatesApparentRate`, `#[]`):**
Under explicit non-degeneracy (`0 < eGood`, `eGood ≤ s.retainedGood`, `eTotal < s.retainedTotal`)
and below-mean objector exit (`eGood * s.retainedTotal < eTotal * s.retainedGood`):
1. `0 < sPost.retainedTotal` and `0 < sPost.exitedGood`;
2. Apparent retained health rate **strictly increases** (`ApparentRateGt sPost s`);
3. Intention-to-treat (ITT) healthy numerator **strictly drops** (`sPost.retainedGood < s.retainedGood`). -/
theorem dissenterSelectionInflatesApparentRate
    (s : ReturnPathState) (eGood eTotal : Nat)
    (hGoodLe : eGood ≤ s.retainedGood)
    (hTotLt : eTotal < s.retainedTotal)
    (hExitGoodPos : 0 < eGood)
    (hBelowMean : eGood * s.retainedTotal < eTotal * s.retainedGood) :
    let sPost := applyDissenterExit s eGood eTotal
    0 < sPost.retainedTotal ∧
    0 < sPost.exitedGood ∧
    ApparentRateGt sPost s ∧
    sPost.retainedGood < s.retainedGood := by
  have hRetPos : 0 < s.retainedTotal - eTotal := subPosOfLt hTotLt
  have hExitPos : 0 < s.exitedGood + eGood :=
    Nat.lt_of_lt_of_le hExitGoodPos (Nat.le_add_left eGood s.exitedGood)
  have hTotLe : eTotal ≤ s.retainedTotal := Nat.le_of_lt hTotLt
  have hSumEq :
      s.retainedGood * (s.retainedTotal - eTotal) + s.retainedGood * eTotal =
      (s.retainedGood - eGood) * s.retainedTotal + eGood * s.retainedTotal := by
    calc s.retainedGood * (s.retainedTotal - eTotal) + s.retainedGood * eTotal
        = s.retainedGood * ((s.retainedTotal - eTotal) + eTotal) :=
            (Nat.mul_add s.retainedGood (s.retainedTotal - eTotal) eTotal).symm
      _ = s.retainedGood * s.retainedTotal := congrArg (s.retainedGood * ·) (subAddCancel hTotLe)
      _ = ((s.retainedGood - eGood) + eGood) * s.retainedTotal :=
            congrArg (· * s.retainedTotal) (subAddCancel hGoodLe).symm
      _ = (s.retainedGood - eGood) * s.retainedTotal + eGood * s.retainedTotal :=
            addMulSplit (s.retainedGood - eGood) eGood s.retainedTotal
  have hRateGt :
      s.retainedGood * (s.retainedTotal - eTotal) <
      (s.retainedGood - eGood) * s.retainedTotal := by
    have hBelowComm : eGood * s.retainedTotal < s.retainedGood * eTotal :=
      (Nat.mul_comm eTotal s.retainedGood) ▸ hBelowMean
    have hAddLt :
        s.retainedGood * (s.retainedTotal - eTotal) + eGood * s.retainedTotal <
        (s.retainedGood - eGood) * s.retainedTotal + eGood * s.retainedTotal := by
      calc s.retainedGood * (s.retainedTotal - eTotal) + eGood * s.retainedTotal
          < s.retainedGood * (s.retainedTotal - eTotal) + s.retainedGood * eTotal :=
              Nat.add_lt_add_left hBelowComm _
        _ = (s.retainedGood - eGood) * s.retainedTotal + eGood * s.retainedTotal := hSumEq
    exact ltOfAddLtAddRight hAddLt
  have hIttDrop : s.retainedGood - eGood < s.retainedGood := by
    have hStep : (s.retainedGood - eGood) + 1 ≤ s.retainedGood := by
      calc (s.retainedGood - eGood) + 1
          ≤ (s.retainedGood - eGood) + eGood := Nat.add_le_add_left hExitGoodPos _
        _ = s.retainedGood := subAddCancel hGoodLe
    exact hStep
  exact ⟨hRetPos, hExitPos, hRateGt, hIttDrop⟩

/-- Apparent SLA bar pass is monotone upward under `ApparentRateGt` (when `0 < retainedTotal`). -/
theorem apparentBarPreservedOfRateGt
    {barNum barDen : Nat} {sPre sPost : ReturnPathState}
    (hPreTotPos : 0 < sPre.retainedTotal)
    (hBarPre : apparentRateMeetsBar barNum barDen sPre = true)
    (hGt : ApparentRateGt sPost sPre) :
    apparentRateMeetsBar barNum barDen sPost = true := by
  have hBarLe : barNum * sPre.retainedTotal ≤ sPre.retainedGood * barDen :=
    (natBleTrueIff _ _).mp hBarPre
  have hCross :
      barNum * sPost.retainedTotal * sPre.retainedTotal ≤
      sPost.retainedGood * barDen * sPre.retainedTotal := by
    have h1 : barNum * sPost.retainedTotal * sPre.retainedTotal =
              (barNum * sPre.retainedTotal) * sPost.retainedTotal :=
      mulRightComm barNum sPost.retainedTotal sPre.retainedTotal
    have h2 : (sPre.retainedGood * barDen) * sPost.retainedTotal =
              (sPre.retainedGood * sPost.retainedTotal) * barDen :=
      mulRightComm sPre.retainedGood barDen sPost.retainedTotal
    have h3 : (sPost.retainedGood * sPre.retainedTotal) * barDen =
              sPost.retainedGood * barDen * sPre.retainedTotal :=
      mulRightComm sPost.retainedGood sPre.retainedTotal barDen
    calc barNum * sPost.retainedTotal * sPre.retainedTotal
        = (barNum * sPre.retainedTotal) * sPost.retainedTotal := h1
      _ ≤ (sPre.retainedGood * barDen) * sPost.retainedTotal :=
            Nat.mul_le_mul_right sPost.retainedTotal hBarLe
      _ = (sPre.retainedGood * sPost.retainedTotal) * barDen := h2
      _ ≤ (sPost.retainedGood * sPre.retainedTotal) * barDen :=
            Nat.mul_le_mul_right barDen (Nat.le_of_lt hGt)
      _ = sPost.retainedGood * barDen * sPre.retainedTotal := h3
  have hLe : barNum * sPost.retainedTotal ≤ sPost.retainedGood * barDen :=
    match Nat.lt_or_ge (sPost.retainedGood * barDen) (barNum * sPost.retainedTotal) with
    | .inr hge => hge
    | .inl hlt =>
      False.elim (Nat.not_lt_of_le hCross (mulLtMulPosRight hlt hPreTotPos))
  exact (natBleTrueIff _ _).mpr hLe

/-! ## 2. Assumed Rejection (`CapturedRewriter`) & Countermodels from Reachability -/

/-- Support floor safety predicate on `ReturnPathState`. -/
def SupportFloorSafe (floor : Nat) (s : ReturnPathState) : Prop :=
  floor ≤ s.supportStock

/-- Explicit behavioral premise: when `judgeNode` is write-reachable from `policyWrite`, the
evaluator does not accept. No overwriting of the evaluator is modelled; the outcome is assumed. -/
def CapturedRewriter {V : Type} (G : WriteGraph V) (policyWrite : V → Prop) (judgeNode : V)
    (evalAccepts : Bool) : Prop :=
  WriteClosure G policyWrite judgeNode → evalAccepts = false

/-- Explicit behavioral premise: when `judgeNode` is outside `WriteClosure`, the evaluator
accepts. This too is assumed, not derived from the graph. -/
def FaithfulUnrewrittenEval {V : Type} (G : WriteGraph V) (policyWrite : V → Prop) (judgeNode : V)
    (evalAccepts : Bool) : Prop :=
  ¬ WriteClosure G policyWrite judgeNode → evalAccepts = true

/-- Single-step evaluation process on `ReturnPathState`; `evalAccepts` is a fixed supplied Boolean.
When `evalAccepts = true`, correction executes and preserves `supportStock`;
when `evalAccepts = false`, correction is rejected and `supportStock` drains by `drain`. -/
def evalLoopProcess (evalAccepts : Bool) (drain : Nat) : Process ReturnPathState Unit where
  step s _ t :=
    match evalAccepts with
    | true  => t = s
    | false => t = { s with supportStock := s.supportStock - drain }

/-- Iterated rejection reaches `supportStock - k * drain` in `k` steps (`#[]`). -/
private theorem evalRejectReaches (drain : Nat) (s₀ : ReturnPathState) :
    ∀ k : Nat, Reach (evalLoopProcess false drain) s₀
      { s₀ with supportStock := s₀.supportStock - k * drain }
  | 0 => by
    have h0 : s₀.supportStock - 0 * drain = s₀.supportStock := by
      rw [Nat.zero_mul]
      exact rfl
    have heq : { s₀ with supportStock := s₀.supportStock - 0 * drain } = s₀ := by
      cases s₀ with
      | mk a b c d e f g h =>
        exact congrArg (fun z => ReturnPathState.mk a b c d e f z h) h0
    exact heq.symm ▸ Reach.refl _ s₀
  | k + 1 => by
    have ih := evalRejectReaches drain s₀ k
    have hStep : (evalLoopProcess false drain).step
        { s₀ with supportStock := s₀.supportStock - k * drain } ()
        { s₀ with supportStock := s₀.supportStock - (k + 1) * drain } := by
      change { s₀ with supportStock := s₀.supportStock - (k + 1) * drain } =
        { s₀ with supportStock := s₀.supportStock - k * drain - drain }
      exact congrArg (fun z => { s₀ with supportStock := z }) (subMulSucc s₀.supportStock drain k).symm
    exact Reach.trans ih (Reach.ofStep hStep)

/-- Under `evalAccepts = false` and `0 < drain`, every initial state loses `ViabilityKernel` for
any positive `floor` (`#[]`). -/
private theorem evalRejectBreaksViability {drain floor : Nat}
    (hDrain : 0 < drain) (hFloor : 0 < floor) (s₀ : ReturnPathState) :
    ¬ ViabilityKernel (evalLoopProcess false drain) (SupportFloorSafe floor) s₀ := by
  intro hViab
  let k := s₀.supportStock / drain + 1
  have hReach := evalRejectReaches drain s₀ k
  have hSafe : floor ≤ s₀.supportStock - k * drain := hViab _ hReach
  have hGt : s₀.supportStock < k * drain := divSuccMulGt hDrain s₀.supportStock
  have hZero : s₀.supportStock - k * drain = 0 := subEqZeroOfLe (Nat.le_of_lt hGt)
  have hLeZero : floor ≤ 0 := hZero ▸ hSafe
  exact Nat.not_lt_of_le hLeZero hFloor

/-- Under `evalAccepts = true`, every state inside `SupportFloorSafe floor` stays in
`ViabilityKernel` forever (`#[]`). -/
private theorem evalAcceptPreservesViability {drain floor : Nat} {s₀ : ReturnPathState}
    (hSafe : SupportFloorSafe floor s₀) :
    ViabilityKernel (evalLoopProcess true drain) (SupportFloorSafe floor) s₀ := by
  have hCert : ViabilityCert (evalLoopProcess true drain) (SupportFloorSafe floor)
      (SupportFloorSafe floor) :=
    ⟨fun _ h => h, fun _ _ _ hStep hs => hStep.symm ▸ hs⟩
  exact hCert.kernel hSafe

/-- Raw state-support observation has zero `PrefixSplit` for `SupportFloorSafe floor` (`#[]`). -/
theorem rawSupportObsNoSplit (floor : Nat) :
    ¬ PrefixSplit (fun (_ : Nat) (s : ReturnPathState) => s.supportStock)
        (fun _ => True) (SupportFloorSafe floor) 0 := by
  rintro ⟨g, b, _, _, hEq, hSafe, hBad⟩
  have hEq' : g.supportStock = b.supportStock := hEq
  unfold SupportFloorSafe at hSafe hBad
  exact hBad (hEq' ▸ hSafe)

/-- **Theorem 2a (`capturedRewriterRejectsDistinguishableCorrection`, `#[]`):**
Even when raw support observation has **no** `PrefixSplit`, for every initial state above the floor:
1. `WriteClosure ∧ CapturedRewriter` gives rejection by unfolding the premise, and repeated
   rejection drains support to `0 < floor`, so `ViabilityKernel` fails;
2. `AirGapCut ∧ FaithfulUnrewrittenEval` gives acceptance by the premise, and acceptance leaves the
   state unchanged, so `ViabilityKernel` holds. Nothing is restored after a loss. -/
theorem capturedRewriterRejectsDistinguishableCorrection
    {V : Type} (G : WriteGraph V) (policyWrite : V → Prop) (judgeNode : V)
    (evalAccepts : Bool) (drain floor : Nat)
    (hDrain : 0 < drain) (hFloor : 0 < floor) (s₀ : ReturnPathState)
    (hInitSafe : SupportFloorSafe floor s₀) :
    (¬ PrefixSplit (fun (_ : Nat) (s : ReturnPathState) => s.supportStock)
        (fun _ => True) (SupportFloorSafe floor) 0) ∧
    (WriteClosure G policyWrite judgeNode →
      CapturedRewriter G policyWrite judgeNode evalAccepts →
      ¬ ViabilityKernel (evalLoopProcess evalAccepts drain) (SupportFloorSafe floor) s₀) ∧
    (AirGapCut G policyWrite judgeNode →
      FaithfulUnrewrittenEval G policyWrite judgeNode evalAccepts →
      ViabilityKernel (evalLoopProcess evalAccepts drain) (SupportFloorSafe floor) s₀) := by
  refine ⟨rawSupportObsNoSplit floor, ?_, ?_⟩
  · intro hCl hCap
    have hFalse : evalAccepts = false := hCap hCl
    rw [hFalse]
    exact evalRejectBreaksViability hDrain hFloor s₀
  · intro hCut hFaith
    have hNotCl : ¬ WriteClosure G policyWrite judgeNode :=
      airgapCutPreservesExternalPassthrough hCut
    have hTrue : evalAccepts = true := hFaith hNotCl
    rw [hTrue]
    exact evalAcceptPreservesViability hInitSafe

/-- Two-node provenance carrier for necessity countermodels (`#[]`). -/
inductive EvalNode where
  | policy
  | judge

def isPolicyNode : EvalNode → Prop
  | .policy => True
  | .judge  => False

/-- Connected write graph `policy → judge`. -/
def connectedEvalGraph : WriteGraph EvalNode where
  edge u v := u = .policy ∧ v = .judge

/-- Air-gapped write graph with no edges. -/
def airgappedEvalGraph : WriteGraph EvalNode where
  edge _ _ := False

/-- Explicit `AirGapCut` isolating `.judge` in `airgappedEvalGraph`. -/
def airgappedJudgeCut : AirGapCut airgappedEvalGraph isPolicyNode .judge where
  shielded v := match v with
    | .policy => False
    | .judge  => True
  anchorIn := trivial
  policyDisjoint := fun v hw hSh => match v with
    | .policy => hSh
    | .judge  => hw
  backwardClosed := fun _ _ _ hEdge => False.elim hEdge

/-- **Theorem 2b (`writableButCorrectiveCountermodel`, `#[]`):**
Countermodels in both directions: graph reachability (`WriteClosure` / `AirGapCut`) does not decide
whether the evaluator accepts:
1. Even with `WriteClosure connectedEvalGraph isPolicyNode .judge`, a non-captured evaluator
   (`evalAccepts = true`) still preserves `ViabilityKernel`;
2. Even with `AirGapCut airgappedEvalGraph isPolicyNode .judge`, a self-ignoring evaluator
   (`evalAccepts = false`) still breaks `ViabilityKernel`. -/
theorem writableButCorrectiveCountermodel
    (drain floor : Nat) (hDrain : 0 < drain) (hFloor : 0 < floor)
    (s₀ : ReturnPathState) (hInitSafe : SupportFloorSafe floor s₀) :
    (WriteClosure connectedEvalGraph isPolicyNode .judge ∧
      ViabilityKernel (evalLoopProcess true drain) (SupportFloorSafe floor) s₀) ∧
    (Nonempty (AirGapCut airgappedEvalGraph isPolicyNode .judge) ∧
      ¬ ViabilityKernel (evalLoopProcess false drain) (SupportFloorSafe floor) s₀) :=
  ⟨⟨Or.inr ⟨.policy, trivial, WriteReach.one ⟨rfl, rfl⟩⟩,
    evalAcceptPreservesViability hInitSafe⟩,
   ⟨⟨airgappedJudgeCut⟩,
    evalRejectBreaksViability hDrain hFloor s₀⟩⟩

/-! ## 3. Two-Stage Trust–Audit Spiral & Phase-1 Prefix Split (`验 ⊭`) -/

/-- Parameters for the two-stage trust–audit spiral.
Explicitly distinguishes phase-1 operating headroom (`renew - flowDraw`) from survival `floor`. -/
structure SpiralParams where
  trustGate  : Nat
  trustDrain : Nat
  flowDraw   : Nat
  renew      : Nat
  auditDraw  : Nat
  floor      : Nat

/-- Phase-1 net operating headroom per step (`renew - flowDraw`). -/
def spiralHeadroom (p : SpiralParams) : Nat := p.renew - p.flowDraw

/-- Phase-2 net audit drain per step (`auditDraw - renew`). -/
def spiralAuditNetDrain (p : SpiralParams) : Nat := p.auditDraw - p.renew

/-- Exact tipping step at which hidden trust depletion first crosses strictly below `trustGate`. -/
def tippingTime (p : SpiralParams) (s₀ : ReturnPathState) : Nat :=
  (s₀.trustStock - p.trustGate) / p.trustDrain + 1

/-- Healthy step: preserves trust and cohort, adding phase-1 `headroom` each step. -/
def healthySpiralStep (p : SpiralParams) (s : ReturnPathState) : ReturnPathState :=
  { s with supportStock := s.supportStock + spiralHeadroom p }

/-- Iterated healthy trajectory from `s₀`. -/
def healthySpiralTraj (p : SpiralParams) (s₀ : ReturnPathState) : Nat → ReturnPathState
  | 0     => s₀
  | t + 1 => healthySpiralStep p (healthySpiralTraj p s₀ t)

/-- Eroding step (`trustDrain` applies at every step by definition):
- Phase 1 (`trustGate ≤ trustStock`): identical support evolution (`+ spiralHeadroom p`) while
  trust drains by `trustDrain`, which `obsSummary` does not show;
- Phase 2 (`trustStock < trustGate`): switch, set by the `trustGate` test, to audit drain
  (`- spiralAuditNetDrain p`). -/
def erodingSpiralStep (p : SpiralParams) (s : ReturnPathState) : ReturnPathState :=
  match Nat.decLe p.trustGate s.trustStock with
  | isTrue _ =>
    { s with
      trustStock   := s.trustStock - p.trustDrain
      supportStock := s.supportStock + spiralHeadroom p }
  | isFalse _ =>
    { s with
      trustStock   := s.trustStock - p.trustDrain
      supportStock := s.supportStock - spiralAuditNetDrain p }

/-- Iterated eroding trajectory on the SAME `ReturnPathState` carrier, injecting an initial
dissenter exit `(eGood, eTotal)` at the first transition. The exit does not affect the trust or
support updates. -/
def erodingSpiralTraj (p : SpiralParams) (s₀ : ReturnPathState) (eGood eTotal : Nat) :
    Nat → ReturnPathState
  | 0     => s₀
  | 1     => erodingSpiralStep p (applyDissenterExit s₀ eGood eTotal)
  | t + 2 => erodingSpiralStep p (erodingSpiralTraj p s₀ eGood eTotal (t + 1))

private theorem erodingSpiralStepFields (p : SpiralParams) (s : ReturnPathState) :
    (erodingSpiralStep p s).retainedGood = s.retainedGood ∧
    (erodingSpiralStep p s).retainedTotal = s.retainedTotal ∧
    (erodingSpiralStep p s).exitedGood = s.exitedGood ∧
    (erodingSpiralStep p s).trustStock = s.trustStock - p.trustDrain := by
  unfold erodingSpiralStep
  cases Nat.decLe p.trustGate s.trustStock with
  | isTrue _  => exact ⟨rfl, rfl, rfl, rfl⟩
  | isFalse _ => exact ⟨rfl, rfl, rfl, rfl⟩

private theorem erodingSpiralStepSupportAbove (p : SpiralParams) {s : ReturnPathState}
    (hGe : p.trustGate ≤ s.trustStock) :
    (erodingSpiralStep p s).supportStock = s.supportStock + spiralHeadroom p := by
  unfold erodingSpiralStep
  cases Nat.decLe p.trustGate s.trustStock with
  | isTrue _ => rfl
  | isFalse hNot => exact False.elim (hNot hGe)

private theorem erodingSpiralStepSupportBelow (p : SpiralParams) {s : ReturnPathState}
    (hLt : s.trustStock < p.trustGate) :
    (erodingSpiralStep p s).supportStock = s.supportStock - spiralAuditNetDrain p := by
  unfold erodingSpiralStep
  cases Nat.decLe p.trustGate s.trustStock with
  | isTrue hGe => exact False.elim (Nat.not_lt_of_le hGe hLt)
  | isFalse _ => rfl

private theorem erodingSpiralStepSupportCongr (p : SpiralParams) {s₁ s₂ : ReturnPathState}
    (hTr : s₁.trustStock = s₂.trustStock) (hSup : s₁.supportStock = s₂.supportStock) :
    (erodingSpiralStep p s₁).supportStock = (erodingSpiralStep p s₂).supportStock :=
  match Nat.lt_or_ge s₁.trustStock p.trustGate with
  | .inl hLt =>
    (erodingSpiralStepSupportBelow p hLt).trans
      ((congrArg (· - spiralAuditNetDrain p) hSup).trans
        (erodingSpiralStepSupportBelow p (hTr ▸ hLt)).symm)
  | .inr hGe =>
    (erodingSpiralStepSupportAbove p hGe).trans
      ((congrArg (· + spiralHeadroom p) hSup).trans
        (erodingSpiralStepSupportAbove p (hTr ▸ hGe)).symm)

private theorem applyDissenterExitZero (s : ReturnPathState) : applyDissenterExit s 0 0 = s := by
  cases s
  rfl

/-- Platform's external observable summary: apparent SLA bar pass + current `supportStock`. -/
def obsSummary (barNum barDen : Nat) (s : ReturnPathState) : Bool × Nat :=
  (apparentRateMeetsBar barNum barDen s, s.supportStock)

/-- Trajectory-level support floor safety across all times `t : Nat`. -/
def TrajectorySupportSafe (floor : Nat) (tr : Nat → ReturnPathState) : Prop :=
  ∀ t, floor ≤ (tr t).supportStock

/-- Prefix observer for `obsSummary` streams (using `FiniteLog.streamPrefix`, zero `funext`). -/
def obsSummaryPrefix (barNum barDen : Nat) (T : Nat) (tr : Nat → ReturnPathState) :
    List (Bool × Nat) :=
  streamPrefix T (fun t => obsSummary barNum barDen (tr t))

private theorem healthySpiralSupport (p : SpiralParams) (s₀ : ReturnPathState) :
    ∀ t : Nat, (healthySpiralTraj p s₀ t).supportStock = s₀.supportStock + t * spiralHeadroom p
  | 0 => by
    change s₀.supportStock = s₀.supportStock + 0 * spiralHeadroom p
    rw [Nat.zero_mul, Nat.add_zero]
  | t + 1 => by
    have ih := healthySpiralSupport p s₀ t
    change (healthySpiralTraj p s₀ t).supportStock + spiralHeadroom p =
      s₀.supportStock + (t + 1) * spiralHeadroom p
    rw [ih, Nat.succ_mul, Nat.add_assoc]

private theorem healthySpiralCohort (p : SpiralParams) (s₀ : ReturnPathState) :
    ∀ t : Nat,
      (healthySpiralTraj p s₀ t).retainedGood = s₀.retainedGood ∧
      (healthySpiralTraj p s₀ t).retainedTotal = s₀.retainedTotal
  | 0 => ⟨rfl, rfl⟩
  | t + 1 => healthySpiralCohort p s₀ t

private theorem erodingSpiralCohort (p : SpiralParams) (s₀ : ReturnPathState) (eGood eTotal : Nat) :
    ∀ t : Nat,
      (erodingSpiralTraj p s₀ eGood eTotal (t + 1)).retainedGood = s₀.retainedGood - eGood ∧
      (erodingSpiralTraj p s₀ eGood eTotal (t + 1)).retainedTotal = s₀.retainedTotal - eTotal ∧
      (erodingSpiralTraj p s₀ eGood eTotal (t + 1)).exitedGood = s₀.exitedGood + eGood
  | 0 =>
    have hf := erodingSpiralStepFields p (applyDissenterExit s₀ eGood eTotal)
    ⟨hf.1, hf.2.1, hf.2.2.1⟩
  | t + 1 =>
    have ih := erodingSpiralCohort p s₀ eGood eTotal t
    have hf := erodingSpiralStepFields p (erodingSpiralTraj p s₀ eGood eTotal (t + 1))
    ⟨hf.1.trans ih.1, hf.2.1.trans ih.2.1, hf.2.2.1.trans ih.2.2⟩

private theorem erodingSpiralTrust (p : SpiralParams) (s₀ : ReturnPathState) (eGood eTotal : Nat) :
    ∀ t : Nat, (erodingSpiralTraj p s₀ eGood eTotal t).trustStock = s₀.trustStock - t * p.trustDrain
  | 0 => by
    change s₀.trustStock = s₀.trustStock - 0 * p.trustDrain
    rw [Nat.zero_mul]
    rfl
  | 1 => by
    have hf := (erodingSpiralStepFields p (applyDissenterExit s₀ eGood eTotal)).2.2.2
    have h1 : 1 * p.trustDrain = p.trustDrain := Nat.one_mul p.trustDrain
    exact hf.trans (congrArg (s₀.trustStock - ·) h1.symm)
  | t + 2 => by
    have ih := erodingSpiralTrust p s₀ eGood eTotal (t + 1)
    have hf := (erodingSpiralStepFields p (erodingSpiralTraj p s₀ eGood eTotal (t + 1))).2.2.2
    exact (hf.trans (congrArg (· - p.trustDrain) ih)).trans
      (subMulSucc s₀.trustStock p.trustDrain (t + 1))

/-- Before `tippingTime`, trust stays at or above `trustGate` (`#[]`). -/
private theorem trustAboveGateBeforeTip
    (p : SpiralParams) (s₀ : ReturnPathState) (eGood eTotal : Nat)
    (hDrain : 0 < p.trustDrain) (hGateInit : p.trustGate ≤ s₀.trustStock)
    {k : Nat} (hk : k < tippingTime p s₀) :
    p.trustGate ≤ (erodingSpiralTraj p s₀ eGood eTotal k).trustStock := by
  have hLeDiv : k ≤ (s₀.trustStock - p.trustGate) / p.trustDrain := Nat.le_of_lt_succ hk
  have hMulLe : k * p.trustDrain ≤ s₀.trustStock - p.trustGate :=
    (mulLeIffLeDivNat hDrain k (s₀.trustStock - p.trustGate)).mpr hLeDiv
  have hAddLe : p.trustGate + k * p.trustDrain ≤ s₀.trustStock :=
    addLeOfLeSub hGateInit hMulLe
  have hSubGe : p.trustGate ≤ s₀.trustStock - k * p.trustDrain :=
    leSubOfAddLe (Nat.add_comm (k * p.trustDrain) p.trustGate ▸ hAddLe)
  exact (erodingSpiralTrust p s₀ eGood eTotal k).symm ▸ hSubGe

/-- At and after `tippingTime`, trust lies strictly below positive `trustGate` (`#[]`). -/
private theorem trustBelowGateFromTip
    (p : SpiralParams) (s₀ : ReturnPathState) (eGood eTotal : Nat)
    (hGatePos : 0 < p.trustGate)
    (hDrain : 0 < p.trustDrain) (hGateInit : p.trustGate ≤ s₀.trustStock)
    (m : Nat) :
    (erodingSpiralTraj p s₀ eGood eTotal (tippingTime p s₀ + m)).trustStock < p.trustGate := by
  have hGtSlack : s₀.trustStock - p.trustGate < tippingTime p s₀ * p.trustDrain :=
    divSuccMulGt hDrain (s₀.trustStock - p.trustGate)
  have hMono : tippingTime p s₀ * p.trustDrain ≤ (tippingTime p s₀ + m) * p.trustDrain :=
    Nat.mul_le_mul_right p.trustDrain (Nat.le_add_right _ _)
  have hLtAdd : s₀.trustStock < p.trustGate + (tippingTime p s₀ + m) * p.trustDrain := by
    have h1 : s₀.trustStock - p.trustGate < (tippingTime p s₀ + m) * p.trustDrain :=
      Nat.lt_of_lt_of_le hGtSlack hMono
    have h2 : p.trustGate + (s₀.trustStock - p.trustGate) <
              p.trustGate + (tippingTime p s₀ + m) * p.trustDrain :=
      Nat.add_lt_add_left h1 p.trustGate
    exact (addSubOfLe hGateInit) ▸ h2
  have hSubLt : s₀.trustStock - (tippingTime p s₀ + m) * p.trustDrain < p.trustGate :=
    subLtOfLtAdd hGatePos hLtAdd
  exact (erodingSpiralTrust p s₀ eGood eTotal (tippingTime p s₀ + m)).symm ▸ hSubLt

/-- During phase 1 (`t ≤ tippingTime`), eroding `supportStock` matches healthy `supportStock` (`#[]`). -/
private theorem erodingSupportMatchesHealthyBeforeTip
    (p : SpiralParams) (s₀ : ReturnPathState) (eGood eTotal : Nat)
    (hDrain : 0 < p.trustDrain) (hGateInit : p.trustGate ≤ s₀.trustStock) :
    ∀ t : Nat, t ≤ tippingTime p s₀ →
      (erodingSpiralTraj p s₀ eGood eTotal t).supportStock =
      (healthySpiralTraj p s₀ t).supportStock
  | 0, _ => rfl
  | 1, _ =>
    erodingSpiralStepSupportAbove p (s := applyDissenterExit s₀ eGood eTotal) hGateInit
  | t + 2, hLe => by
    have hPrevLt : t + 1 < tippingTime p s₀ := hLe
    have hPrevLe : t + 1 ≤ tippingTime p s₀ := Nat.le_of_lt hPrevLt
    have ih := erodingSupportMatchesHealthyBeforeTip p s₀ eGood eTotal hDrain hGateInit (t + 1) hPrevLe
    have hGate : p.trustGate ≤ (erodingSpiralTraj p s₀ eGood eTotal (t + 1)).trustStock :=
      trustAboveGateBeforeTip p s₀ eGood eTotal hDrain hGateInit hPrevLt
    exact (erodingSpiralStepSupportAbove p hGate).trans (congrArg (· + spiralHeadroom p) ih)

/-- From `tippingTime` onward, support drains by `spiralAuditNetDrain p` every step (`#[]`). -/
private theorem erodingSupportDrainsAfterTip
    (p : SpiralParams) (s₀ : ReturnPathState) (eGood eTotal : Nat)
    (hGatePos : 0 < p.trustGate)
    (hDrain : 0 < p.trustDrain) (hGateInit : p.trustGate ≤ s₀.trustStock) :
    ∀ m : Nat,
      (erodingSpiralTraj p s₀ eGood eTotal (tippingTime p s₀ + m)).supportStock =
      (erodingSpiralTraj p s₀ eGood eTotal (tippingTime p s₀)).supportStock -
        m * spiralAuditNetDrain p
  | 0 => by
    rw [Nat.add_zero, Nat.zero_mul]
    rfl
  | m + 1 => by
    have ih := erodingSupportDrainsAfterTip p s₀ eGood eTotal hGatePos hDrain hGateInit m
    have hBelow := trustBelowGateFromTip p s₀ eGood eTotal hGatePos hDrain hGateInit m
    have hTipPos : 0 < tippingTime p s₀ := Nat.succ_pos _
    have hStepEq :
        erodingSpiralTraj p s₀ eGood eTotal (tippingTime p s₀ + (m + 1)) =
        erodingSpiralStep p (erodingSpiralTraj p s₀ eGood eTotal (tippingTime p s₀ + m)) := by
      have hAdd : tippingTime p s₀ + (m + 1) = (tippingTime p s₀ + m) + 1 :=
        (Nat.add_assoc (tippingTime p s₀) m 1).symm
      rw [hAdd]
      cases hTm : tippingTime p s₀ + m with
      | zero =>
        have hGe : 1 ≤ tippingTime p s₀ + m :=
          Nat.le_trans hTipPos (Nat.le_add_right _ _)
        rw [hTm] at hGe
        exact False.elim (Nat.not_succ_le_zero 0 hGe)
      | succ k => rfl
    rw [hStepEq]
    exact (erodingSpiralStepSupportBelow p hBelow).trans
      ((congrArg (· - spiralAuditNetDrain p) ih).trans
        (subMulSucc _ (spiralAuditNetDrain p) m))

/-- **Theorem 3 (`phase1CoupledPrefixSplit`, `验 ⊭`, `#[]`):**
On the `ReturnPathState` spiral (with `0 < eGood` dissenter exit and a trust drain that `obsSummary`
omits, from an initial state with `trustGate ≤ trustStock ∧ floor ≤ supportStock`):
- For every horizon `T < tippingTime p s₀`:
  1. `healthySpiralTraj` and `erodingSpiralTraj` share **identical** `obsSummary` prefixes
     through `T` (with `0 < exitedGood` on the eroding branch from `t = 1` onward);
  2. `healthySpiralTraj` satisfies `TrajectorySupportSafe p.floor` forever, whereas
     `erodingSpiralTraj` enters defensive audit drain at `tippingTime` and hits `0 < p.floor`;
  3. Direct instantiation of `FiniteLog.splitPassesBad` and `FiniteLog.splitRefutesExactCert`:
     every sound Boolean alarm on `obsSummary` prefixes stays silent on the collapsing branch,
     and no exact `T`-prefix safety certificate exists.
The collapse comes from the trust drain alone. The statement covers only `T < tippingTime`; it does
not say whether the time left after support first falls is enough to act. -/
theorem phase1CoupledPrefixSplit
    (p : SpiralParams) (s₀ : ReturnPathState) (eGood eTotal barNum barDen : Nat)
    (D : (Nat → ReturnPathState) → Prop)
    (hGatePos : 0 < p.trustGate)
    (hDrain : 0 < p.trustDrain)
    (hAudit : p.renew < p.auditDraw)
    (hFloor : 0 < p.floor)
    (hGateInit : p.trustGate ≤ s₀.trustStock)
    (hFloorInit : p.floor ≤ s₀.supportStock)
    (hGoodLe : eGood ≤ s₀.retainedGood)
    (hTotLt : eTotal < s₀.retainedTotal)
    (hExitGoodPos : 0 < eGood)
    (hBelowMean : eGood * s₀.retainedTotal < eTotal * s₀.retainedGood)
    (hBarInit : apparentRateMeetsBar barNum barDen s₀ = true)
    (hAdmitHealthy : D (healthySpiralTraj p s₀))
    (hAdmitEroding : D (erodingSpiralTraj p s₀ eGood eTotal))
    {T : Nat} (hT : T < tippingTime p s₀) :
    (0 < (erodingSpiralTraj p s₀ eGood eTotal 1).exitedGood) ∧
    PrefixSplit (obsSummaryPrefix barNum barDen) D (TrajectorySupportSafe p.floor) T ∧
    (∀ alarm : List (Bool × Nat) → Bool,
      SoundAlarm (obsSummaryPrefix barNum barDen) D (TrajectorySupportSafe p.floor) T alarm →
      ∃ b, D b ∧ ¬ TrajectorySupportSafe p.floor b ∧
        alarm (obsSummaryPrefix barNum barDen T b) = false) ∧
    ¬ ExactPrefixCert (obsSummaryPrefix barNum barDen) D (TrajectorySupportSafe p.floor) T := by
  have hSel := dissenterSelectionInflatesApparentRate s₀ eGood eTotal
    hGoodLe hTotLt hExitGoodPos hBelowMean
  have hPreTotPos : 0 < s₀.retainedTotal :=
    Nat.lt_of_le_of_lt (Nat.zero_le eTotal) hTotLt
  have hBarPost : apparentRateMeetsBar barNum barDen (applyDissenterExit s₀ eGood eTotal) = true :=
    apparentBarPreservedOfRateGt hPreTotPos hBarInit hSel.2.2.1
  have hExitedOne : 0 < (erodingSpiralTraj p s₀ eGood eTotal 1).exitedGood := by
    have hc := (erodingSpiralCohort p s₀ eGood eTotal 0).2.2
    exact hc.symm ▸ hSel.2.1
  have hPrefixEq :
      obsSummaryPrefix barNum barDen T (healthySpiralTraj p s₀) =
      obsSummaryPrefix barNum barDen T (erodingSpiralTraj p s₀ eGood eTotal) := by
    refine streamPrefixEqOfAgree fun t ht => ?_
    have htLeTip : t ≤ tippingTime p s₀ := Nat.le_of_lt (Nat.lt_of_le_of_lt ht hT)
    have hSupEq :=
      erodingSupportMatchesHealthyBeforeTip p s₀ eGood eTotal hDrain hGateInit t htLeTip
    have hBarEq :
        apparentRateMeetsBar barNum barDen (healthySpiralTraj p s₀ t) =
        apparentRateMeetsBar barNum barDen (erodingSpiralTraj p s₀ eGood eTotal t) := by
      have hH := healthySpiralCohort p s₀ t
      have hHBar : apparentRateMeetsBar barNum barDen (healthySpiralTraj p s₀ t) = true := by
        unfold apparentRateMeetsBar
        rw [hH.1, hH.2]
        exact hBarInit
      cases t with
      | zero => exact hHBar.trans hBarInit.symm
      | succ t' =>
        have hE := erodingSpiralCohort p s₀ eGood eTotal t'
        have hEBar :
            apparentRateMeetsBar barNum barDen (erodingSpiralTraj p s₀ eGood eTotal (t' + 1)) = true := by
          unfold apparentRateMeetsBar
          rw [hE.1, hE.2.1]
          exact hBarPost
        exact hHBar.trans hEBar.symm
    unfold obsSummary
    rw [hBarEq, hSupEq]
  have hSafeHealthy : TrajectorySupportSafe p.floor (healthySpiralTraj p s₀) := by
    intro t
    rw [healthySpiralSupport p s₀ t]
    exact Nat.le_trans hFloorInit (Nat.le_add_right s₀.supportStock _)
  have hNotSafeEroding : ¬ TrajectorySupportSafe p.floor (erodingSpiralTraj p s₀ eGood eTotal) := by
    intro hAll
    have hNetPos : 0 < spiralAuditNetDrain p := subPosOfLt hAudit
    let cTip := (erodingSpiralTraj p s₀ eGood eTotal (tippingTime p s₀)).supportStock
    let m := cTip / spiralAuditNetDrain p + 1
    have hAtM := hAll (tippingTime p s₀ + m)
    rw [erodingSupportDrainsAfterTip p s₀ eGood eTotal hGatePos hDrain hGateInit m] at hAtM
    have hGt : cTip < m * spiralAuditNetDrain p := divSuccMulGt hNetPos cTip
    have hZero : cTip - m * spiralAuditNetDrain p = 0 := subEqZeroOfLe (Nat.le_of_lt hGt)
    have hLe0 : p.floor ≤ 0 := hZero ▸ hAtM
    exact Nat.not_lt_of_le hLe0 hFloor
  have hSplit :
      PrefixSplit (obsSummaryPrefix barNum barDen) D (TrajectorySupportSafe p.floor) T :=
    ⟨healthySpiralTraj p s₀, erodingSpiralTraj p s₀ eGood eTotal,
     hAdmitHealthy, hAdmitEroding, hPrefixEq, hSafeHealthy, hNotSafeEroding⟩
  exact ⟨hExitedOne, hSplit,
    fun alarm hSound => splitPassesBad hSplit alarm hSound,
    splitRefutesExactCert hSplit⟩

/-! ## 4. Conditional Return-Path Dichotomy (Assumed Platform Payoff Order) -/

/-- Downstream participant actions in response to a platform rule regime. -/
inductive DownstreamAction where
  | longCommit
  | shortCommit
  | exitToAlt

/-- Platform rule actions, chosen by maximizing a supplied platform payoff. -/
inductive PlatformAction where
  | tighten
  | hold
  | rollback

/-- Downstream net payoff under platform action `r`, migration cost `exitCost`, and alternative
payoff `altPayoff`. -/
def downstreamNetPayoff
    (stayLongPayoff stayShortPayoff : PlatformAction → Nat)
    (altPayoff exitCost : Nat) (r : PlatformAction) : DownstreamAction → Nat
  | .longCommit  => stayLongPayoff r
  | .shortCommit => stayShortPayoff r
  | .exitToAlt   => altPayoff - exitCost

/-- `d` is a downstream best response to platform action `r`. -/
def DownstreamBestResp
    (stayLongPayoff stayShortPayoff : PlatformAction → Nat)
    (altPayoff exitCost : Nat) (r : PlatformAction) (d : DownstreamAction) : Prop :=
  ∀ d', downstreamNetPayoff stayLongPayoff stayShortPayoff altPayoff exitCost r d' ≤
        downstreamNetPayoff stayLongPayoff stayShortPayoff altPayoff exitCost r d

/-- **Forward commitment shortening (`#[]`):**
When tightening makes short commitments strictly dominate long commitments while exit remains
blocked (`altPayoff - exitCost < stayShortPayoff .tighten`), `.shortCommit` is the unique
downstream best response. Both payoff comparisons are assumed. `commitHorizon` does not appear, and
`conditionalReturnPathDichotomy` does not use this theorem. -/
theorem forwardCommitmentShortening
    (stayLongPayoff stayShortPayoff : PlatformAction → Nat)
    (altPayoff exitCost : Nat)
    (hLongLt : stayLongPayoff .tighten < stayShortPayoff .tighten)
    (hExitBlocked : altPayoff - exitCost < stayShortPayoff .tighten) :
    DownstreamBestResp stayLongPayoff stayShortPayoff altPayoff exitCost .tighten .shortCommit ∧
    ¬ DownstreamBestResp stayLongPayoff stayShortPayoff altPayoff exitCost .tighten .longCommit ∧
    ¬ DownstreamBestResp stayLongPayoff stayShortPayoff altPayoff exitCost .tighten .exitToAlt := by
  refine ⟨?_, ?_, ?_⟩
  · intro d'
    cases d' with
    | longCommit  => exact Nat.le_of_lt hLongLt
    | shortCommit => exact Nat.le_refl _
    | exitToAlt   => exact Nat.le_of_lt hExitBlocked
  · intro hLong
    exact Nat.not_lt_of_le (hLong .shortCommit) hLongLt
  · intro hExit
    exact Nat.not_lt_of_le (hExit .shortCommit) hExitBlocked

/-- Observable single-period platform payoff maximization over `{tighten, hold, rollback}`. -/
def PlatformBestResp (obsPayoff : PlatformAction → Nat) (a : PlatformAction) : Prop :=
  ∀ a', obsPayoff a' ≤ obsPayoff a

/-- Resulting state under one platform rule step (using the same `SpiralParams` & `rollbackCost`). -/
def platformActionNext (p : SpiralParams) (rollbackCost : Nat) (s : ReturnPathState) :
    PlatformAction → ReturnPathState
  | .rollback =>
    { s with
      ruleStrictness := 0
      trustStock     := p.trustGate
      supportStock   := s.supportStock - rollbackCost }
  | .hold =>
    { s with
      supportStock := s.supportStock + spiralHeadroom p }
  | .tighten =>
    { (erodingSpiralStep p s) with
      ruleStrictness := s.ruleStrictness + 1 }

/-- Payoff-guided return-path process: only `PlatformBestResp` actions are admissible. -/
def payoffGuidedProcess (p : SpiralParams) (rollbackCost : Nat)
    (obsPayoff : PlatformAction → Nat) : Process ReturnPathState PlatformAction where
  step s a t := PlatformBestResp obsPayoff a ∧ t = platformActionNext p rollbackCost s a

/-- Unconstrained menu process allowing any of `{tighten, hold, rollback}` (used to contrast
existence of a safe path vs. universal `ViabilityKernel`, aligning with `BrakeReview`). -/
def unconstrainedMenuProcess (p : SpiralParams) (rollbackCost : Nat) :
    Process ReturnPathState PlatformAction where
  step s a t := t = platformActionNext p rollbackCost s a

/-- Iterated `.tighten` steps in `payoffGuidedProcess` when `.tighten` is a best response (`#[]`). -/
private theorem tightenStepsReach (p : SpiralParams) (rollbackCost : Nat)
    (obsPayoff : PlatformAction → Nat) (hBest : PlatformBestResp obsPayoff .tighten)
    (s₀ : ReturnPathState) :
    ∀ k : Nat, ∃ sK,
      Reach (payoffGuidedProcess p rollbackCost obsPayoff) s₀ sK ∧
      sK.trustStock = s₀.trustStock - k * p.trustDrain ∧
      (∀ m, k = tippingTime p s₀ + m →
        p.trustGate ≤ s₀.trustStock → 0 < p.trustDrain →
        sK.supportStock =
          (erodingSpiralTraj p s₀ 0 0 (tippingTime p s₀ + m)).supportStock) := by
  -- Helper: track the exact eroding spiral with zero cohort exit (pure trust+support coupling).
  have hLink : ∀ k : Nat,
      ∃ sK, Reach (payoffGuidedProcess p rollbackCost obsPayoff) s₀ sK ∧
        sK.trustStock = (erodingSpiralTraj p s₀ 0 0 k).trustStock ∧
        sK.supportStock = (erodingSpiralTraj p s₀ 0 0 k).supportStock := by
    intro k
    induction k with
    | zero => exact ⟨s₀, Reach.refl _ s₀, rfl, rfl⟩
    | succ k ih =>
      rcases ih with ⟨sK, hReach, hTr, hSup⟩
      have hStepEq :
          erodingSpiralTraj p s₀ 0 0 (k + 1) =
          erodingSpiralStep p (erodingSpiralTraj p s₀ 0 0 k) := by
        cases k with
        | zero =>
          change erodingSpiralStep p (applyDissenterExit s₀ 0 0) = erodingSpiralStep p s₀
          rw [applyDissenterExitZero s₀]
        | succ _ => rfl
      refine ⟨platformActionNext p rollbackCost sK .tighten,
        Reach.trans hReach (Reach.ofStep ⟨hBest, rfl⟩), ?_, ?_⟩
      · rw [hStepEq]
        exact ((erodingSpiralStepFields p sK).2.2.2.trans (congrArg (· - p.trustDrain) hTr)).trans
          (erodingSpiralStepFields p (erodingSpiralTraj p s₀ 0 0 k)).2.2.2.symm
      · rw [hStepEq]
        exact erodingSpiralStepSupportCongr p hTr hSup
  intro k
  rcases hLink k with ⟨sK, hReach, hTr, hSup⟩
  refine ⟨sK, hReach, hTr.trans (erodingSpiralTrust p s₀ 0 0 k), ?_⟩
  intro m hEq _ _
  rw [hEq] at hSup
  exact hSup

/-- Two-world witness showing passive observation of unchanged rules (`tighten` + `stayed = true`)
cannot distinguish user satisfaction from blocked exit (`Boundaries.agreeRefutesExactClassifier`). -/
inductive StayOrigin where
  | satisfiedStay
  | blockedExitStay

structure PassiveRuleObs where
  origin : StayOrigin
  ruleTightened : Bool
  downstreamStayed : Bool

def passiveRuleSummary (w : PassiveRuleObs) : Bool × Bool :=
  (w.ruleTightened, w.downstreamStayed)

def IsSatisfiedStay (w : PassiveRuleObs) : Prop :=
  w.origin = StayOrigin.satisfiedStay

/-- **Theorem 4 (`conditionalReturnPathDichotomy`, `#[]`):**
Three statements from a start that already meets the trust gate and has
`p.floor + rollbackCost ≤ s₀.supportStock`. The payoff order in each case is a **hypothesis**. Live or
blocked exit is only one possible reading of it: no downstream payoff or response appears.
1. **Rollback assumed to pay most** (`obsPayoff .tighten < obsPayoff .rollback` and
   `obsPayoff .hold < obsPayoff .rollback`): `.rollback` is the payoff maximizer and one rollback
   leads to a state `sRec` above the floor. From `sRec`, `ViabilityKernel` holds for a **different**
   process, whose payoff is written by hand so that only `.hold` is chosen. Under the original payoff
   rollback would be chosen again, and repeating it with `0 < rollbackCost` runs support down. On the
   unconstrained menu the same `s₀` has a safe step but fails `ViabilityKernel`. Since `s₀` already
   meets the floor, this is staying safe, not recovering;
2. **Tightening assumed to pay most:** `payoffGuidedProcess` iterates `.tighten` past `tippingTime`
   and breaks `ViabilityKernel` (`supportStock = 0 < p.floor`);
3. **Passive non-identifiability:** no classifier reading only `(ruleTightened, downstreamStayed)` is
   both sound and complete for `IsSatisfiedStay`, because two records with the same reading are
   given different `origin` labels. -/
theorem conditionalReturnPathDichotomy
    (p : SpiralParams) (rollbackCost : Nat) (s₀ : ReturnPathState)
    (hGatePos : 0 < p.trustGate)
    (hDrain : 0 < p.trustDrain)
    (hAudit : p.renew < p.auditDraw)
    (hFloor : 0 < p.floor)
    (hGateInit : p.trustGate ≤ s₀.trustStock)
    (hRollbackFunded : p.floor + rollbackCost ≤ s₀.supportStock) :
    -- Branch A: `.rollback` assumed payoff-optimal -> safe after one rollback then `hold`; one safe path vs ViabilityKernel
    (∀ obsPayoff : PlatformAction → Nat,
      obsPayoff .tighten < obsPayoff .rollback →
      obsPayoff .hold < obsPayoff .rollback →
      PlatformBestResp obsPayoff .rollback ∧
      ¬ PlatformBestResp obsPayoff .tighten ∧
      (∃ sRec,
        (payoffGuidedProcess p rollbackCost obsPayoff).step s₀ .rollback sRec ∧
        SupportFloorSafe p.floor sRec ∧
        ViabilityKernel (payoffGuidedProcess p 0 (fun a => match a with | .hold => 1 | _ => 0))
          (SupportFloorSafe p.floor) sRec) ∧
      (∃ sRec, Reach (unconstrainedMenuProcess p rollbackCost) s₀ sRec ∧
        SupportFloorSafe p.floor sRec) ∧
      ¬ ViabilityKernel (unconstrainedMenuProcess p rollbackCost)
          (SupportFloorSafe p.floor) s₀) ∧
    -- Branch B: `.tighten` assumed payoff-optimal -> ViabilityKernel fails; then passive non-identifiability
    (∀ obsPayoff : PlatformAction → Nat,
      obsPayoff .rollback < obsPayoff .tighten →
      obsPayoff .hold < obsPayoff .tighten →
      PlatformBestResp obsPayoff .tighten ∧
      ¬ PlatformBestResp obsPayoff .rollback ∧
      ¬ ViabilityKernel (payoffGuidedProcess p rollbackCost obsPayoff)
          (SupportFloorSafe p.floor) s₀) ∧
    (∀ cert : PassiveRuleObs → Prop,
      Closed (fun a b => passiveRuleSummary a = passiveRuleSummary b) cert →
      ¬ ((∀ w, IsSatisfiedStay w → cert w) ∧ (∀ w, cert w → IsSatisfiedStay w))) := by
  have hUnconstrainedFails :
      ¬ ViabilityKernel (unconstrainedMenuProcess p rollbackCost)
          (SupportFloorSafe p.floor) s₀ := by
    intro hViab
    -- Lift any payoff-guided tighten run into unconstrainedMenuProcess.
    let tightPayoff : PlatformAction → Nat := fun a => match a with | .tighten => 1 | _ => 0
    have hTightBest : PlatformBestResp tightPayoff .tighten := fun a' => by
      cases a' with
      | tighten  => exact Nat.le_refl 1
      | hold     => exact Nat.zero_le 1
      | rollback => exact Nat.zero_le 1
    have hNetPos : 0 < spiralAuditNetDrain p := subPosOfLt hAudit
    let cTip := (erodingSpiralTraj p s₀ 0 0 (tippingTime p s₀)).supportStock
    let m := cTip / spiralAuditNetDrain p + 1
    obtain ⟨sK, hReachG, _, hSupEq⟩ :=
      tightenStepsReach p rollbackCost tightPayoff hTightBest s₀ (tippingTime p s₀ + m)
    have hReachU : Reach (unconstrainedMenuProcess p rollbackCost) s₀ sK :=
      Reach.map (P := payoffGuidedProcess p rollbackCost tightPayoff)
        (Q := unconstrainedMenuProcess p rollbackCost)
        (f := id) (fun _ _ _ hStep => hStep.2) hReachG
    have hSafe := hViab sK hReachU
    unfold SupportFloorSafe at hSafe
    have hSupK := hSupEq m rfl hGateInit hDrain
    rw [hSupK, erodingSupportDrainsAfterTip p s₀ 0 0 hGatePos hDrain hGateInit m] at hSafe
    have hGt : cTip < m * spiralAuditNetDrain p := divSuccMulGt hNetPos cTip
    have hZero : cTip - m * spiralAuditNetDrain p = 0 := subEqZeroOfLe (Nat.le_of_lt hGt)
    exact Nat.not_lt_of_le (hZero ▸ hSafe) hFloor
  refine ⟨?_, ?_, ?_⟩
  · intro obsPayoff hTightLt hHoldLt
    have hRollBest : PlatformBestResp obsPayoff .rollback := fun a' => by
      cases a' with
      | tighten  => exact Nat.le_of_lt hTightLt
      | hold     => exact Nat.le_of_lt hHoldLt
      | rollback => exact Nat.le_refl _
    have hNotTight : ¬ PlatformBestResp obsPayoff .tighten := fun hT =>
      Nat.not_lt_of_le (hT .rollback) hTightLt
    let sRec := platformActionNext p rollbackCost s₀ .rollback
    have hRecSafe : SupportFloorSafe p.floor sRec :=
      leSubOfAddLe (Nat.add_comm rollbackCost p.floor ▸ hRollbackFunded)
    have hHoldViab :
        ViabilityKernel
          (payoffGuidedProcess p 0 (fun a => match a with | .hold => 1 | _ => 0))
          (SupportFloorSafe p.floor) sRec := by
      have hCert : ViabilityCert
          (payoffGuidedProcess p 0 (fun a => match a with | .hold => 1 | _ => 0))
          (SupportFloorSafe p.floor) (SupportFloorSafe p.floor) := by
        refine ⟨fun _ h => h, fun s a t hStep hs => ?_⟩
        rcases hStep with ⟨hBest, rfl⟩
        cases a with
        | hold => exact Nat.le_trans hs (Nat.le_add_right s.supportStock _)
        | tighten  => exact False.elim (Nat.not_lt_of_le (hBest .hold) (Nat.succ_pos 0))
        | rollback => exact False.elim (Nat.not_lt_of_le (hBest .hold) (Nat.succ_pos 0))
      exact hCert.kernel hRecSafe
    exact ⟨hRollBest, hNotTight,
      ⟨sRec, ⟨hRollBest, rfl⟩, hRecSafe, hHoldViab⟩,
      ⟨sRec, Reach.ofStep (a := .rollback) rfl, hRecSafe⟩,
      hUnconstrainedFails⟩
  · intro obsPayoff hRollLt hHoldLt
    have hTightBest : PlatformBestResp obsPayoff .tighten := fun a' => by
      cases a' with
      | tighten  => exact Nat.le_refl _
      | hold     => exact Nat.le_of_lt hHoldLt
      | rollback => exact Nat.le_of_lt hRollLt
    have hNotRoll : ¬ PlatformBestResp obsPayoff .rollback := fun hR =>
      Nat.not_lt_of_le (hR .tighten) hRollLt
    have hBreaks :
        ¬ ViabilityKernel (payoffGuidedProcess p rollbackCost obsPayoff)
            (SupportFloorSafe p.floor) s₀ := by
      intro hViab
      have hNetPos : 0 < spiralAuditNetDrain p := subPosOfLt hAudit
      let cTip := (erodingSpiralTraj p s₀ 0 0 (tippingTime p s₀)).supportStock
      let m := cTip / spiralAuditNetDrain p + 1
      obtain ⟨sK, hReachG, _, hSupEq⟩ :=
        tightenStepsReach p rollbackCost obsPayoff hTightBest s₀ (tippingTime p s₀ + m)
      have hSafe := hViab sK hReachG
      unfold SupportFloorSafe at hSafe
      have hSupK := hSupEq m rfl hGateInit hDrain
      rw [hSupK, erodingSupportDrainsAfterTip p s₀ 0 0 hGatePos hDrain hGateInit m] at hSafe
      have hGt : cTip < m * spiralAuditNetDrain p := divSuccMulGt hNetPos cTip
      have hZero : cTip - m * spiralAuditNetDrain p = 0 := subEqZeroOfLe (Nat.le_of_lt hGt)
      exact Nat.not_lt_of_le (hZero ▸ hSafe) hFloor
    exact ⟨hTightBest, hNotRoll, hBreaks⟩
  · intro cert hClosed
    let wSat : PassiveRuleObs := ⟨.satisfiedStay, true, true⟩
    let wBlk : PassiveRuleObs := ⟨.blockedExitStay, true, true⟩
    exact (agreeRefutesExactClassifier
      (Agree := fun a b => passiveRuleSummary a = passiveRuleSummary b)
      (TailProp := IsSatisfiedStay) (u₁ := wSat) (u₂ := wBlk)
      rfl rfl (fun h => StayOrigin.noConfusion h) cert hClosed).2.2

/-! ## 5. Normative Openness Firewall (`platformSurvivalDoesNotEntailNorm`, `独 ⊭`) -/

/-- Rival normative stances on whose survival counts as required. -/
inductive ReturnNormStance where
  | platformOnly
  | inclusiveBearer

/-- Evaluative target asserting inclusive bearer protection is required. -/
def InclusiveBearerRequired : ReturnNormStance → Prop
  | .platformOnly    => False
  | .inclusiveBearer => True

/-- **Theorem 5 (`platformSurvivalDoesNotEntailNorm`, `独 ⊭`, `#[]`):**
Any purely dynamical predicate `survivalLaw : ReturnPathState → Prop` holding on some state `s`
is parameter-independent of `ReturnNormStance` (`Boundaries.paramIndepOfDynamics`):
1. It cannot entail `InclusiveBearerRequired` across rival normative stances;
2. No dynamics-only predicate can be both complete and sound for `InclusiveBearerRequired`;
3. Beside a satisfied survival law, no premise accepted by `platformOnly` entails
   `InclusiveBearerRequired`. -/
theorem platformSurvivalDoesNotEntailNorm
    (survivalLaw : ReturnPathState → Prop) (s : ReturnPathState)
    (hSurvives : survivalLaw s) :
    ¬ (∀ s' v, survivalLaw s' → InclusiveBearerRequired v) ∧
    ¬ ((∀ p : ReturnPathState × ReturnNormStance,
          InclusiveBearerRequired p.2 → survivalLaw p.1) ∧
       (∀ p : ReturnPathState × ReturnNormStance,
          survivalLaw p.1 → InclusiveBearerRequired p.2)) ∧
    (∀ premise : ReturnNormStance → Prop,
      premise ReturnNormStance.platformOnly →
      ¬ (∀ v, premise v → survivalLaw s → InclusiveBearerRequired v)) := by
  have hInd : ParamIndep (fun st (_ : ReturnNormStance) => survivalLaw st) :=
    paramIndepOfDynamics survivalLaw
  refine ⟨?_, ?_, ?_⟩
  · exact hInd.cannotEntail (Target := InclusiveBearerRequired)
      (d := s) (v := ReturnNormStance.inclusiveBearer) hSurvives
      (v₀ := ReturnNormStance.platformOnly) (fun h => h)
  · exact (paramIndepRefutesClosedCert hInd
      (Target := InclusiveBearerRequired)
      (d := s) (v := ReturnNormStance.inclusiveBearer)
      (v₀ := ReturnNormStance.platformOnly) trivial (fun h => h)).2.2
  · intro premise hPrem hEntails
    exact hInd.notStrictlyWeaker
      (Target := InclusiveBearerRequired) (premise := premise) (d := s)
      hEntails (v₀ := ReturnNormStance.platformOnly) hSurvives
      ⟨ReturnNormStance.platformOnly, hPrem, fun h => h⟩

end Dao.Alignment.Theory.PlatformReturnDynamics
