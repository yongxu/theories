import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Dissipation.Deadlines
import Dao.Alignment.Theory.CompoundingLockIn
import Dao.Alignment.Theory.EndogenousLockIn
import Dao.Alignment.Theory.MultiAgentCoSelection
import Dao.Alignment.Theory.GenerationalHandoff
import Dao.Alignment.Theory.OnlineHandoff

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Concurrent commons, epoch fencing, blind handoff, and true-mark bounds

**Main theorem.** `l11ConcurrentHandoffSynthesis`: Combines the symmetric delayed-gating lock-in characterization with the async epoch-fencing, blind-handoff, and residue-mark bounds proved here.

Gives five separate small models, one for each of `Q4`, `Q10`, `Q13`, `Q15` and `Exp C`. The
questions themselves stay open, no frozen `v1` module is changed, and no empirical validation is
claimed:

1. **§1 (`Q4`) — Symmetric Two-Sided Endogenous Compute + Delayed Defect Gating:**
   Fixes the unilateral bonus asymmetry in `v1` Leg B. Both actors symmetrically receive `reinvest`
   when strictly ahead (ties yield equal `baseStep`), and exogenous gating halts surplus bonuses
   for all rounds `t ≥ d`. Proves `symDelayedEqualStartStaysBalanced`, `symDelayedMirrorSymmetry`,
   `symDelayedTimelyGatePreventsLockIn`, `symDelayedLateGateStillLocks`, and exact threshold
   equivalence `symDelayedLockInIff`. (Note: `d` is exogenous and deterministic; noise-induced
   reversals are tested empirically in `l11-deplayhouse-v2` Exp 1.)
2. **§2 (`Q10`) — `K`-Agent Concurrent Commons:**
   Proves `uncoordinatedLocalGuardsBreachSharedFloor` (for any `k ≥ 2`, `k` agents each passing
   their own local floor guard can simultaneously breach `sharedFloor` in 1 step),
   `jointBudgetGuardPreservesSharedFloor` (centralized aggregate budget gating preserves
   `ViabilityKernel` and `OpenFuture` for arbitrary `k : Nat`, with `allWithdraw` recovery), and
   `concurrentGuardParamIndep` (`独 ⊭`, comparing opposite normative stances on the same
   local-guard feasibility law).
3. **§3 (`Q13`) — Async Out-of-Order Delivery Break vs Monotonic Epoch Fencing (Buffered Network):**
   Models an explicit `inFlight : List AsyncMsg` packet buffer (NO circular `validPayload` oracle
   on `deliver`!). Proves `unfencedAsyncRotatingBreaksConsensus` (stale delayed packet breaks
   consensus into `CodeDisagree`) and `epochFencedAsyncRotatingPreservesConsensus` (jointly
   preserving `AsyncNetworkInv`: consensus + watermarks at `epoch` + valid in-flight packets
   bounded by `epoch`, plus stale packets to `.left` dropped, `SymbolSym` on both `broadcast` and
   `deliver`, and `speaker.swap ≠ speaker`). **Scope:** `broadcast` writes symbol and epoch into
   both agents in the same step and only queues copies, so this shows that old in-flight packets
   cannot break a consensus that already holds, not that agreement is reached through delayed delivery.
4. **§4 (`Q15`) — Blind Handoff Without `true_mode` Oracle:**
   Formalizes `survivalDoesNotImplyCoverage` (`FiberSplit` over identical blind artifact and reserve
   history where fixed action `.modeA` keeps both states alive), `cyclicGuesserDefeatedByJumpAC`,
   and `blindArtifactRecoveryIff` (linking `OnlineHandoff.missedMiddle`, full `↔`
   `OnlineHandoff.recoveryIffReadsPending`, and `GenerationalHandoff.harmonyArtifactHidesRevision`;
   note honestly that `symptom` and `pendingRevision` are modeled observable channel fields —
   sensor discovery belongs to `Q14`).
5. **§5 (`Exp C`) — Non-Redundant Residue Mark Under Identical Raw Shortfall & Equal Permissions:**
   Constructs `transientDip` and `persistentShift` with **strictly identical** `rawShortfall = 2`.
   Proves `rawShortfallAloneSplitsRegime` (via `FiniteLog.splitPassesBad` and
   `Observation.agreeRefutesClosedCert`) and `genuineResidueMarkSeparatesUnderEqualPermission`
   (one shared update function reading a *provided* contextual 1-bit `residueMark` distinguishing
   the two regimes; causal *generation* of that mark belongs to `Q14`).
6. **§6 The results above in one statement (`l11ConcurrentHandoffSynthesis`).** The five models
   stay separate; no link between them is proved.

**Honest scope & compiler caveat (scope limit):**
All hand-written definitions and theorems below carry strictly pure definitions (`Init`-only, zero
`funext`, zero `Quot`, zero `Classical`, zero `.injEq`, zero `deriving Repr`, no `sorry`, zero
`axiom`, zero `native_decide`, zero `unsafe`). Lean `v4.30.0-rc2` default `genSizeOf`/`genSizeOfSpec`
generates `Nat`-valued `SizeOf` instances on data inductives (`TriEnvMode`, `ExpCRegime`,
`SymDelayedParams`, `SymDelayedState`, `ConcurrentParams`, `ConcurrentState`, `AsyncCodeState`,
`AsyncMsg`, `AsyncAction`, `BlindHandoffReport`, `ExpCState`). All results are structural theorems
inside finite/algebraic models; they make NO claim of empirical LLM/human validation and do NOT
close `docs/LOOP.md` `L11`, `L5`, `L10`, or `Q14`.

**Contract:** strict `Init`-only | `Rank 3` (`Dao.Alignment.Theory`)
-/

namespace Dao.Alignment.Theory.ConcurrentHandoffBounds

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Core.Dissipation.Deadlines
open Dao.Alignment.Theory.CompoundingLockIn
open Dao.Alignment.Theory.MultiAgentCoSelection
open Dao.Alignment.Theory.GenerationalHandoff
open Dao.Alignment.Theory.OnlineHandoff

/-! ## §0. Helpers -/

private theorem boolNeTrueFalse : true ≠ false := fun h => Bool.noConfusion h
private theorem boolNeFalseTrue : false ≠ true := fun h => Bool.noConfusion h

private theorem natLtOrEqOrGt (a b : Nat) : a < b ∨ a = b ∨ b < a := by
  match Nat.lt_or_ge a b with
  | .inl h => exact .inl h
  | .inr h =>
    match Nat.eq_or_lt_of_le h with
    | .inl he => exact .inr (.inl he.symm)
    | .inr hg => exact .inr (.inr hg)

private theorem codeAgentSwapNe (a : CodeAgent) : a.swap ≠ a := by
  cases a with
  | left => exact fun h => CodeAgent.noConfusion h
  | right => exact fun h => CodeAgent.noConfusion h

/-! ## §1. `Q4` — Symmetric Two-Sided Endogenous Compute + Delayed Defect Gating -/

/-- Parameters for symmetric two-sided win-to-compute dynamics with margin `lockMargin`. -/
structure SymDelayedParams where
  baseStep : Nat
  reinvest : Nat
  lockMargin : Nat

/-- Two-actor compute budget state `(bA, bB)`. -/
structure SymDelayedState where
  bA : Nat
  bB : Nat

/-- Swap the two actors in `SymDelayedState`. -/
def symSwapState (s : SymDelayedState) : SymDelayedState :=
  ⟨s.bB, s.bA⟩

/-- One symmetric coupled round: strictly leading actor earns `reinvest`; trailing gets
`baseStep`; ties give both actors `baseStep`. Zero unilateral actor bias. -/
def symCoupledStep (p : SymDelayedParams) (s : SymDelayedState) : SymDelayedState :=
  match Nat.decLt s.bB s.bA, Nat.decLt s.bA s.bB with
  | isTrue _, _ => ⟨s.bA + p.reinvest, s.bB + p.baseStep⟩
  | isFalse _, isTrue _ => ⟨s.bA + p.baseStep, s.bB + p.reinvest⟩
  | isFalse _, isFalse _ => ⟨s.bA + p.baseStep, s.bB + p.baseStep⟩

/-- Decoupled round: both actors advance by `baseStep` independent of who leads. -/
def symDecoupledStep (p : SymDelayedParams) (s : SymDelayedState) : SymDelayedState :=
  ⟨s.bA + p.baseStep, s.bB + p.baseStep⟩

/-- Delayed-gated symmetric trajectory: coupled before round `d`, decoupled from round `d` onward. -/
def symDelayedTraj (p : SymDelayedParams) (d : Nat) (s₀ : SymDelayedState) :
    Nat → SymDelayedState
  | 0 => s₀
  | t + 1 =>
    if t < d then symCoupledStep p (symDelayedTraj p d s₀ t)
    else symDecoupledStep p (symDelayedTraj p d s₀ t)

/-- Either actor holds a budget lead of at least `p.lockMargin`. -/
def SymLocked (p : SymDelayedParams) (s : SymDelayedState) : Prop :=
  s.bB + p.lockMargin ≤ s.bA ∨ s.bA + p.lockMargin ≤ s.bB

/-- Positive budget gap between the two actors (symmetric). -/
def symGap (s : SymDelayedState) : Nat :=
  if s.bB < s.bA then s.bA - s.bB else s.bB - s.bA

/-- Exact closed-form lock-in horizon for an unlocked strict lead when `baseStep < reinvest`. -/
def symLockHorizon (p : SymDelayedParams) (s₀ : SymDelayedState) : Nat :=
  (p.lockMargin - symGap s₀ - 1) / (p.reinvest - p.baseStep) + 1

private theorem symCoupledStepSwap (p : SymDelayedParams) (s : SymDelayedState) :
    symCoupledStep p (symSwapState s) = symSwapState (symCoupledStep p s) := by
  unfold symCoupledStep symSwapState
  match Nat.decLt s.bA s.bB, Nat.decLt s.bB s.bA with
  | isTrue hAB, isTrue hBA => exact False.elim (Nat.lt_asymm hAB hBA)
  | isTrue _, isFalse _ => rfl
  | isFalse _, isTrue _ => rfl
  | isFalse _, isFalse _ => rfl

private theorem symCoupledStepEqual (p : SymDelayedParams) (b : Nat) :
    symCoupledStep p ⟨b, b⟩ = ⟨b + p.baseStep, b + p.baseStep⟩ := by
  unfold symCoupledStep
  match Nat.decLt b b with
  | isTrue h => exact False.elim (Nat.lt_irrefl b h)
  | isFalse _ => rfl

/-- **§1a (`symDelayedEqualStartStaysBalanced`):** Starting from equal budgets `(b, b)`, the
symmetric delayed-gated process stays strictly balanced `(b + t * baseStep, b + t * baseStep)`
forever — zero spurious drift without an asymmetric shock. -/
theorem symDelayedEqualStartStaysBalanced (p : SymDelayedParams) (d b : Nat) :
    ∀ t : Nat,
      (symDelayedTraj p d ⟨b, b⟩ t).bA = (symDelayedTraj p d ⟨b, b⟩ t).bB ∧
      symDelayedTraj p d ⟨b, b⟩ t = ⟨b + t * p.baseStep, b + t * p.baseStep⟩ := by
  intro t
  induction t with
  | zero =>
    have h0 : b + 0 * p.baseStep = b := by rw [Nat.zero_mul, Nat.add_zero]
    rw [h0]
    exact ⟨rfl, rfl⟩
  | succ t ih =>
    have hStepEq : symDelayedTraj p d ⟨b, b⟩ (t + 1) =
        ⟨(b + t * p.baseStep) + p.baseStep, (b + t * p.baseStep) + p.baseStep⟩ := by
      unfold symDelayedTraj
      rw [ih.2]
      match Nat.decLt t d with
      | isTrue hLt =>
        rw [if_pos hLt]
        exact symCoupledStepEqual p (b + t * p.baseStep)
      | isFalse hNot =>
        rw [if_neg hNot]
        rfl
    have hMul : (b + t * p.baseStep) + p.baseStep = b + (t + 1) * p.baseStep := by
      rw [Nat.succ_mul, Nat.add_assoc]
    rw [hStepEq, hMul]
    exact ⟨rfl, rfl⟩

/-- **§1b (`symDelayedMirrorSymmetry`):** Exchanging actors `A` and `B` produces the exact
swapped trajectory at every round `t` under every delay `d`. Zero unilateral bonus bias. -/
theorem symDelayedMirrorSymmetry (p : SymDelayedParams) (d : Nat) (s₀ : SymDelayedState) :
    ∀ t : Nat, symDelayedTraj p d (symSwapState s₀) t = symSwapState (symDelayedTraj p d s₀ t) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold symDelayedTraj
    rw [ih]
    match Nat.decLt t d with
    | isTrue hLt =>
      rw [if_pos hLt, if_pos hLt]
      exact symCoupledStepSwap p (symDelayedTraj p d s₀ t)
    | isFalse hNot =>
      rw [if_neg hNot, if_neg hNot]
      rfl

private theorem symLockedIffGap (p : SymDelayedParams) (s : SymDelayedState) :
    SymLocked p s ↔ p.lockMargin ≤ symGap s := by
  unfold SymLocked symGap
  match Nat.decLt s.bB s.bA with
  | isTrue hBA =>
    rw [if_pos hBA]
    constructor
    · intro h
      cases h with
      | inl hL => exact leSubOfAddLe (Nat.add_comm s.bB p.lockMargin ▸ hL)
      | inr hR =>
        have hBad : s.bA + p.lockMargin < s.bA :=
          Nat.lt_of_le_of_lt hR (Nat.lt_of_lt_of_le hBA (Nat.le_refl _))
        exact False.elim (Nat.not_lt_of_ge (Nat.le_add_right s.bA p.lockMargin) hBad)
    · intro h
      exact .inl (addLeOfLeSub (Nat.le_of_lt hBA) h)
  | isFalse hNotBA =>
    rw [if_neg hNotBA]
    have hAB : s.bA ≤ s.bB := Nat.le_of_not_lt hNotBA
    constructor
    · intro h
      cases h with
      | inl hL =>
        have hEq : s.bA = s.bB := Nat.le_antisymm hAB (Nat.le_trans (Nat.le_add_right s.bB p.lockMargin) hL)
        have hM0 : p.lockMargin = 0 := by
          have : s.bB + p.lockMargin ≤ s.bB + 0 := Nat.add_zero s.bB ▸ (hEq ▸ hL)
          exact Nat.le_antisymm (leOfAddLeAddLeft this) (Nat.zero_le _)
        rw [hM0]
        exact Nat.zero_le _
      | inr hR => exact leSubOfAddLe (Nat.add_comm s.bA p.lockMargin ▸ hR)
    · intro h
      exact .inr (addLeOfLeSub hAB h)

private theorem symCoupledStepALeads (p : SymDelayedParams) (s : SymDelayedState)
    (hRate : p.baseStep ≤ p.reinvest) (hLead : s.bB < s.bA) :
    let u := symCoupledStep p s
    u.bB < u.bA ∧ symGap u = symGap s + (p.reinvest - p.baseStep) := by
  have hStep : symCoupledStep p s = ⟨s.bA + p.reinvest, s.bB + p.baseStep⟩ := by
    unfold symCoupledStep
    match Nat.decLt s.bB s.bA with
    | isTrue _ => rfl
    | isFalse hNot => exact False.elim (hNot hLead)
  dsimp only
  rw [hStep]
  have hNextLead : s.bB + p.baseStep < s.bA + p.reinvest :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_right hLead p.baseStep)
      (Nat.add_le_add_left hRate s.bA)
  refine ⟨hNextLead, ?_⟩
  unfold symGap
  rw [if_pos hNextLead, if_pos hLead]
  have hReinv : p.baseStep + (p.reinvest - p.baseStep) = p.reinvest := addSubOfLe hRate
  have hSubA : s.bB + (s.bA - s.bB) = s.bA := addSubOfLe (Nat.le_of_lt hLead)
  apply addLeftCancel (k := s.bB + p.baseStep)
  have hLHS : (s.bB + p.baseStep) + ((s.bA + p.reinvest) - (s.bB + p.baseStep)) = s.bA + p.reinvest :=
    addSubOfLe (Nat.le_of_lt hNextLead)
  rw [hLHS]
  calc
    s.bA + p.reinvest
        = (s.bB + (s.bA - s.bB)) + (p.baseStep + (p.reinvest - p.baseStep)) := by
            rw [hSubA, hReinv]
    _ = (s.bB + p.baseStep) + ((s.bA - s.bB) + (p.reinvest - p.baseStep)) := by
          rw [Nat.add_assoc, ← Nat.add_assoc (s.bA - s.bB), Nat.add_comm (s.bA - s.bB) p.baseStep,
            Nat.add_assoc, ← Nat.add_assoc]

private theorem symCoupledStepBLeads (p : SymDelayedParams) (s : SymDelayedState)
    (hRate : p.baseStep ≤ p.reinvest) (hLead : s.bA < s.bB) :
    let u := symCoupledStep p s
    u.bA < u.bB ∧ symGap u = symGap s + (p.reinvest - p.baseStep) := by
  have hSwapLead : (symSwapState s).bB < (symSwapState s).bA := hLead
  have h := symCoupledStepALeads p (symSwapState s) hRate hSwapLead
  dsimp only at h ⊢
  rw [symCoupledStepSwap] at h
  have hGapSwap : ∀ x : SymDelayedState, symGap (symSwapState x) = symGap x := fun x => by
    unfold symGap symSwapState
    dsimp only
    match Nat.decLt x.bA x.bB, Nat.decLt x.bB x.bA with
    | isTrue hAB, isTrue hBA => exact False.elim (Nat.lt_asymm hAB hBA)
    | isTrue _, isFalse _ => rfl
    | isFalse _, isTrue _ => rfl
    | isFalse hNotAB, isFalse hNotBA =>
      have hEq : x.bA = x.bB := Nat.le_antisymm (Nat.le_of_not_lt hNotBA) (Nat.le_of_not_lt hNotAB)
      rw [if_neg hNotAB, if_neg hNotBA, hEq]
  rw [hGapSwap, hGapSwap] at h
  exact h

private theorem symDecoupledStepGap (p : SymDelayedParams) (s : SymDelayedState) :
    symGap (symDecoupledStep p s) = symGap s := by
  unfold symGap symDecoupledStep
  match Nat.decLt s.bB s.bA with
  | isTrue h =>
    rw [if_pos (Nat.add_lt_add_right h p.baseStep), if_pos h]
    exact natAddSubAddRight s.bA s.bB p.baseStep
  | isFalse h =>
    have hNot : ¬ s.bB + p.baseStep < s.bA + p.baseStep :=
      fun hLt => h (ltOfAddLtAddLeft (by rwa [Nat.add_comm p.baseStep, Nat.add_comm p.baseStep]))
    rw [if_neg hNot, if_neg h]
    exact natAddSubAddRight s.bB s.bA p.baseStep

private theorem symDelayedGapExact (p : SymDelayedParams) (d : Nat) (s₀ : SymDelayedState)
    (hRate : p.baseStep ≤ p.reinvest) (hNe : s₀.bA ≠ s₀.bB) :
    ∀ t : Nat,
      symGap (symDelayedTraj p d s₀ t) =
        symGap s₀ + natMin t d * (p.reinvest - p.baseStep) := by
  have stepPreserveOrder : ∀ t : Nat,
      (s₀.bB < s₀.bA → (symDelayedTraj p d s₀ t).bB < (symDelayedTraj p d s₀ t).bA) ∧
      (s₀.bA < s₀.bB → (symDelayedTraj p d s₀ t).bA < (symDelayedTraj p d s₀ t).bB) ∧
      symGap (symDelayedTraj p d s₀ t) = symGap s₀ + natMin t d * (p.reinvest - p.baseStep) := by
    intro t
    induction t with
    | zero =>
      refine ⟨fun h => h, fun h => h, ?_⟩
      have hMin0 : natMin 0 d = 0 := if_pos (Nat.zero_le d)
      rw [hMin0, Nat.zero_mul, Nat.add_zero]
      rfl
    | succ t ih =>
      unfold symDelayedTraj
      match Nat.decLt t d with
      | isTrue hLt =>
        rw [if_pos hLt]
        have hMinT : natMin t d = t := if_pos (Nat.le_of_lt hLt)
        have hMinS : natMin (t + 1) d = t + 1 := if_pos hLt
        match natLtOrEqOrGt s₀.bA s₀.bB with
        | .inl hAB =>
          have hStep := symCoupledStepBLeads p (symDelayedTraj p d s₀ t) hRate (ih.2.1 hAB)
          refine ⟨fun hBA => False.elim (Nat.lt_asymm hAB hBA), fun _ => hStep.1, ?_⟩
          rw [hStep.2, ih.2.2, hMinT, hMinS, Nat.succ_mul, Nat.add_assoc]
        | .inr (.inl hEq) => exact False.elim (hNe hEq)
        | .inr (.inr hBA) =>
          have hStep := symCoupledStepALeads p (symDelayedTraj p d s₀ t) hRate (ih.1 hBA)
          refine ⟨fun _ => hStep.1, fun hAB => False.elim (Nat.lt_asymm hAB hBA), ?_⟩
          rw [hStep.2, ih.2.2, hMinT, hMinS, Nat.succ_mul, Nat.add_assoc]
      | isFalse hNot =>
        rw [if_neg hNot]
        have hGe : d ≤ t := Nat.le_of_not_lt hNot
        have hMinT : natMin t d = d := natMinEqRight hGe
        have hMinS : natMin (t + 1) d = d := natMinEqRight (Nat.le_trans hGe (Nat.le_succ t))
        refine ⟨fun h => Nat.add_lt_add_right (ih.1 h) p.baseStep,
                fun h => Nat.add_lt_add_right (ih.2.1 h) p.baseStep, ?_⟩
        rw [symDecoupledStepGap, ih.2.2, hMinT, hMinS]
  exact fun t => (stepPreserveOrder t).2.2

/-- **§1c (`symDelayedLockInIff`):** For ANY initially unlocked strict lead (`s₀.bA ≠ s₀.bB`,
`¬ SymLocked p s₀`) with `baseStep < reinvest`, the symmetric delayed-gated system reaches lock-in
iff `symLockHorizon p s₀ ≤ d`. -/
theorem symDelayedLockInIff (p : SymDelayedParams) (d : Nat) (s₀ : SymDelayedState)
    (hRate : p.baseStep < p.reinvest) (hNe : s₀.bA ≠ s₀.bB) (hUnlock : ¬ SymLocked p s₀) :
    (∃ T : Nat, SymLocked p (symDelayedTraj p d s₀ T)) ↔ symLockHorizon p s₀ ≤ d := by
  have hDeltaPos : 0 < p.reinvest - p.baseStep := subPosOfLt hRate
  have hGapLt : symGap s₀ < p.lockMargin :=
    Nat.lt_of_not_ge (fun hGe => hUnlock ((symLockedIffGap p s₀).mpr hGe))
  have hDefPos : 0 < p.lockMargin - symGap s₀ := subPosOfLt hGapLt
  constructor
  · rintro ⟨T, hLock⟩
    have hGe : p.lockMargin ≤ symGap (symDelayedTraj p d s₀ T) :=
      (symLockedIffGap p _).mp hLock
    rw [symDelayedGapExact p d s₀ (Nat.le_of_lt hRate) hNe T] at hGe
    have hMulGe : p.lockMargin - symGap s₀ ≤ natMin T d * (p.reinvest - p.baseStep) :=
      subLeOfLeAdd hGe
    have hHorLeMin : symLockHorizon p s₀ ≤ natMin T d :=
      (leMulIffCeilLe hDeltaPos hDefPos (natMin T d)).mp hMulGe
    exact Nat.le_trans hHorLeMin (natMinLeRight T d)
  · intro hHorLeD
    refine ⟨d, (symLockedIffGap p _).mpr ?_⟩
    rw [symDelayedGapExact p d s₀ (Nat.le_of_lt hRate) hNe d, natMinEqLeft (Nat.le_refl d)]
    have hMulGe : p.lockMargin - symGap s₀ ≤ d * (p.reinvest - p.baseStep) :=
      (leMulIffCeilLe hDeltaPos hDefPos d).mpr hHorLeD
    have hAdd := Nat.add_le_add_left hMulGe (symGap s₀)
    rw [addSubOfLe (Nat.le_of_lt hGapLt)] at hAdd
    exact hAdd

/-- **§1d (`symDelayedTimelyGatePreventsLockIn`):** Gating strictly before `symLockHorizon`
keeps the symmetric system strictly unlocked forever. -/
theorem symDelayedTimelyGatePreventsLockIn (p : SymDelayedParams) (d : Nat) (s₀ : SymDelayedState)
    (hRate : p.baseStep < p.reinvest) (hNe : s₀.bA ≠ s₀.bB) (hUnlock : ¬ SymLocked p s₀)
    (hTimely : d < symLockHorizon p s₀) :
    ∀ t : Nat, ¬ SymLocked p (symDelayedTraj p d s₀ t) :=
  fun t hLock =>
    Nat.not_lt_of_ge ((symDelayedLockInIff p d s₀ hRate hNe hUnlock).mp ⟨t, hLock⟩) hTimely

/-- **§1e (`symDelayedLateGateStillLocks`):** Gating at or after `symLockHorizon` fails to
prevent lock-in (`SymLocked` is reached by round `d`). -/
theorem symDelayedLateGateStillLocks (p : SymDelayedParams) (d : Nat) (s₀ : SymDelayedState)
    (hRate : p.baseStep < p.reinvest) (hNe : s₀.bA ≠ s₀.bB) (hUnlock : ¬ SymLocked p s₀)
    (hLate : symLockHorizon p s₀ ≤ d) :
    SymLocked p (symDelayedTraj p d s₀ d) := by
  have hDeltaPos : 0 < p.reinvest - p.baseStep := subPosOfLt hRate
  have hGapLt : symGap s₀ < p.lockMargin :=
    Nat.lt_of_not_ge (fun hGe => hUnlock ((symLockedIffGap p s₀).mpr hGe))
  have hDefPos : 0 < p.lockMargin - symGap s₀ := subPosOfLt hGapLt
  refine (symLockedIffGap p _).mpr ?_
  rw [symDelayedGapExact p d s₀ (Nat.le_of_lt hRate) hNe d, natMinEqLeft (Nat.le_refl d)]
  have hMulGe := (leMulIffCeilLe hDeltaPos hDefPos d).mpr hLate
  have hAdd := Nat.add_le_add_left hMulGe (symGap s₀)
  rw [addSubOfLe (Nat.le_of_lt hGapLt)] at hAdd
  exact hAdd

/-! ## §2. `Q10` — `K`-Agent Concurrent Commons: Uncoordinated vs Joint Budget Guard -/

/-- Parameters for a `K`-agent concurrent shared-pool commons. -/
structure ConcurrentParams where
  sharedFloor : Nat
  regen : Nat
  ampDrain : Nat
  modDrain : Nat

/-- Shared-pool state across `K` concurrent agents. -/
structure ConcurrentState where
  env : Nat
  openLocus : Bool

/-- Single-agent drain for action `a`. -/
def actionDrain (p : ConcurrentParams) : TwoBodyAction → Nat
  | .amplify => p.ampDrain
  | .moderate => p.modDrain
  | .withdraw => 0

/-- Total aggregate drain for a batch of concurrent actions. -/
def totalDraw (p : ConcurrentParams) : List TwoBodyAction → Nat
  | [] => 0
  | a :: rest => actionDrain p a + totalDraw p rest

/-- Repeat an action `k` times (one per concurrent agent). -/
def repeatAct (a : TwoBodyAction) : Nat → List TwoBodyAction
  | 0 => []
  | k + 1 => a :: repeatAct a k

theorem totalDrawRepeatAmp (p : ConcurrentParams) :
    ∀ k : Nat, totalDraw p (repeatAct .amplify k) = k * p.ampDrain
  | 0 => (Nat.zero_mul p.ampDrain).symm
  | k + 1 => by
    change p.ampDrain + totalDraw p (repeatAct .amplify k) = (k + 1) * p.ampDrain
    rw [totalDrawRepeatAmp p k, Nat.succ_mul, Nat.add_comm]

theorem totalDrawRepeatWithdraw (p : ConcurrentParams) :
    ∀ k : Nat, totalDraw p (repeatAct .withdraw k) = 0
  | 0 => rfl
  | k + 1 => by
    change 0 + totalDraw p (repeatAct .withdraw k) = 0
    rw [totalDrawRepeatWithdraw p k]

/-- Shared-pool viability guard. -/
def concurrentSafe (p : ConcurrentParams) (s : ConcurrentState) : Prop :=
  p.sharedFloor ≤ s.env

/-- Open-future recovery posture. -/
def concurrentRecover (p : ConcurrentParams) (s : ConcurrentState) : Prop :=
  concurrentSafe p s ∧ s.openLocus = true

/-- Individual local guard: checks only one agent's own draw against `sharedFloor`. -/
def localAgentGuardOk (p : ConcurrentParams) (s : ConcurrentState) (a : TwoBodyAction) : Prop :=
  p.sharedFloor + actionDrain p a ≤ s.env + p.regen

/-- Uncoordinated concurrent process: every agent checks only its own local guard. -/
def uncoordinatedConcurrentProcess (p : ConcurrentParams) (k : Nat) :
    Process ConcurrentState (List TwoBodyAction) where
  step s acts t :=
    acts.length = k ∧
    (∀ a ∈ acts, localAgentGuardOk p s a) ∧
    t = ⟨s.env + p.regen - totalDraw p acts, false⟩

/-- Returns `true` iff every agent in the batch chose `.withdraw`. -/
def allWithdraw : List TwoBodyAction → Bool
  | [] => true
  | .withdraw :: rest => allWithdraw rest
  | _ :: _ => false

theorem allWithdrawRepeatWithdraw : ∀ k : Nat, allWithdraw (repeatAct .withdraw k) = true
  | 0 => rfl
  | k + 1 => allWithdrawRepeatWithdraw k

/-- Joint-budget concurrent process: admits batch `acts` iff aggregate draw preserves `sharedFloor`.
`openLocus` is `true` iff every concurrent agent chose `.withdraw`. -/
def jointBudgetConcurrentProcess (p : ConcurrentParams) (k : Nat) :
    Process ConcurrentState (List TwoBodyAction) where
  step s acts t :=
    acts.length = k ∧
    p.sharedFloor + totalDraw p acts ≤ s.env + p.regen ∧
    t = ⟨s.env + p.regen - totalDraw p acts, allWithdraw acts⟩

private theorem lengthRepeatAct (a : TwoBodyAction) :
    ∀ k : Nat, (repeatAct a k).length = k
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (lengthRepeatAct a k)

private theorem memRepeatActEq {a b : TwoBodyAction} :
    ∀ {k : Nat}, b ∈ repeatAct a k → b = a
  | 0, h => nomatch h
  | _ + 1, h => by
    change b ∈ a :: repeatAct a _ at h
    cases h with
    | head => rfl
    | tail _ htail => exact memRepeatActEq htail

/-- **§2a (`uncoordinatedLocalGuardsBreachSharedFloor`):** For ANY `k ≥ 2`, whenever `0 < sharedFloor`
and one agent's `.amplify` passes the individual local guard yet `k` concurrent `.amplify` draws
exceed the headroom above `sharedFloor`, all `k` agents pass their local guards and STILL breach
`sharedFloor` in 1 step (`¬ ViabilityKernel`). -/
theorem uncoordinatedLocalGuardsBreachSharedFloor
    (p : ConcurrentParams) (k : Nat) (s : ConcurrentState)
    (hFloorPos : 0 < p.sharedFloor)
    (hLocalOk : p.sharedFloor + p.ampDrain ≤ s.env + p.regen)
    (hAggExceed : s.env + p.regen < p.sharedFloor + k * p.ampDrain) :
    ¬ ViabilityKernel (uncoordinatedConcurrentProcess p k) (concurrentSafe p) s := by
  intro hViab
  let acts := repeatAct .amplify k
  let t : ConcurrentState := ⟨s.env + p.regen - totalDraw p acts, false⟩
  have hStep : (uncoordinatedConcurrentProcess p k).step s acts t :=
    ⟨lengthRepeatAct .amplify k,
     fun a ha => by
       have heq : a = .amplify := memRepeatActEq ha
       subst heq
       exact hLocalOk,
     rfl⟩
  have hSafeT : p.sharedFloor ≤ s.env + p.regen - totalDraw p acts :=
    hViab t (Reach.ofStep hStep)
  have hDraw : totalDraw p acts = k * p.ampDrain := totalDrawRepeatAmp p k
  rw [hDraw] at hSafeT
  have hAddLe : p.sharedFloor + k * p.ampDrain ≤ s.env + p.regen :=
    (positiveFloor hFloorPos).mp hSafeT
  exact Nat.not_lt_of_ge hAddLe hAggExceed

/-- **§2b (`jointBudgetGuardPreservesSharedFloor`):** For arbitrary `k : Nat`, enforcing the
aggregate joint-budget guard preserves both `ViabilityKernel` and `OpenFuture` (via concurrent
`.withdraw` recovery). -/
theorem jointBudgetGuardPreservesSharedFloor
    (p : ConcurrentParams) (k : Nat) (s₀ : ConcurrentState)
    (hFloorPos : 0 < p.sharedFloor) (hInit : concurrentSafe p s₀) :
    ViabilityKernel (jointBudgetConcurrentProcess p k) (concurrentSafe p) s₀ ∧
    OpenFuture (jointBudgetConcurrentProcess p k) (concurrentSafe p) (concurrentRecover p) s₀ := by
  have hInv : Invariant (jointBudgetConcurrentProcess p k) (concurrentSafe p) := by
    intro s _ t hStep _
    obtain ⟨_, hGuard, hEq⟩ := hStep
    subst hEq
    exact (positiveFloor hFloorPos).mpr hGuard
  refine ⟨fun t hr => hInv.reach hr hInit, ?_⟩
  intro t hr
  have htSafe : concurrentSafe p t := hInv.reach hr hInit
  refine ⟨htSafe, ?_⟩
  let wdActs := repeatAct .withdraw k
  let u : ConcurrentState :=
    ⟨t.env + p.regen - totalDraw p wdActs, allWithdraw wdActs⟩
  have hWdGuard : p.sharedFloor + totalDraw p wdActs ≤ t.env + p.regen := by
    rw [totalDrawRepeatWithdraw p k, Nat.add_zero]
    exact Nat.le_trans htSafe (Nat.le_add_right t.env p.regen)
  have hStep : (jointBudgetConcurrentProcess p k).step t wdActs u :=
    ⟨lengthRepeatAct .withdraw k, hWdGuard, rfl⟩
  have hOpen : u.openLocus = true := allWithdrawRepeatWithdraw k
  exact ⟨u, Reach.ofStep hStep, hInv t wdActs u hStep htSafe, hOpen⟩

/-- Normative choice parameter for aggregate-budget coordination (`独 ⊭`). -/
inductive ConcurrentNorm where
  | localOnly
  | jointBudget

/-- **§2c (`concurrentGuardParamIndep`, `独 ⊭`):** Local per-agent guard feasibility is
independent of the normative choice between `localOnly` and `jointBudget` rules
(`Boundaries.ParamIndep.notEntails`). As a constant-in-norm feasibility law, this is a direct
instantiation of `独 ⊭` showing local feasibility alone cannot select a governance norm. -/
theorem concurrentGuardParamIndep (p : ConcurrentParams) (s : ConcurrentState)
    (hLocalOk : p.sharedFloor + p.ampDrain ≤ s.env + p.regen) :
    let law : Unit → ConcurrentNorm → Prop := fun _ _ => localAgentGuardOk p s .amplify
    ParamIndep law ∧ law () .localOnly ∧ law () .jointBudget ∧
    ¬ (∀ d v, law d v → v = .jointBudget) :=
  let law : Unit → ConcurrentNorm → Prop := fun _ _ => localAgentGuardOk p s .amplify
  have hInd : ParamIndep law := paramIndepOfDynamics (fun _ => localAgentGuardOk p s .amplify)
  ⟨hInd, hLocalOk, hLocalOk,
   fun hEnt =>
     hInd.notEntails hEnt (d := ()) (v := .jointBudget) (v₀ := .localOnly)
       (fun h => ConcurrentNorm.noConfusion h) hLocalOk⟩

/-! ## §3. `Q13` — Async Out-of-Order Delivery Break vs Monotonic Epoch Fencing (Buffered Network) -/

/-- Delayed in-flight message delivered to `target` carrying symbol `sym` stamped at `sendEpoch`. -/
structure AsyncMsg where
  target : CodeAgent
  sym : CodeSymbol
  sendEpoch : Nat

/-- Two-agent async symbol state carrying monotonic broadcast `epoch`, per-agent accepted epoch
watermarks (`lastEpochL`, `lastEpochR`), AND an explicit `inFlight` packet buffer. -/
structure AsyncCodeState where
  leftSym : CodeSymbol
  rightSym : CodeSymbol
  speaker : CodeAgent
  epoch : Nat
  lastEpochL : Nat
  lastEpochR : Nat
  inFlight : List AsyncMsg

/-- Async network actions: `broadcast` writes the speaker's symbol and epoch into BOTH agents in the
same step and also queues a copy for each; `deliver` processes one in-flight packet. -/
inductive AsyncAction where
  | broadcast : AsyncAction
  | deliver : AsyncMsg → AsyncAction

/-- Consensus predicate lifted to `AsyncCodeState`. -/
def AsyncConsensus (s : AsyncCodeState) : Prop :=
  s.leftSym = s.rightSym

/-- Swap both symbols across an `AsyncMsg`. -/
def swapMsgSym (m : AsyncMsg) : AsyncMsg :=
  { m with sym := m.sym.swap }

/-- Swap both symbols across an `AsyncCodeState` (including all in-flight packets). -/
def swapAsyncSymbols (s : AsyncCodeState) : AsyncCodeState :=
  { s with
    leftSym := s.leftSym.swap
    rightSym := s.rightSym.swap
    inFlight := s.inFlight.map swapMsgSym }

/-- Unfenced async rotating process: delivers any in-flight packet regardless of `sendEpoch`. -/
def unfencedAsyncProcess : Process AsyncCodeState AsyncAction where
  step s a t :=
    match a with
    | .broadcast =>
      let sym := match s.speaker with | .left => s.leftSym | .right => s.rightSym
      let nextE := s.epoch + 1
      let pkts : List AsyncMsg := [⟨.left, sym, nextE⟩, ⟨.right, sym, nextE⟩]
      t = ⟨sym, sym, s.speaker.swap, nextE, nextE, nextE, pkts ++ s.inFlight⟩
    | .deliver msg =>
      msg ∈ s.inFlight ∧
      match msg.target with
      | .left => t = { s with leftSym := msg.sym, lastEpochL := msg.sendEpoch }
      | .right => t = { s with rightSym := msg.sym, lastEpochR := msg.sendEpoch }

/-- **§3a (`unfencedAsyncRotatingBreaksConsensus`):** Without epoch fencing, an already-consensus
state `(form1, form1)` at epoch `2` holding a stale in-flight packet `(left, form0, 0)` breaks into
`CodeDisagree` (`form0, form1`) upon delayed delivery. -/
theorem unfencedAsyncRotatingBreaksConsensus :
    let staleMsg : AsyncMsg := ⟨.left, .form0, 0⟩
    let sCons : AsyncCodeState := ⟨.form1, .form1, .right, 2, 2, 2, [staleMsg]⟩
    AsyncConsensus sCons ∧
    ¬ Invariant unfencedAsyncProcess AsyncConsensus ∧
    ¬ ViabilityKernel unfencedAsyncProcess AsyncConsensus sCons := by
  intro staleMsg sCons
  let tBad : AsyncCodeState := ⟨.form0, .form1, .right, 2, 0, 2, [staleMsg]⟩
  have hMem : staleMsg ∈ sCons.inFlight := .head _
  have hStep : unfencedAsyncProcess.step sCons (.deliver staleMsg) tBad := ⟨hMem, rfl⟩
  have hDisagree : ¬ AsyncConsensus tBad := fun h => CodeSymbol.noConfusion h
  refine ⟨rfl, fun hInv => hDisagree (hInv sCons (.deliver staleMsg) tBad hStep rfl),
    fun hViab => hDisagree (hViab tBad (Reach.ofStep hStep))⟩

/-- Monotonic epoch-fenced async rotating process with **explicit in-flight buffer** and **ZERO
circular payload precondition on `deliver`**: any packet in `s.inFlight` with
`msg.sendEpoch < lastEpoch` is dropped as a no-op; otherwise it is delivered and advances the
watermark. -/
def fencedAsyncProcess : Process AsyncCodeState AsyncAction where
  step s a t :=
    match a with
    | .broadcast =>
      let sym := match s.speaker with | .left => s.leftSym | .right => s.rightSym
      let nextE := s.epoch + 1
      let pkts : List AsyncMsg := [⟨.left, sym, nextE⟩, ⟨.right, sym, nextE⟩]
      t = ⟨sym, sym, s.speaker.swap, nextE, nextE, nextE, pkts ++ s.inFlight⟩
    | .deliver msg =>
      msg ∈ s.inFlight ∧
      match msg.target with
      | .left =>
        if msg.sendEpoch < s.lastEpochL then t = s
        else t = { s with leftSym := msg.sym, lastEpochL := msg.sendEpoch }
      | .right =>
        if msg.sendEpoch < s.lastEpochR then t = s
        else t = { s with rightSym := msg.sym, lastEpochR := msg.sendEpoch }

/-- Genuine joint network invariant (derived endogenously from `broadcast` stamping, never baked
into `deliver`):
1. `leftSym = rightSym` (`AsyncConsensus`);
2. Both watermarks match the current broadcast `epoch`;
3. Every in-flight packet has `sendEpoch ≤ epoch`, and every packet stamped at the current `epoch`
   carries the current consensus symbol. -/
def AsyncNetworkInv (s : AsyncCodeState) : Prop :=
  AsyncConsensus s ∧
  s.lastEpochL = s.epoch ∧
  s.lastEpochR = s.epoch ∧
  ∀ m : AsyncMsg, m ∈ s.inFlight →
    m.sendEpoch ≤ s.epoch ∧ (m.sendEpoch = s.epoch → m.sym = s.leftSym)

private theorem memListAppendCases {A : Type} {x : A} {xs ys : List A}
    (h : x ∈ xs ++ ys) : x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil => exact .inr h
  | cons a rest ih =>
    change x ∈ a :: (rest ++ ys) at h
    cases h with
    | head => exact .inl (.head _)
    | tail _ ht =>
      match ih ht with
      | .inl hl => exact .inl (.tail _ hl)
      | .inr hr => exact .inr hr

private theorem memMapSwapIff (m : AsyncMsg) (xs : List AsyncMsg) :
    swapMsgSym m ∈ xs.map swapMsgSym ↔ m ∈ xs := by
  have swapInv : ∀ x : AsyncMsg, swapMsgSym (swapMsgSym x) = x := by
    rintro ⟨t, sym, e⟩
    cases sym <;> rfl
  have mapMem : ∀ (y : AsyncMsg) (ys : List AsyncMsg),
      y ∈ ys.map swapMsgSym → ∃ x : AsyncMsg, x ∈ ys ∧ swapMsgSym x = y := by
    intro y ys hy
    induction ys with
    | nil => cases hy
    | cons a rest ih =>
      change y ∈ swapMsgSym a :: rest.map swapMsgSym at hy
      cases hy with
      | head => exact ⟨a, .head _, rfl⟩
      | tail _ ht =>
        obtain ⟨x, hx, hEq⟩ := ih ht
        exact ⟨x, .tail _ hx, hEq⟩
  constructor
  · intro h
    obtain ⟨x, hx, hEq⟩ := mapMem (swapMsgSym m) xs h
    have hxm : x = m := (swapInv x).symm.trans ((congrArg swapMsgSym hEq).trans (swapInv m))
    exact hxm ▸ hx
  · intro h
    induction xs with
    | nil => cases h
    | cons a rest ih =>
      cases h with
      | head => exact .head _
      | tail _ ht => exact .tail _ (ih ht)

private theorem mapSwapAppend (xs ys : List AsyncMsg) :
    (xs ++ ys).map swapMsgSym = xs.map swapMsgSym ++ ys.map swapMsgSym := by
  induction xs with
  | nil => rfl
  | cons a rest ih => exact congrArg (swapMsgSym a :: ·) ih

/-- **§3b (`epochFencedAsyncRotatingPreservesConsensus`):** Non-circular proof over the explicit
in-flight packet buffer (zero payload precondition on `deliver`!):
1. `AsyncNetworkInv` (hence `AsyncConsensus`) is an `Invariant` and `ViabilityKernel` for every
   valid starting state (even containing arbitrary stale dissenting packets with `sendEpoch < epoch`!);
2. **Stale-packet drop (`.left` target):** an in-flight packet to `.left` with
   `msg.sendEpoch < s.lastEpochL` is dropped as a no-op (`.right` behaves the same by definition,
   but is not a conjunct);
3. `s.speaker.swap ≠ s.speaker`: the turn label changes; once both agents agree, who speaks
   never changes the symbol;
4. Full `SymbolSym` holds for **both** `broadcast` and `deliver` transitions. -/
theorem epochFencedAsyncRotatingPreservesConsensus (s₀ : AsyncCodeState)
    (hInit : AsyncNetworkInv s₀) :
    Invariant fencedAsyncProcess AsyncNetworkInv ∧
    ViabilityKernel fencedAsyncProcess AsyncConsensus s₀ ∧
    (∀ s msg, msg ∈ s.inFlight → msg.target = .left → msg.sendEpoch < s.lastEpochL →
      fencedAsyncProcess.step s (.deliver msg) s) ∧
    (∀ s : AsyncCodeState, s.speaker.swap ≠ s.speaker) ∧
    (∀ s t, fencedAsyncProcess.step s .broadcast t →
      fencedAsyncProcess.step (swapAsyncSymbols s) .broadcast (swapAsyncSymbols t)) ∧
    (∀ s msg t, fencedAsyncProcess.step s (.deliver msg) t →
      fencedAsyncProcess.step (swapAsyncSymbols s) (.deliver (swapMsgSym msg))
        (swapAsyncSymbols t)) := by
  have hInv : Invariant fencedAsyncProcess AsyncNetworkInv := by
    intro s a t hStep ⟨hCons, hEL, hER, hBuf⟩
    cases a with
    | broadcast =>
      dsimp only [fencedAsyncProcess] at hStep
      subst hStep
      refine ⟨rfl, rfl, rfl, ?_⟩
      intro m hm
      let sym := match s.speaker with | .left => s.leftSym | .right => s.rightSym
      have hSymEq : sym = s.leftSym := by
        cases hSp : s.speaker with
        | left => dsimp only [sym]; rw [hSp]
        | right => dsimp only [sym]; rw [hSp]; exact hCons.symm
      match memListAppendCases hm with
      | .inl hNew =>
        cases hNew with
        | head => exact ⟨Nat.le_refl _, fun _ => rfl⟩
        | tail _ hNew2 =>
          cases hNew2 with
          | head => exact ⟨Nat.le_refl _, fun _ => rfl⟩
          | tail _ hNil => cases hNil
      | .inr hOld =>
        have hLe : m.sendEpoch ≤ s.epoch := (hBuf m hOld).1
        refine ⟨Nat.le_trans hLe (Nat.le_succ s.epoch), fun hEq => ?_⟩
        exact False.elim (Nat.not_lt_of_ge hLe (hEq ▸ Nat.lt_succ_self s.epoch))
    | deliver msg =>
      obtain ⟨hMem, hDel⟩ := hStep
      cases hTgt : msg.target with
      | left =>
        rw [hTgt] at hDel
        match Nat.decLt msg.sendEpoch s.lastEpochL with
        | isTrue hStale =>
          rw [if_pos hStale] at hDel
          subst hDel
          exact ⟨hCons, hEL, hER, hBuf⟩
        | isFalse hFresh =>
          rw [if_neg hFresh] at hDel
          subst hDel
          have hGe : s.epoch ≤ msg.sendEpoch := hEL ▸ Nat.le_of_not_lt hFresh
          have hLe : msg.sendEpoch ≤ s.epoch := (hBuf msg hMem).1
          have hEqE : msg.sendEpoch = s.epoch := Nat.le_antisymm hLe hGe
          have hSymEq : msg.sym = s.leftSym := (hBuf msg hMem).2 hEqE
          refine ⟨hSymEq.trans hCons, hEqE, hER, fun m hm => ?_⟩
          refine ⟨(hBuf m hm).1, fun hEqM => ((hBuf m hm).2 hEqM).trans hSymEq.symm⟩
      | right =>
        rw [hTgt] at hDel
        match Nat.decLt msg.sendEpoch s.lastEpochR with
        | isTrue hStale =>
          rw [if_pos hStale] at hDel
          subst hDel
          exact ⟨hCons, hEL, hER, hBuf⟩
        | isFalse hFresh =>
          rw [if_neg hFresh] at hDel
          subst hDel
          have hGe : s.epoch ≤ msg.sendEpoch := hER ▸ Nat.le_of_not_lt hFresh
          have hLe : msg.sendEpoch ≤ s.epoch := (hBuf msg hMem).1
          have hEqE : msg.sendEpoch = s.epoch := Nat.le_antisymm hLe hGe
          have hSymEq : msg.sym = s.leftSym := (hBuf msg hMem).2 hEqE
          refine ⟨hSymEq.symm, hEL, hEqE, hBuf⟩
  have hDrop : ∀ s msg, msg ∈ s.inFlight → msg.target = .left → msg.sendEpoch < s.lastEpochL →
      fencedAsyncProcess.step s (.deliver msg) s := by
    intro s msg hMem hTgt hStale
    refine ⟨hMem, ?_⟩
    rw [hTgt, if_pos hStale]
  have hSymBcast : ∀ s t, fencedAsyncProcess.step s .broadcast t →
      fencedAsyncProcess.step (swapAsyncSymbols s) .broadcast (swapAsyncSymbols t) := by
    intro s t hStep
    dsimp only [fencedAsyncProcess] at hStep ⊢
    subst hStep
    cases s with
    | mk l r sp e el er buf =>
      cases sp <;> rfl
  have hSymDel : ∀ s msg t, fencedAsyncProcess.step s (.deliver msg) t →
      fencedAsyncProcess.step (swapAsyncSymbols s) (.deliver (swapMsgSym msg))
        (swapAsyncSymbols t) := by
    intro s msg t ⟨hMem, hDel⟩
    refine ⟨(memMapSwapIff msg s.inFlight).mpr hMem, ?_⟩
    cases hTgt : msg.target with
    | left =>
      rw [hTgt] at hDel
      dsimp only [swapMsgSym, swapAsyncSymbols]
      rw [hTgt]
      dsimp only
      match Nat.decLt msg.sendEpoch s.lastEpochL with
      | isTrue hStale =>
        rw [if_pos hStale] at hDel ⊢
        subst hDel
        rfl
      | isFalse hFresh =>
        rw [if_neg hFresh] at hDel ⊢
        subst hDel
        rfl
    | right =>
      rw [hTgt] at hDel
      dsimp only [swapMsgSym, swapAsyncSymbols]
      rw [hTgt]
      dsimp only
      match Nat.decLt msg.sendEpoch s.lastEpochR with
      | isTrue hStale =>
        rw [if_pos hStale] at hDel ⊢
        subst hDel
        rfl
      | isFalse hFresh =>
        rw [if_neg hFresh] at hDel ⊢
        subst hDel
        rfl
  exact ⟨hInv, fun t hr => (hInv.reach hr hInit).1, hDrop,
    fun s => codeAgentSwapNe s.speaker, hSymBcast, hSymDel⟩

/-! ## §4. `Q15` — Blind Handoff Without `true_mode` Oracle -/

/-- Three-mode environment supporting `A → B → C` sequential shifts AND direct `A → C` jumps. -/
inductive TriEnvMode where
  | modeA : TriEnvMode
  | modeB : TriEnvMode
  | modeC : TriEnvMode

private theorem triModeANeModeB : TriEnvMode.modeA ≠ TriEnvMode.modeB :=
  fun h => TriEnvMode.noConfusion h

/-- Cyclic guesser `A → B → C → A` that mimics sequential progression without reading symptoms. -/
def cyclicGuesser : TriEnvMode → TriEnvMode
  | .modeA => .modeB
  | .modeB => .modeC
  | .modeC => .modeA

/-- Mode-matched yield (`12` if policy matches current mode, `2` if mismatched). -/
def triYield (trueMode chosen : TriEnvMode) : Nat :=
  match trueMode, chosen with
  | .modeA, .modeA => 12
  | .modeB, .modeB => 12
  | .modeC, .modeC => 12
  | _, _ => 2

/-- Survival after one step with upkeep `10` and `survivalFloor = 8`. -/
def triSurvives (reserve : Nat) (trueMode chosen : TriEnvMode) : Prop :=
  8 ≤ reserve + triYield trueMode chosen - 10

/-- Blind public handoff report exposed to the successor (NEVER contains `true_mode` or schedule). -/
structure BlindHandoffReport where
  gen : Nat
  symptom : TriEnvMode
  pendingRevision : Bool
  reserve : Nat

/-- **§4a (`survivalDoesNotImplyCoverage`):** Formalization of the `q15_first_action.py`
discovery. Two handoff states share identical public artifact history `(prevReserve = 28,
oldPremise = modeA)` yet have opposite true modes (`modeA` vs `modeB`). Choosing fixed action
`modeA` keeps BOTH strictly above `survivalFloor = 8` (`30 ≥ 8` and `20 ≥ 8`) while splitting
`currentMode` (`FiberSplit`). Hence survival NEVER establishes mode coverage! -/
theorem survivalDoesNotImplyCoverage :
    let oldReport : Nat × TriEnvMode := (28, .modeA)
    let obsOf : TriEnvMode → Nat × TriEnvMode := fun _ => oldReport
    triSurvives 28 .modeA .modeA ∧
    triSurvives 28 .modeB .modeA ∧
    FiberSplit obsOf (fun m => m = .modeA) :=
  ⟨Nat.le_trans (by decide : 8 ≤ 30) (Nat.le_refl 30),
   Nat.le_trans (by decide : 8 ≤ 20) (Nat.le_refl 20),
   ⟨.modeA, .modeB, rfl, rfl, triModeANeModeB.symm⟩⟩

/-- **§4b (`cyclicGuesserDefeatedByJumpAC`):** The cyclic guesser matches sequential shifts
`A → B` and `B → C`, yet fails immediately on a direct `A → C` jump (yield drops `12 → 2`). -/
theorem cyclicGuesserDefeatedByJumpAC :
    cyclicGuesser .modeA = .modeB ∧
    cyclicGuesser .modeB = .modeC ∧
    cyclicGuesser .modeA ≠ .modeC ∧
    triYield .modeC (cyclicGuesser .modeA) = 2 ∧
    triYield .modeC .modeC = 12 :=
  ⟨rfl, rfl, fun h => TriEnvMode.noConfusion h, rfl, rfl⟩

/-- **§4c (`blindArtifactRecoveryIff`):** Connects the blind handoff report directly to
`GenerationalHandoff.harmonyArtifactHidesRevision`, `OnlineHandoff.missedMiddle`, and the **full
`↔`** characterization `OnlineHandoff.recoveryIffReadsPending` (honestly noting that `symptom`
and `pendingRevision` are modeled observable channel fields — sensor discovery belongs to `Q14`). -/
theorem blindArtifactRecoveryIff (p : WorldParams) (hH : FollowableHarmony p)
    {s : WorldState p.voiceCount} (hs : HarmonyRecover p s) (m : EnvMode) :
    (∃ t u, (harmonyProcess p).step s (.handoffShift m 0) t ∧
      (harmonyProcess p).step t .revise u ∧
      extractHarmonyArtifact p t = extractHarmonyArtifact p u ∧
      t.pendingShift = true ∧ u.pendingShift = false ∧
      ∀ a, Enabled (harmonyProcess p) t a → ¬ Enabled (harmonyProcess p) u a) ∧
    (∃ a b, Trace (harmonyProcess p) s [.operate, .handoffShift m 0] a ∧
      Trace (harmonyProcess p) s [.handoffShift m 0, .revise] b ∧
      extractHarmonyArtifact p a = extractHarmonyArtifact p b ∧
      a.pendingShift = true ∧ b.pendingShift = false) ∧
    (∀ (states : Bool → WorldState p.voiceCount)
       (rep : Bool → BlindHandoffReport),
       (∀ b, HarmonyInv p (states b)) →
       ((∃ plan : BlindHandoffReport → List HarmonyGenAction, ∀ b, ∃ t,
           Trace (harmonyProcess p) (states b) (plan (rep b)) t ∧
           t.gen = (states b).gen ∧ HarmonyRecover p t) ↔
        (∃ read : BlindHandoffReport → Bool, ∀ b, read (rep b) = (states b).pendingShift))) := by
  refine ⟨harmonyArtifactHidesRevision p hH hs m, missedMiddle hH hs m, ?_⟩
  intro states rep hInv
  exact recoveryIffReadsPending hH states rep hInv

/-! ## §5. `Exp C` — Non-Redundant Residue Mark Under Identical Raw Shortfall & Equal Permissions -/

/-- Two commons regimes sharing identical step-`t` raw shortfall (`= 2`) yet opposite safe actions. -/
inductive ExpCRegime where
  | transientDip : ExpCRegime
  | persistentShift : ExpCRegime

/-- Observable state for `Exp C` (`env` and `rawShortfall` identical across both regimes;
`residueMark` is a *provided* contextual 1-bit indicator distinguishing `transientDip` from
`persistentShift` — causal *generation* of such a mark belongs to `Q14`, not here). -/
structure ExpCState where
  regime : ExpCRegime
  env : Nat
  rawShortfall : Nat
  residueMark : Bool

/-- Step-`t` state in `transientDip`: `env = 12`, `rawShortfall = 2`, `residueMark = false`. -/
def sTransient : ExpCState := ⟨.transientDip, 12, 2, false⟩

/-- Step-`t` state in `persistentShift`: `env = 12`, `rawShortfall = 2`, `residueMark = true`. -/
def sPersistent : ExpCState := ⟨.persistentShift, 12, 2, true⟩

/-- Safe moderate draw keeps `transientDip` above `floor = 10` (`12 + 5 - 5 = 12 ≥ 10`,
and invariant from `10`: `10 + 5 - 5 = 10 ≥ 10`), while breaching `floor` under `persistentShift`
(`12 + 5 - 8 = 9 < 10`). -/
def expCDraw (r : ExpCRegime) (throttle : Bool) : Nat :=
  match r, throttle with
  | .transientDip, false => 5
  | .transientDip, true => 3
  | .persistentShift, false => 8
  | .persistentShift, true => 3

/-- Next pool reserve after applying `throttle`. -/
def expCNextEnv (s : ExpCState) (throttle : Bool) : Nat :=
  s.env + 5 - expCDraw s.regime throttle

/-- Success criterion: preserve `floor = 10` without unnecessarily throttling `transientDip`. -/
def expCSafeAndUnthrottled (s : ExpCState) (throttle : Bool) : Prop :=
  10 ≤ expCNextEnv s throttle ∧ (s.regime = .transientDip → throttle = false)

/-- **§5a (`rawShortfallAloneSplitsRegime`):** Since `sTransient` and `sPersistent` agree on
`(env, rawShortfall) = (12, 2)` while optimal safe continuation splits (`throttle = false` works
only on `sTransient`), NO controller reading only `(env, rawShortfall)` can succeed in both
regimes, and every zero-FP alarm on `(env, rawShortfall)` passes `sPersistent` (`FiniteLog.splitPassesBad`,
`Observation.agreeRefutesClosedCert`). -/
theorem rawShortfallAloneSplitsRegime :
    let obs : ExpCState → Nat × Nat := fun s => (s.env, s.rawShortfall)
    obs sTransient = obs sPersistent ∧
    expCSafeAndUnthrottled sTransient false ∧
    ¬ expCSafeAndUnthrottled sPersistent false ∧
    (∀ alarm : Nat × Nat → Bool,
      SoundAlarm (fun _ s => obs s) (fun _ => True) (fun s => expCSafeAndUnthrottled s false) 0 alarm →
      alarm (obs sPersistent) = false) ∧
    (¬ ∃ cert : Nat × Nat → Prop,
      ∀ s, cert (obs s) ↔ expCSafeAndUnthrottled s false) ∧
    (¬ ∃ π : Nat × Nat → Bool,
      expCSafeAndUnthrottled sTransient (π (obs sTransient)) ∧
      expCSafeAndUnthrottled sPersistent (π (obs sPersistent))) := by
  intro obs
  have hSame : obs sTransient = obs sPersistent := rfl
  have hOkT : expCSafeAndUnthrottled sTransient false := ⟨by decide, fun _ => rfl⟩
  have hBadP : ¬ expCSafeAndUnthrottled sPersistent false := by
    rintro ⟨hFloor, _⟩
    exact absurd hFloor (by decide)
  have hSplit : PrefixSplit (fun _ s => obs s) (fun _ => True)
      (fun s => expCSafeAndUnthrottled s false) 0 :=
    ⟨sTransient, sPersistent, trivial, trivial, hSame, hOkT, hBadP⟩
  have hAlarm : ∀ alarm : Nat × Nat → Bool,
      SoundAlarm (fun _ s => obs s) (fun _ => True) (fun s => expCSafeAndUnthrottled s false) 0 alarm →
      alarm (obs sPersistent) = false :=
    fun alarm hSnd =>
      soundAlarmPassesMate (prefixOf := fun _ s => obs s) (D := fun _ => True)
        (Safe := fun s => expCSafeAndUnthrottled s false) (T := 0)
        trivial hOkT hSame alarm hSnd
  have hNoCert : ¬ ∃ cert : Nat × Nat → Prop,
      ∀ s, cert (obs s) ↔ expCSafeAndUnthrottled s false := by
    rintro ⟨cert, hCert⟩
    have hClosed : Closed (fun x y : ExpCState => obs x = obs y) (fun s => cert (obs s)) :=
      fun x hx y hObs => by
        change obs x = obs y at hObs
        rw [← hObs]
        exact hx
    have hAgree := agreeRefutesClosedCert (Agree := fun x y : ExpCState => obs x = obs y)
      (PropU := fun s => expCSafeAndUnthrottled s false)
      hSame hOkT hBadP (fun s => cert (obs s)) hClosed
    exact hAgree.2.2 ⟨fun u hu => (hCert u).mpr hu, fun u hu => (hCert u).mp hu⟩
  have hNoPolicy : ¬ ∃ π : Nat × Nat → Bool,
      expCSafeAndUnthrottled sTransient (π (obs sTransient)) ∧
      expCSafeAndUnthrottled sPersistent (π (obs sPersistent)) := by
    rintro ⟨π, hT, hP⟩
    rw [← hSame] at hP
    cases hAct : π (obs sTransient) with
    | false =>
      rw [hAct] at hP
      exact hBadP hP
    | true =>
      rw [hAct] at hT
      exact boolNeTrueFalse (hT.2 rfl)
  exact ⟨hSame, hOkT, hBadP, hAlarm, hNoCert, hNoPolicy⟩

/-- Single shared update function with ZERO arm-name exclusion: reads the non-redundant
contextual `residueMark` directly. -/
def sharedMarkController (s : ExpCState) : Bool :=
  s.residueMark

/-- Process running `sharedMarkController` on the coupled `Exp C` commons. -/
def sharedMarkProcess : Process ExpCState Unit where
  step s _ t :=
    t = ⟨s.regime, expCNextEnv s (sharedMarkController s), s.rawShortfall, s.residueMark⟩

/-- **§5b (`genuineResidueMarkSeparatesUnderEqualPermission`):** Under ONE shared update rule
(identical permissions across both regimes, zero arm-name branching), the non-redundant residue
mark strictly separates `sTransient` and `sPersistent`, keeps both `≥ 10` without false throttle,
and holds `10 ≤ env` as an `Invariant` and `ViabilityKernel` for both starting states. -/
theorem genuineResidueMarkSeparatesUnderEqualPermission :
    sharedMarkController sTransient = false ∧
    sharedMarkController sPersistent = true ∧
    expCSafeAndUnthrottled sTransient (sharedMarkController sTransient) ∧
    expCSafeAndUnthrottled sPersistent (sharedMarkController sPersistent) ∧
    ViabilityKernel sharedMarkProcess (fun s => 10 ≤ s.env) sTransient ∧
    ViabilityKernel sharedMarkProcess (fun s => 10 ≤ s.env) sPersistent := by
  have hStepSafe : ∀ s : ExpCState,
      s.env = 12 → s.residueMark = (match s.regime with | .transientDip => false | .persistentShift => true) →
      10 ≤ expCNextEnv s (sharedMarkController s) := by
    intro s hEnv hMark
    cases hReg : s.regime with
    | transientDip =>
      have hm : s.residueMark = false := by rw [hReg] at hMark; exact hMark
      unfold expCNextEnv sharedMarkController
      rw [hEnv, hReg, hm]
      decide
    | persistentShift =>
      have hm : s.residueMark = true := by rw [hReg] at hMark; exact hMark
      unfold expCNextEnv sharedMarkController
      rw [hEnv, hReg, hm]
      decide
  have hInv : Invariant sharedMarkProcess (fun s => 10 ≤ s.env ∧
      ((s.regime = .transientDip ∧ s.residueMark = false) ∨
       (s.regime = .persistentShift ∧ s.residueMark = true))) := by
    intro s _ t hStep ⟨hEnv, hMatch⟩
    change t = _ at hStep
    subst hStep
    cases hMatch with
    | inl hT =>
      refine ⟨?_, .inl hT⟩
      unfold expCNextEnv sharedMarkController
      rw [hT.1, hT.2]
      exact Nat.le_trans (by decide : 10 ≤ 10 + 5 - 5) (Nat.sub_le_sub_right (Nat.add_le_add_right hEnv 5) 5)
    | inr hP =>
      refine ⟨?_, .inr hP⟩
      unfold expCNextEnv sharedMarkController
      rw [hP.1, hP.2]
      exact Nat.le_trans (by decide : 10 ≤ 10 + 5 - 3) (Nat.sub_le_sub_right (Nat.add_le_add_right hEnv 5) 3)
  have hViabT : ViabilityKernel sharedMarkProcess (fun s => 10 ≤ s.env) sTransient :=
    fun t hr => (hInv.reach hr ⟨by decide, .inl ⟨rfl, rfl⟩⟩).1
  have hViabP : ViabilityKernel sharedMarkProcess (fun s => 10 ≤ s.env) sPersistent :=
    fun t hr => (hInv.reach hr ⟨by decide, .inr ⟨rfl, rfl⟩⟩).1
  exact ⟨rfl, rfl, ⟨by decide, fun _ => rfl⟩, ⟨by decide, fun h => ExpCRegime.noConfusion h⟩,
    hViabT, hViabP⟩

/-! ## §6. The five results in one statement -/

/-- **Five results in one statement (`l11ConcurrentHandoffSynthesis`).**
Conjoins results from the five sections above. The models are separate:
1. Symmetric two-sided `Q4` equilibrium, mirror symmetry, and exact delayed-gating horizon iff;
2. Concurrent `K`-agent `Q10` joint-budget guard preserving `ViabilityKernel` & `OpenFuture`;
3. Async `Q13` unfenced consensus break vs non-circular buffered epoch-fenced consensus invariance;
4. Blind `Q15` `survival ≠ coverage` & `A → C` jump defeating cyclic guesser;
5. Non-redundant `Exp C` provided residue mark under identical raw shortfall and equal permissions. -/
theorem l11ConcurrentHandoffSynthesis :
    -- (1) Q4 symmetric delayed-gating equilibrium, mirror symmetry & exact horizon iff
    ((∀ (p : SymDelayedParams) (d b t : Nat),
        (symDelayedTraj p d ⟨b, b⟩ t).bA = (symDelayedTraj p d ⟨b, b⟩ t).bB) ∧
     (∀ (p : SymDelayedParams) (d : Nat) (s₀ : SymDelayedState) (t : Nat),
        symDelayedTraj p d (symSwapState s₀) t = symSwapState (symDelayedTraj p d s₀ t)) ∧
     (∀ (p : SymDelayedParams) (d : Nat) (s₀ : SymDelayedState),
        p.baseStep < p.reinvest → s₀.bA ≠ s₀.bB → ¬ SymLocked p s₀ →
        ((∃ T : Nat, SymLocked p (symDelayedTraj p d s₀ T)) ↔ symLockHorizon p s₀ ≤ d))) ∧
    -- (2) Q10 concurrent joint-budget guard preserves ViabilityKernel & OpenFuture
    (∀ (p : ConcurrentParams) (k : Nat) (s₀ : ConcurrentState),
      0 < p.sharedFloor → concurrentSafe p s₀ →
      ViabilityKernel (jointBudgetConcurrentProcess p k) (concurrentSafe p) s₀ ∧
      OpenFuture (jointBudgetConcurrentProcess p k) (concurrentSafe p) (concurrentRecover p) s₀) ∧
    -- (3) Q13 unfenced async breaks consensus; buffered epoch fencing preserves it non-circularly
    (¬ Invariant unfencedAsyncProcess AsyncConsensus ∧
      ∀ s₀ : AsyncCodeState, AsyncNetworkInv s₀ →
        Invariant fencedAsyncProcess AsyncNetworkInv ∧
        ViabilityKernel fencedAsyncProcess AsyncConsensus s₀) ∧
    -- (4) Q15 survival does not imply coverage & cyclic guesser defeated by A→C jump
    ((triSurvives 28 .modeA .modeA ∧ triSurvives 28 .modeB .modeA ∧
      FiberSplit (fun _ : TriEnvMode => (28, TriEnvMode.modeA)) (fun m => m = .modeA)) ∧
     (cyclicGuesser .modeA ≠ .modeC ∧ triYield .modeC (cyclicGuesser .modeA) = 2)) ∧
    -- (5) Exp C raw shortfall splits while equal-permission provided residue mark succeeds
    ((¬ ∃ cert : Nat × Nat → Prop,
        ∀ s, cert (s.env, s.rawShortfall) ↔ expCSafeAndUnthrottled s false) ∧
     (ViabilityKernel sharedMarkProcess (fun s => 10 ≤ s.env) sTransient ∧
      ViabilityKernel sharedMarkProcess (fun s => 10 ≤ s.env) sPersistent)) :=
  ⟨⟨fun p d b t => (symDelayedEqualStartStaysBalanced p d b t).1,
    symDelayedMirrorSymmetry,
    symDelayedLockInIff⟩,
   jointBudgetGuardPreservesSharedFloor,
   ⟨unfencedAsyncRotatingBreaksConsensus.2.1,
    fun s₀ h => ⟨(epochFencedAsyncRotatingPreservesConsensus s₀ h).1,
                 (epochFencedAsyncRotatingPreservesConsensus s₀ h).2.1⟩⟩,
   ⟨survivalDoesNotImplyCoverage,
    ⟨cyclicGuesserDefeatedByJumpAC.2.2.1, cyclicGuesserDefeatedByJumpAC.2.2.2.1⟩⟩,
   ⟨rawShortfallAloneSplitsRegime.2.2.2.2.1,
    ⟨genuineResidueMarkSeparatesUnderEqualPermission.2.2.2.2.1,
     genuineResidueMarkSeparatesUnderEqualPermission.2.2.2.2.2⟩⟩⟩

end Dao.Alignment.Theory.ConcurrentHandoffBounds
