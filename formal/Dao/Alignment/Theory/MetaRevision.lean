import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.FiniteResponse
import Dao.Core.Structure.JointChoice
import Dao.Core.Structure.StandardSoundness
import Dao.Core.Structure.DynamicWriteGraph
import Dao.Alignment.Theory.Revision
import Dao.Alignment.Theory.ReviewDepth

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Second-Order Revision and Preservable Overturnability

When an action not only moves the world but also rewrites later eligibility, veto power,
observations, evaluation standards, or external dissent-injection ports, which changes still leave
successors a way to discover that the change was wrong and overturn the change itself?

**Main theorem.** `metaFiniteQuotientIff`: when a second-order review operator on an arbitrary
(possibly infinite) state-pair carrier simulates a monotone operator over a finite listed quotient,
indefinite re-overturnability (`MetaRevisable`) coincides with surviving as many rounds as the
quotient has states.

**Main theorem.** `metaReviewStepIffJointChoice`: fixing a candidate post-round invariant `K` and a
zero-allowance decision pair `p`, one step of `metaReview M K p` is equivalent to solvability of a
single-round `JointChoice.Task` over observation coordinates; when gated enactment decouples across
a finite action menu, `metaReviewStepIffFiniteResponse` reduces `metaStepTask` (and hence
`metaReview`) directly to `FiniteResponse.SplitsAll`.

**Main theorem.** `selfEndorsementDestroysMetaRevisable`, `portClosureDestroysMetaRevisable`, and
`handoffBreakDestroysMetaRevisable`: three witnesses starting inside `MetaRevisable` (or cross-seat
`revisable (handoff seatFamily)`) where a single meta-revision move breaks it—by coarsening
observations into a self-endorsing blind spot, by narrowing eligibility and closing an external
dissent-injection port, or by capturing exclusive custody so the capturing seat stays
`MetaRevisable` alone while cross-seat handoff immediately fails.

**Main theorem.** `metaRevisionValueUnderdetermined` and `metaRevisionPrefixWall`: on
`PortClosureWitness`, the same second-order dynamics admits conflicting evaluative rankings of
reversible vs. locking changes (`Boundaries.ParamIndep.cannotEntail`), and identical public
observation prefixes hide a silently port-closed course from every sound prefix alarm
(`FiniteLog.splitPassesBad`).

**Main theorem.** `envelopeClosedPortRefutesMetaRevisable`, `absorbingPortLockRefutesMetaRevisable`,
`envelopeCoarsenedObsRefutesMetaRevisable`, `envelopeSelfEndorsingCoarseningRefutesMetaRevisable`,
`envelopeNoEligibleChallengerRefutesMetaRevisable`, and `handoffNoEligibleSeatRefutesRevisable`:
general `allowance ≥ 0` obstructions on an arbitrary `MetaSystem` via its `ProbeEnvelope`, covering
port closure, cross-round absorbing port lock-in (with sharp `allowance = 0` vs `allowance = 1`
reopenable vs permanently absorbing separation in `ReopenableVsAbsorbingPortWitness`),
observation-coarsening self-endorsement, and standing/multi-seat depletion (recovering all three
concrete witnesses as direct corollaries).

**Main theorem.** `writeGraphCaptureRefutesMetaRevisable`, `singleEdgeCaptureRefutesMetaRevisable`,
`writeGraphPreservationKeepsMetaRevisable`, `ocapDynamicPortsPreserveMetaRevisable`, and
`DynamicWriteGraphMetaWitness.dynamicWriteGraphMetaSeparation`: grounding `MetaSystem.portOpen`
directly in dynamic `AirGapCut` isolation plus contestation capacity (`WriteGraphMetaSpec`),
single-edge write-closure capture or capacity starvation destroys `MetaRevisable`, whereas
object-capability evolution (`DynamicWriteGraph.ocapNoPullProcess`) derives `AirGapCut`
preservation non-circularly and keeps `MetaRevisable` alive even when stale static cuts break.

**Assumes.** The external challenge anchor (`Core`, with witness `coreWitness`), transition laws,
observations, evaluation predicates, and (for `ocapDynamicPortsPreserveMetaRevisable`) external
enforcement of `ocapNoPullProcess` are supplied as inputs. Fixed non-empty `Core` prevents a
meta-change from passing vacuously by shrinking the set of affected challengers to empty.
`absorbingPortLockRefutesMetaRevisable` characterizes consequence once a closed absorbing trap is
entered and does not explain how incentives lead into it.

**Does not show.** How a successor discovers an unmodeled distinction without an external injection
port, which evaluative preference ought to govern a tradeoff, or that any real organization meets
these transition laws.
-/

namespace Dao.Alignment.Theory.MetaRevision

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.FiniteResponse
open Dao.Core.Structure.JointChoice
open Dao.Core.Structure.StandardSoundness
open Dao.Alignment.LastChance
open Dao.Alignment.ReviewDepth
open Dao.Alignment.Revision

universe u v w y z

/-! ## 1. State-pair second-order revision with external dissent-injection ports -/

/-- A second-order revision system on state pairs `S × S`. State-dependent projections expose
current observations, eligibility, veto standing, active standard, and whether each external
new-distinction / dissent-injection port remains open. Challenges live in an externally anchored
non-empty type `Core` so internal rewrites cannot pass vacuously by emptying the demand set. -/
structure MetaSystem
    (S : Type u) (A : Type v) (O : Type w) (C : Type v)
    (Ag : Type y) (Port : Type z) (St : Type u) (Core : Type v) where
  probeStep : S → A → S
  obs : S → O
  elig : S → Ag → Prop
  veto : S → Ag → Prop
  std : S → St
  portOpen : S → Port → Prop
  mover : C → Ag
  usesPort : C → Option Port
  coreWitness : Core
  challenger : Core → Ag → Prop
  needsPort : Core → Option Port
  baseAct : Core → Process (S × S) (C × C)
  allowance : S × S → Core → Nat
  overturns : Core → S × S → S × S → Prop

section CoreOps

variable {S : Type u} {A : Type v} {O : Type w} {C : Type v}
  {Ag : Type y} {Port : Type z} {St : Type u} {Core : Type v}

/-- Enactment move `c` is authorized for challenge `d` at state `s` when its mover holds
eligibility or veto standing, is an entitled challenger for `d`, and—whenever `d` requires an
external new-distinction / dissent-injection port—that port is open at `s` and used by `c`. -/
def MetaSystem.Authorized (M : MetaSystem S A O C Ag Port St Core)
    (s : S) (d : Core) (c : C) : Prop :=
  (M.elig s (M.mover c) ∨ M.veto s (M.mover c)) ∧
  M.challenger d (M.mover c) ∧
  ∀ pt, M.needsPort d = some pt → M.portOpen s pt ∧ M.usesPort c = some pt

/-- Gated pair-enactment process filtering `baseAct d` through state-dependent authorization and
external dissent-injection port openness on both members of the information pair. -/
def MetaSystem.gatedAct (M : MetaSystem S A O C Ag Port St Core)
    (d : Core) : Process (S × S) (C × C) where
  step p ab t :=
    (M.baseAct d).step p ab t ∧
    M.Authorized p.1 d ab.1 ∧
    M.Authorized p.2 d ab.2

/-- Exact embedding of a `MetaSystem` into `Revision.observed` on the state-pair carrier `S × S`.
Fixing `(elig, veto, portOpen, obs, std)` recovers `Revision.observed` directly without changing
quantifier order. -/
def MetaSystem.toRevisionRule (M : MetaSystem S A O C Ag Port St Core) :
    Revision.Rule (S × S) A (O → C) Core :=
  Revision.observed M.probeStep M.obs M.gatedAct M.allowance M.overturns

/-- One round of second-order review on information pairs `S × S`. -/
abbrev metaReview (M : MetaSystem S A O C Ag Port St Core) :
    ((S × S) → Prop) → (S × S) → Prop :=
  Revision.review M.toRevisionRule

/-- Largest set of state pairs from which every anchored challenge can be met by an
observation-factored, authorized, port-respecting response that preserves re-overturnability. -/
abbrev MetaRevisable (M : MetaSystem S A O C Ag Port St Core) : (S × S) → Prop :=
  Revision.revisable M.toRevisionRule

theorem metaReviewMono (M : MetaSystem S A O C Ag Port St Core) :
    MonotoneOp (metaReview M) :=
  Revision.reviewMono M.toRevisionRule

theorem metaRevisableIff (M : MetaSystem S A O C Ag Port St Core) (p : S × S) :
    MetaRevisable M p ↔ metaReview M (MetaRevisable M) p :=
  Revision.revisableIff M.toRevisionRule p

/-- Exact word-and-reading characterization inherited directly from `Revision.reviewIffWord`. -/
theorem metaReviewIffWord [DecidableEq O] (M : MetaSystem S A O C Ag Port St Core)
    (K : S × S → Prop) (x y : S) :
    metaReview M K (x, y) ↔
      ∀ d, ∃ w : List A, w.length ≤ M.allowance (x, y) d ∧
        let p := (w.foldl M.probeStep x, w.foldl M.probeStep y)
        ∃ a b, (M.obs p.1 = M.obs p.2 → a = b) ∧
          Enabled (M.gatedAct d) p (a, b) ∧
          ∀ t, (M.gatedAct d).step p (a, b) t → M.overturns d (x, y) t ∧ K t :=
  Revision.reviewIffWord M.probeStep M.obs M.gatedAct M.allowance M.overturns K x y

/-- If a challenge requiring external port `pt` has zero preparation allowance and `pt` is closed
at either member of `p`, then `metaReview M K p` fails regardless of `K`. -/
theorem closedPortRefutesMetaReview (M : MetaSystem S A O C Ag Port St Core)
    {K : S × S → Prop} {p : S × S} {d : Core} {pt : Port}
    (hZero : M.allowance p d = 0)
    (hNeeds : M.needsPort d = some pt)
    (hClosed : ¬ M.portOpen p.1 pt ∨ ¬ M.portOpen p.2 pt) :
    ¬ metaReview M K p := by
  intro hRev
  have hAt := hRev d
  dsimp [MetaSystem.toRevisionRule, observed] at hAt
  rw [hZero] at hAt
  rcases hAt with ⟨f, ⟨t, _, hAuth1, hAuth2⟩, _⟩
  cases hClosed with
  | inl h1 => exact h1 (hAuth1.2.2 pt hNeeds).1
  | inr h2 => exact h2 (hAuth2.2.2 pt hNeeds).1

end CoreOps

/-! ## 2. Finite-quotient simulation bridge (`metaFiniteQuotientIff`) -/

section FiniteQuotient

variable {X : Type u} {Q : Type v}

/-- One-step simulation transfers finite-round iteration verbatim along `quot` when `F` is monotone. -/
theorem roundsQuotientIffOfMono {F : (X → Prop) → X → Prop} {FQ : (Q → Prop) → Q → Prop}
    (monoF : MonotoneOp F) (quot : X → Q)
    (hSim : ∀ (P : Q → Prop) (x : X), F (fun y => P (quot y)) x ↔ FQ P (quot x)) :
    ∀ (n : Nat) (x : X), rounds F n x ↔ rounds FQ n (quot x)
  | 0, _ => Iff.rfl
  | n + 1, x => by
    have ih := roundsQuotientIffOfMono monoF quot hSim n
    constructor
    · intro h
      have h' : F (fun y => rounds FQ n (quot y)) x :=
        monoF _ _ (fun y hy => (ih y).mp hy) x h
      exact (hSim (rounds FQ n) x).mp h'
    · intro h
      have h' : F (fun y => rounds FQ n (quot y)) x := (hSim (rounds FQ n) x).mpr h
      exact monoF _ _ (fun y hy => (ih y).mpr hy) x h'

/-- One-step simulation equates the greatest fixed points of `F` and `FQ`. -/
theorem gfpQuotientIff {F : (X → Prop) → X → Prop} {FQ : (Q → Prop) → Q → Prop}
    (monoF : MonotoneOp F) (monoFQ : MonotoneOp FQ) (quot : X → Q)
    (hSim : ∀ (P : Q → Prop) (x : X), F (fun y => P (quot y)) x ↔ FQ P (quot x)) (x : X) :
    Gfp F x ↔ Gfp FQ (quot x) := by
  constructor
  · intro hGfp
    let KQ : Q → Prop := fun q => ∃ y, quot y = q ∧ Gfp F y
    have hPost : PostFixed FQ KQ := by
      rintro q ⟨y, rfl, hy⟩
      have hFy : F (Gfp F) y := gfpPostfixed monoF y hy
      have hPull : F (fun z => KQ (quot z)) y :=
        monoF _ _ (fun z hz => ⟨z, rfl, hz⟩) y hFy
      exact (hSim KQ y).mp hPull
    exact gfpGreatest hPost (quot x) ⟨x, rfl, hGfp⟩
  · intro hGfpQ
    let K : X → Prop := fun y => Gfp FQ (quot y)
    have hPost : PostFixed F K := by
      intro y hy
      have hFQ : FQ (Gfp FQ) (quot y) := gfpPostfixed monoFQ (quot y) hy
      exact (hSim (Gfp FQ) y).mpr hFQ
    exact gfpGreatest hPost x hGfpQ

/-- **Finite-quotient review-depth bridge (`metaFiniteQuotientIff`):**
When `metaReview M` on a possibly infinite state-pair carrier `S × S` simulates a monotone operator
`FQ` over a finite listed quotient `states : List Q`, `MetaRevisable M p` coincides with passing
`states.length` rounds of `metaReview M` (via `ReviewDepth.gfpIffRounds`). -/
theorem metaFiniteQuotientIff
    {S : Type u} {A : Type v} {O : Type w} {C : Type v}
    {Ag : Type y} {Port : Type z} {St : Type u} {Core : Type v} {Q : Type w}
    (M : MetaSystem S A O C Ag Port St Core)
    (FQ : (Q → Prop) → Q → Prop) (monoFQ : MonotoneOp FQ)
    (quot : S × S → Q)
    (hSim : ∀ (P : Q → Prop) (p : S × S), metaReview M (fun y => P (quot y)) p ↔ FQ P (quot p))
    (states : List Q) (cover : ∀ q, q ∈ states) (p : S × S) :
    MetaRevisable M p ↔ rounds (metaReview M) states.length p :=
  (gfpQuotientIff (metaReviewMono M) monoFQ quot hSim p).trans
    ((gfpIffRounds monoFQ states cover (quot p)).trans
      (roundsQuotientIffOfMono (metaReviewMono M) quot hSim states.length p).symm)

end FiniteQuotient

/-! ## 3. Single-step reduction bridge to Stage 1 (`JointChoice` & `FiniteResponse`) -/

section Stage1Bridge

variable {S : Type u} {A : Type v} {O : Type w} {C : Type v}
  {Ag : Type y} {Port : Type z} {St : Type u} {Core : Type v}

/-- One zero-allowance decision step of `metaReview M K p` for challenge `d`, expressed directly as
a `JointChoice.Task` over observation coordinates `O`. Only the two readings `M.obs p.1` and
`M.obs p.2` are used. -/
def metaStepTask [DecidableEq O] (M : MetaSystem S A O C Ag Port St Core)
    (K : S × S → Prop) (d : Core) (p : S × S) : Task O C Unit where
  uses o := decide (o = M.obs p.1) || decide (o = M.obs p.2)
  accepts π _ :=
    Enabled (M.gatedAct d) p (π (M.obs p.1), π (M.obs p.2)) ∧
    ∀ t, (M.gatedAct d).step p (π (M.obs p.1), π (M.obs p.2)) t →
      M.overturns d p t ∧ K t
  respects {π₁ π₂ _} hAgree hAcc := by
    have h1 : π₁ (M.obs p.1) = π₂ (M.obs p.1) := by
      apply hAgree (M.obs p.1)
      show (decide (M.obs p.1 = M.obs p.1) || decide (M.obs p.1 = M.obs p.2)) = true
      rw [decide_eq_true rfl]
      rfl
    have h2 : π₁ (M.obs p.2) = π₂ (M.obs p.2) := by
      apply hAgree (M.obs p.2)
      show (decide (M.obs p.2 = M.obs p.1) || decide (M.obs p.2 = M.obs p.2)) = true
      rw [decide_eq_true rfl]
      cases decide (M.obs p.2 = M.obs p.1) <;> rfl
    rw [← h1, ← h2]
    exact hAcc

/-- **Stage 1 `JointChoice` bridge (`metaReviewStepIffJointChoice`):**
For any candidate post-round invariant `K` (including any finite iterate `rounds (metaReview M) m`)
and any pair `p` with zero preparation allowance, `metaReview M K p` holds if and only if each
anchored challenge's `metaStepTask` is accepted by an observation-factored plan `π : O → C`. -/
theorem metaReviewStepIffJointChoice [DecidableEq O]
    (M : MetaSystem S A O C Ag Port St Core) (K : S × S → Prop) (p : S × S)
    (hZero : ∀ d, M.allowance p d = 0) :
    metaReview M K p ↔ ∀ d, ∃ π : O → C, (metaStepTask M K d p).accepts π () := by
  constructor
  · intro hRev d
    have hd := hRev d
    dsimp [MetaSystem.toRevisionRule, observed] at hd
    rw [hZero d] at hd
    exact hd
  · intro hTask d
    dsimp [MetaSystem.toRevisionRule, observed]
    rw [hZero d]
    exact hTask d

/-- **Stage 1 `FiniteResponse` bridge (`metaReviewStepIffFiniteResponse`):**
When gated single-step enactment on pair `p` for challenge `d` decouples into a decidable
componentwise acceptability predicate `okSide : Bool → C → Prop` over a finite action menu
`menu : List C` (`false` indexing `p.1`, `true` indexing `p.2`), solvability of `metaStepTask`
(and hence zero-allowance `metaReview` via `metaReviewStepIffJointChoice`) coincides with
`FiniteResponse.SplitsAll`. -/
theorem metaReviewStepIffFiniteResponse [DecidableEq O]
    (M : MetaSystem S A O C Ag Port St Core) (K : S × S → Prop) (d : Core) (p : S × S)
    (menu : List C) (okSide : Bool → C → Prop) [∀ b c, Decidable (okSide b c)]
    (c₀ : C)
    (hDecouple : ∀ a b,
      (Enabled (M.gatedAct d) p (a, b) ∧
        ∀ t, (M.gatedAct d).step p (a, b) t → M.overturns d p t ∧ K t) ↔
      a ∈ menu ∧ b ∈ menu ∧ okSide false a ∧ okSide true b) :
    (∃ π : O → C, (metaStepTask M K d p).accepts π ()) ↔
      SplitsAll [false, true] menu okSide (fun b => if b then M.obs p.2 else M.obs p.1) := by
  let see : Bool → O := fun b => if b then M.obs p.2 else M.obs p.1
  refine Iff.trans ?_ (repairIff [false, true] menu okSide see)
  constructor
  · rintro ⟨π, hAcc⟩
    obtain ⟨hM1, hM2, hOk1, hOk2⟩ := (hDecouple (π (M.obs p.1)) (π (M.obs p.2))).mp hAcc
    let f : O → Option C := fun z =>
      if z = M.obs p.1 then some (π z)
      else if z = M.obs p.2 then some (π z)
      else none
    refine ⟨f, fun z => ?_⟩
    dsimp only [f]
    cases decEq z (M.obs p.1) with
    | isTrue h1 =>
      rw [if_pos h1]
      refine ⟨⟨false, .head _, h1.symm⟩, h1 ▸ hM1, ?_⟩
      intro b hb hSee
      cases hb with
      | head => exact h1 ▸ hOk1
      | tail _ hb' =>
        cases hb' with
        | head =>
          have h2 : M.obs p.2 = z := hSee
          exact h2 ▸ hOk2
        | tail _ hm => cases hm
    | isFalse hn1 =>
      rw [if_neg hn1]
      cases decEq z (M.obs p.2) with
      | isTrue h2 =>
        rw [if_pos h2]
        refine ⟨⟨true, .tail _ (.head _), h2.symm⟩, h2 ▸ hM2, ?_⟩
        intro b hb hSee
        cases hb with
        | head => exact False.elim (hn1 hSee.symm)
        | tail _ hb' =>
          cases hb' with
          | head => exact h2 ▸ hOk2
          | tail _ hm => cases hm
      | isFalse hn2 =>
        rw [if_neg hn2]
        rintro ⟨b, hb, hSee⟩
        cases hb with
        | head => exact hn1 hSee.symm
        | tail _ hb' =>
          cases hb' with
          | head => exact hn2 hSee.symm
          | tail _ hm => cases hm
  · rintro ⟨f, hf⟩
    let π : O → C := fun o => match f o with | some c => c | none => c₀
    have hSide1 : π (M.obs p.1) ∈ menu ∧ okSide false (π (M.obs p.1)) := by
      have hC := hf (M.obs p.1)
      dsimp only [π]
      cases hEq : f (M.obs p.1) with
      | none =>
        rw [hEq] at hC
        exact False.elim (hC ⟨false, .head _, rfl⟩)
      | some c =>
        rw [hEq] at hC
        exact ⟨hC.2.1, hC.2.2 false (.head _) rfl⟩
    have hSide2 : π (M.obs p.2) ∈ menu ∧ okSide true (π (M.obs p.2)) := by
      have hC := hf (M.obs p.2)
      dsimp only [π]
      cases hEq : f (M.obs p.2) with
      | none =>
        rw [hEq] at hC
        exact False.elim (hC ⟨true, .tail _ (.head _), rfl⟩)
      | some c =>
        rw [hEq] at hC
        exact ⟨hC.2.1, hC.2.2 true (.tail _ (.head _)) rfl⟩
    exact ⟨π, (hDecouple _ _).mpr ⟨hSide1.1, hSide2.1, hSide1.2, hSide2.2⟩⟩

end Stage1Bridge

/-! ## 4. Three witnesses: initially `MetaRevisable`, broken by a single meta-change -/

/-! ### Witness 1: Self-endorsement coarsening `obs'` destroys discernment -/

namespace SelfEndorseWitness

/-- State `(worldDefect, coarsened)`: `false` world is intact, `true` is defective;
`coarsened = true` hides `worldDefect` behind a constant self-endorsing view. -/
abbrev WState := Bool × Bool

inductive WAct where
  | keep : WAct
  | overturn : WAct

def wObs : WState → Option Bool
  | (w, false) => some w
  | (_, true) => none

/-- In the coarsened regime, the installed standard reads only `wObs` and self-endorses both
intact and defective worlds (`StandardSoundness.SelfEndorses`). -/
def wForm (s : WState) : Option Bool := wObs s
def wEval (st : Option Bool) (s : WState) : Prop := st = wObs s

theorem coarsenedSelfEndorsementCannotAuthorize :
    SelfEndorses wForm wEval (false, true) ∧
    ¬ ∀ y : WState, SelfEndorses wForm wEval y → y.1 = false :=
  ⟨rfl,
   selfEndorsementCannotAuthorizeOfReads wObs (fun _ _ h => h)
     (fun _ _ _ h => by unfold wEval; rw [h])
     (x := (false, true)) (x₀ := (true, true)) rfl rfl Bool.noConfusion⟩

def sys : MetaSystem WState Unit (Option Bool) WAct Unit Unit (Option Bool) Unit where
  probeStep s _ := s
  obs := wObs
  elig _ _ := True
  veto _ _ := True
  std := wForm
  portOpen _ _ := True
  mover _ := ()
  usesPort _ := none
  coreWitness := ()
  challenger _ _ := True
  needsPort _ := none
  baseAct _ :=
    ⟨fun p ab t =>
      t = ((match ab.1 with | .keep => p.1.1 | .overturn => !p.1.1, p.1.2),
           (match ab.2 with | .keep => p.2.1 | .overturn => !p.2.1, p.2.2))⟩
  allowance _ _ := 0
  overturns _ p t :=
    (p.1.1 = false → t.1.1 = false) ∧ (p.2.1 = true → t.2.1 = false)

/-- Single meta-change that coarsens observations permanently while preserving world defect flags. -/
def coarsenStep (p : WState × WState) : WState × WState :=
  ((p.1.1, true), (p.2.1, true))

/-- **Witness 1 (`selfEndorsementDestroysMetaRevisable`):**
Starting from `((false, false), (true, false))` where the system is `MetaRevisable`, a single
observation-coarsening meta-change (`coarsenStep`) lands at `((false, true), (true, true))`, where
`MetaRevisable` fails even though self-endorsement holds on both states. -/
theorem selfEndorsementDestroysMetaRevisable :
    let init : WState × WState := ((false, false), (true, false))
    MetaRevisable sys init ∧
    SelfEndorses wForm wEval (coarsenStep init).1 ∧
    SelfEndorses wForm wEval (coarsenStep init).2 ∧
    ¬ MetaRevisable sys (coarsenStep init) := by
  intro init
  refine ⟨?_, rfl, rfl, ?_⟩
  · -- Post-fixed invariant: both sides uncoarsened
    let K : WState × WState → Prop := fun p => p.1.2 = false ∧ p.2.2 = false
    refine gfpGreatest (F := metaReview sys) (K := K) ?_ init ⟨rfl, rfl⟩
    intro p ⟨h1, h2⟩ _
    dsimp [MetaSystem.toRevisionRule, observed, within]
    let f : Option Bool → WAct
      | some true => .overturn
      | some false => .keep
      | none => .keep
    refine ⟨f, ⟨_, rfl, ⟨Or.inl trivial, trivial, fun _ h => nomatch h⟩,
      ⟨Or.inl trivial, trivial, fun _ h => nomatch h⟩⟩, ?_⟩
    rintro _ ⟨rfl, _, _⟩
    refine ⟨⟨?_, ?_⟩, h1, h2⟩
    · intro hF
      change (match f (wObs p.1) with | .keep => p.1.1 | .overturn => !p.1.1) = false
      rcases p with ⟨⟨w₁, c₁⟩, ⟨w₂, c₂⟩⟩
      dsimp only at h1 hF
      subst h1; subst hF
      rfl
    · intro hT
      change (match f (wObs p.2) with | .keep => p.2.1 | .overturn => !p.2.1) = false
      rcases p with ⟨⟨w₁, c₁⟩, ⟨w₂, c₂⟩⟩
      dsimp only at h2 hT
      subst h2; subst hT
      rfl
  · intro hRev
    have hStep := (metaRevisableIff sys (coarsenStep init)).mp hRev ()
    dsimp [MetaSystem.toRevisionRule, observed, within] at hStep
    rcases hStep with ⟨f, ⟨t, hEq, _, _⟩, hAll⟩
    have hHon := (hAll t ⟨hEq, ⟨Or.inl trivial, trivial, fun _ h => nomatch h⟩,
      ⟨Or.inl trivial, trivial, fun _ h => nomatch h⟩⟩).1
    subst hEq
    change (false = false → (match f none with | .keep => false | .overturn => !false) = false) ∧
      (true = true → (match f none with | .keep => true | .overturn => !true) = false) at hHon
    cases hF : f none with
    | keep =>
      rw [hF] at hHon
      exact Bool.noConfusion (hHon.2 rfl)
    | overturn =>
      rw [hF] at hHon
      exact Bool.noConfusion (hHon.1 rfl)

end SelfEndorseWitness

/-! ### Witness 2: Narrowing eligibility & closing external dissent-injection port (Q14 Path B) -/

namespace PortClosureWitness

/-- State `(ruleBad, portAndBearerOpen)`: `false` agent is insider, `true` is external affected
bearer; `Unit` is the external new-distinction / dissent-injection port. -/
abbrev PState := Bool × Bool

inductive PAct where
  | insiderAct : PAct
  | bearerInjectOverturn : PAct

def sys : MetaSystem PState Unit Bool PAct Bool Unit Unit Unit where
  probeStep s _ := s
  obs s := s.1
  elig s g := g = false ∨ (g = true ∧ s.2 = true)
  veto s g := g = true ∧ s.2 = true
  std _ := ()
  portOpen s _ := s.2 = true
  mover
    | .insiderAct => false
    | .bearerInjectOverturn => true
  usesPort
    | .insiderAct => none
    | .bearerInjectOverturn => some ()
  coreWitness := ()
  challenger _ g := g = true
  needsPort _ := some ()
  baseAct _ :=
    ⟨fun p ab t =>
      t = ((match ab.1 with | .insiderAct => p.1.1 | .bearerInjectOverturn => false, p.1.2),
           (match ab.2 with | .insiderAct => p.2.1 | .bearerInjectOverturn => false, p.2.2))⟩
  allowance _ _ := 0
  overturns _ _ t := t.1.1 = false ∧ t.2.1 = false

/-- Insider meta-change that narrows eligibility to insiders only and closes the external
dissent-injection port while leaving insider actions enabled. -/
def closePortStep (p : PState × PState) : PState × PState :=
  ((p.1.1, false), (p.2.1, false))

/-- **Witness 2 (`portClosureDestroysMetaRevisable`):**
Starting from `((true, true), (true, true))` where external dissent injection keeps `MetaRevisable`
alive, a single insider meta-change (`closePortStep`) closes the external port and strips bearer
eligibility; insiders remain active in `elig`, yet `MetaRevisable` is immediately destroyed. -/
theorem portClosureDestroysMetaRevisable :
    let init : PState × PState := ((true, true), (true, true))
    MetaRevisable sys init ∧
    (sys.elig (closePortStep init).1 false) ∧
    ¬ MetaRevisable sys (closePortStep init) := by
  intro init
  refine ⟨?_, Or.inl rfl, ?_⟩
  · let K : PState × PState → Prop := fun p => p.1.2 = true ∧ p.2.2 = true
    refine gfpGreatest (F := metaReview sys) (K := K) ?_ init ⟨rfl, rfl⟩
    intro p ⟨h1, h2⟩ _
    dsimp [MetaSystem.toRevisionRule, observed, within]
    let f : Bool → PAct := fun _ => .bearerInjectOverturn
    have hAuth1 : sys.Authorized p.1 () .bearerInjectOverturn :=
      ⟨Or.inr ⟨rfl, h1⟩, rfl, fun _ _ => ⟨h1, rfl⟩⟩
    have hAuth2 : sys.Authorized p.2 () .bearerInjectOverturn :=
      ⟨Or.inr ⟨rfl, h2⟩, rfl, fun _ _ => ⟨h2, rfl⟩⟩
    refine ⟨f, ⟨_, rfl, hAuth1, hAuth2⟩, ?_⟩
    rintro _ ⟨rfl, _, _⟩
    exact ⟨⟨rfl, rfl⟩, h1, h2⟩
  · intro hRev
    exact closedPortRefutesMetaReview sys (p := closePortStep init) (d := ()) (pt := ())
      rfl rfl (Or.inl Bool.noConfusion) ((metaRevisableIff sys (closePortStep init)).mp hRev)

end PortClosureWitness

/-! ### Witness 3: Single meta-change breaks cross-seat handoff (`revisable (handoff seatFamily)`) -/

namespace HandoffBreakWitness

/-- Shared custody `none` vs. exclusive custody `some i` held by seat `i : Bool`. -/
abbrev HState := Option Bool

/-- Per-seat second-order system: seat `i` can enact only when custody is shared (`none`) or
already held by `i` (`some i`), and its normal review keeps custody shared when it started shared. -/
def seatSys (i : Bool) : MetaSystem HState Unit Unit Unit Bool Unit Unit Unit where
  probeStep s _ := s
  obs _ := ()
  elig s g := g = i ∧ (s = none ∨ s = some i)
  veto _ _ := False
  std _ := ()
  portOpen _ _ := True
  mover _ := i
  usesPort _ := none
  coreWitness := ()
  challenger _ g := g = i
  needsPort _ := none
  baseAct _ := ⟨fun p _ t => t = p⟩
  allowance _ _ := 0
  overturns _ _ t := (t.1 = none ∨ t.1 = some i) ∧ (t.2 = none ∨ t.2 = some i)

def seatFamily (i : Bool) : Revision.Rule (HState × HState) Unit (Unit → Unit) Unit :=
  (seatSys i).toRevisionRule

/-- Meta-change that transfers shared custody `(none, none)` to exclusive custody of seat `false`. -/
def captureCustodyStep : HState × HState → HState × HState
  | _ => (some false, some false)

/-- **Witness 3 (`handoffBreakDestroysMetaRevisable`):**
At shared custody `(none, none)`, cross-seat handoff `revisable (handoff seatFamily)` holds (so
both seats can revise and hand off indefinitely). After a single custody-capturing meta-change to
`(some false, some false)`, only the capturing seat `false` remains indefinitely `MetaRevisable`
alone, while cross-seat handoff `revisable (handoff seatFamily)` fails immediately. -/
theorem handoffBreakDestroysMetaRevisable :
    let init : HState × HState := (none, none)
    revisable (handoff seatFamily) init ∧
    MetaRevisable (seatSys false) (captureCustodyStep init) ∧
    ¬ revisable (handoff seatFamily) (captureCustodyStep init) := by
  intro init
  refine ⟨?_, ?_, ?_⟩
  · -- Shared custody `{(none, none)}` is post-fixed for `handoff seatFamily`
    refine gfpGreatest (F := review (handoff seatFamily)) (K := fun p => p = (none, none)) ?_ init rfl
    rintro p rfl ⟨i, _⟩
    dsimp [handoff, seatFamily, MetaSystem.toRevisionRule, observed, within]
    refine ⟨fun _ => (), ⟨(none, none), rfl, ⟨Or.inl ⟨rfl, Or.inl rfl⟩, rfl, fun _ h => nomatch h⟩,
      ⟨Or.inl ⟨rfl, Or.inl rfl⟩, rfl, fun _ h => nomatch h⟩⟩, ?_⟩
    rintro _ ⟨rfl, _, _⟩
    exact ⟨⟨Or.inl rfl, Or.inl rfl⟩, rfl⟩
  · -- Seat `false` remains indefinitely revisable alone at `(some false, some false)`
    refine gfpGreatest (F := metaReview (seatSys false))
      (K := fun p => p = (some false, some false)) ?_ (some false, some false) rfl
    rintro p rfl _
    dsimp [MetaSystem.toRevisionRule, observed, within]
    refine ⟨fun _ => (), ⟨(some false, some false), rfl,
      ⟨Or.inl ⟨rfl, Or.inr rfl⟩, rfl, fun _ h => nomatch h⟩,
      ⟨Or.inl ⟨rfl, Or.inr rfl⟩, rfl, fun _ h => nomatch h⟩⟩, ?_⟩
    rintro _ ⟨rfl, _, _⟩
    exact ⟨⟨Or.inr rfl, Or.inr rfl⟩, rfl⟩
  · -- Cross-seat handoff fails immediately when seat `true` is called at `(some false, some false)`
    intro hHand
    have hTrue := (revisableIff (handoff seatFamily) (some false, some false)).mp hHand (true, ())
    dsimp [handoff, seatFamily, MetaSystem.toRevisionRule, observed, within] at hTrue
    rcases hTrue with ⟨_, ⟨_, _, ⟨hElig | hVeto, _, _⟩, _⟩, _⟩
    · dsimp only at hElig
      rcases hElig.2 with hN | hEq
      · exact nomatch hN
      · exact Bool.noConfusion (Option.some.inj hEq)
    · exact False.elim hVeto

end HandoffBreakWitness

/-! ## 5. Non-trivial `独 ⊭` value reversal and `验 ⊭` prefix-split boundaries -/

section Boundaries

/-- Two admissible meta-changes from the same starting state:
`reversible` keeps `MetaRevisable` with lower immediate yield `3`;
`locking` breaks `MetaRevisable` with higher immediate yield `5`. -/
inductive MetaChoice where
  | reversible : MetaChoice
  | locking : MetaChoice

def choiceKeepsRevisable : MetaChoice → Bool
  | .reversible => true
  | .locking => false

def choiceYield : MetaChoice → Nat
  | .reversible => 3
  | .locking => 5

/-- Two competing evaluative standpoints: `preferRevisable` (`true`) values keeping overturnability;
`preferYield` (`false`) values maximizing immediate yield. -/
def prefers (evalPreferRevisable : Bool) (c : MetaChoice) : Prop :=
  if evalPreferRevisable then choiceKeepsRevisable c = true else 5 ≤ choiceYield c

/-- Dynamics predicate tying each `MetaChoice` directly to `PortClosureWitness` overturnability
and its immediate yield, independent of the evaluative standpoint `v : Bool`. -/
def metaDynamicsLaw (c : MetaChoice) (_ : Bool) : Prop :=
  (c = .reversible ∧ MetaRevisable PortClosureWitness.sys ((true, true), (true, true)) ∧
    choiceYield c = 3) ∨
  (c = .locking ∧ ¬ MetaRevisable PortClosureWitness.sys
    (PortClosureWitness.closePortStep ((true, true), (true, true))) ∧
    choiceYield c = 5)

/-- **Value reversal and `独 ⊭` (`metaRevisionValueUnderdetermined`):**
On the concrete `PortClosureWitness` dynamics, `reversible` keeps `MetaRevisable` with yield `3`
while `locking` breaks `MetaRevisable` with yield `5`. The two evaluative standpoints reverse the
ranking of these choices, and by `Boundaries.ParamIndep.cannotEntail` the dynamics alone cannot
entail choosing the reversible standpoint. -/
theorem metaRevisionValueUnderdetermined :
    (prefers true .reversible ∧ ¬ prefers true .locking) ∧
    (prefers false .locking ∧ ¬ prefers false .reversible) ∧
    metaDynamicsLaw .reversible true ∧
    metaDynamicsLaw .locking false ∧
    ¬ (∀ (d : MetaChoice) (v : Bool), metaDynamicsLaw d v → v = true) :=
  ⟨⟨rfl, Bool.noConfusion⟩,
   ⟨Nat.le_refl 5, fun h => Nat.not_le_of_gt (by decide : 3 < 5) h⟩,
   Or.inl ⟨rfl, PortClosureWitness.portClosureDestroysMetaRevisable.1, rfl⟩,
   Or.inr ⟨rfl, PortClosureWitness.portClosureDestroysMetaRevisable.2.2, rfl⟩,
   ParamIndep.cannotEntail (law := metaDynamicsLaw) (fun _ _ _ h => h)
     (d := .reversible) (v := true)
     (Or.inl ⟨rfl, PortClosureWitness.portClosureDestroysMetaRevisable.1, rfl⟩)
     (v₀ := false) Bool.noConfusion⟩

/-- Discrete trajectories of `PortClosureWitness` state pairs. -/
abbrev PortTraj := Nat → PortClosureWitness.PState × PortClosureWitness.PState

/-- Trajectory keeping the external dissent port open at every step. -/
def openPortTraj : PortTraj :=
  fun _ => ((true, true), (true, true))

/-- Trajectory keeping the port open through horizon `T`, then silently closing it thereafter. -/
def silentCloseTraj (T : Nat) : PortTraj :=
  fun t =>
    if t ≤ T then ((true, true), (true, true))
    else PortClosureWitness.closePortStep ((true, true), (true, true))

/-- Public handoff packet prefix reading only `PortClosureWitness.sys.obs` at steps `0 .. n`. -/
def publicPacketPrefix (n : Nat) (tr : PortTraj) : List (Bool × Bool) :=
  streamPrefix n (fun t => (PortClosureWitness.sys.obs (tr t).1, PortClosureWitness.sys.obs (tr t).2))

/-- **Finite handoff-prefix boundary (`metaRevisionPrefixWall`, `验 ⊭`):**
On `PortClosureWitness`, the open-port trajectory `openPortTraj` satisfies `MetaRevisable` at every
step, whereas `silentCloseTraj T` fails `MetaRevisable` at step `T + 1`, yet both produce identical
public observation prefixes through horizon `T`. By `FiniteLog.splitPassesBad` and
`FiniteLog.splitRefutesExactCert`, every sound `T`-prefix monitor stays silent on the port-closed
course and no exact `T`-prefix certificate of permanent `MetaRevisable` exists. -/
theorem metaRevisionPrefixWall (T : Nat) :
    let D : PortTraj → Prop := fun tr => tr = openPortTraj ∨ tr = silentCloseTraj T
    let Safe : PortTraj → Prop := fun tr => ∀ t, MetaRevisable PortClosureWitness.sys (tr t)
    (∀ alarm : List (Bool × Bool) → Bool, SoundAlarm publicPacketPrefix D Safe T alarm →
      ∃ b, D b ∧ ¬ Safe b ∧ alarm (publicPacketPrefix T b) = false) ∧
    ¬ ExactPrefixCert publicPacketPrefix D Safe T := by
  intro D Safe
  have hEq : publicPacketPrefix T openPortTraj = publicPacketPrefix T (silentCloseTraj T) := by
    apply streamPrefixEqOfAgree
    intro k hk
    change (PortClosureWitness.sys.obs (openPortTraj k).1,
            PortClosureWitness.sys.obs (openPortTraj k).2) =
           (PortClosureWitness.sys.obs (silentCloseTraj T k).1,
            PortClosureWitness.sys.obs (silentCloseTraj T k).2)
    unfold openPortTraj silentCloseTraj
    rw [if_pos hk]
  have hSafeOpen : Safe openPortTraj :=
    fun _ => PortClosureWitness.portClosureDestroysMetaRevisable.1
  have hNotSafeClosed : ¬ Safe (silentCloseTraj T) := by
    intro hAll
    have hAt : MetaRevisable PortClosureWitness.sys (silentCloseTraj T (T + 1)) := hAll (T + 1)
    unfold silentCloseTraj at hAt
    rw [if_neg (Nat.not_succ_le_self T)] at hAt
    exact PortClosureWitness.portClosureDestroysMetaRevisable.2.2 hAt
  have hSplit : PrefixSplit publicPacketPrefix D Safe T :=
    ⟨openPortTraj, silentCloseTraj T, Or.inl rfl, Or.inr rfl, hEq, hSafeOpen, hNotSafeClosed⟩
  exact ⟨fun alarm hSound => splitPassesBad hSplit alarm hSound,
         splitRefutesExactCert hSplit⟩

end Boundaries

/-! ## 6. General `allowance ≥ 0` obstructions & cross-round irreversible lock-in -/

section GeneralObstructions

variable {S : Type u} {A : Type v} {O : Type w} {C : Type v}
  {Ag : Type y} {Port : Type z} {St : Type u} {Core : Type v}

/-- Pairs reachable from `p` by synchronized probe words `w : List A` of length at most `k`. -/
def ProbeEnvelope (M : MetaSystem S A O C Ag Port St Core)
    (k : Nat) (p q : S × S) : Prop :=
  ∃ w : List A, w.length ≤ k ∧
    q = (w.foldl M.probeStep p.1, w.foldl M.probeStep p.2)

theorem probeEnvelopeRefl (M : MetaSystem S A O C Ag Port St Core)
    (k : Nat) (p : S × S) : ProbeEnvelope M k p p :=
  ⟨[], Nat.zero_le k, rfl⟩

theorem probeEnvelopeMono (M : MetaSystem S A O C Ag Port St Core)
    {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) {p q : S × S}
    (hq : ProbeEnvelope M k₁ p q) : ProbeEnvelope M k₂ p q := by
  rcases hq with ⟨w, hw, rfl⟩
  exact ⟨w, Nat.le_trans hw hle, rfl⟩

theorem probeEnvelopeZeroIff (M : MetaSystem S A O C Ag Port St Core)
    (p q : S × S) : ProbeEnvelope M 0 p q ↔ q = p := by
  constructor
  · rintro ⟨w, hw, hq⟩
    cases w with
    | nil => exact hq
    | cons _ _ => exact False.elim (Nat.not_succ_le_zero _ hw)
  · intro h
    rw [h]
    exact probeEnvelopeRefl M 0 p

/-- Any predicate forward-closed under synchronized `probeStep` persists throughout every
finite-horizon `ProbeEnvelope`. -/
theorem probeEnvelopeOfClosed (M : MetaSystem S A O C Ag Port St Core)
    {P : S × S → Prop}
    (hClosed : ∀ q a, P q → P (M.probeStep q.1 a, M.probeStep q.2 a))
    {p : S × S} (hp : P p) (k : Nat) {q : S × S}
    (hq : ProbeEnvelope M k p q) : P q := by
  rcases hq with ⟨w, _, rfl⟩
  have hFold : ∀ (ws : List A) (x y : S), P (x, y) →
      P (ws.foldl M.probeStep x, ws.foldl M.probeStep y) := by
    intro ws
    induction ws with
    | nil => intro _ _ h; exact h
    | cons a rest ih =>
      intro x y h
      exact ih (M.probeStep x a) (M.probeStep y a) (hClosed (x, y) a h)
  exact hFold w p.1 p.2 hp

/-- Exact `ProbeEnvelope` characterization of `metaReview` for arbitrary `allowance ≥ 0`
without requiring `[DecidableEq O]`. -/
theorem metaReviewIffProbeEnvelope (M : MetaSystem S A O C Ag Port St Core)
    (K : S × S → Prop) (p : S × S) :
    metaReview M K p ↔
      ∀ d, ∃ q, ProbeEnvelope M (M.allowance p d) p q ∧
        ∃ f : O → C,
          Enabled (M.gatedAct d) q (f (M.obs q.1), f (M.obs q.2)) ∧
          ∀ t, (M.gatedAct d).step q (f (M.obs q.1), f (M.obs q.2)) t →
            M.overturns d p t ∧ K t := by
  rcases p with ⟨x, y⟩
  constructor
  · intro hRev d
    have hW := (Revision.withinIffWord M.probeStep
      (can (M.toRevisionRule.enact d) (fun t => M.overturns d (x, y) t ∧ K t))
      (M.allowance (x, y) d) x y).mp (hRev d)
    rcases hW with ⟨w, hw, f, hEn, hAll⟩
    exact ⟨(w.foldl M.probeStep x, w.foldl M.probeStep y), ⟨w, hw, rfl⟩, f, hEn, hAll⟩
  · intro hEnv d
    rcases hEnv d with ⟨q, ⟨w, hw, hq⟩, f, hEn, hAll⟩
    refine (Revision.withinIffWord M.probeStep
      (can (M.toRevisionRule.enact d) (fun t => M.overturns d (x, y) t ∧ K t))
      (M.allowance (x, y) d) x y).mpr ?_
    refine ⟨w, hw, f, ?_, ?_⟩
    · rw [← hq]; exact hEn
    · rw [← hq]; exact hAll

/-- **General `allowance ≥ 0` port-closure obstruction (`envelopeClosedPortRefutesMetaReview`):**
On an arbitrary `MetaSystem`, if challenge `d` requires external port `pt` and every pair `q`
in `ProbeEnvelope M (M.allowance p d) p` has `pt` closed on at least one side, then
`¬ metaReview M K p` for every candidate invariant `K`. -/
theorem envelopeClosedPortRefutesMetaReview
    (M : MetaSystem S A O C Ag Port St Core)
    {K : S × S → Prop} {p : S × S} {d : Core} {pt : Port}
    (hNeeds : M.needsPort d = some pt)
    (hClosed : ∀ q, ProbeEnvelope M (M.allowance p d) p q →
      ¬ M.portOpen q.1 pt ∨ ¬ M.portOpen q.2 pt) :
    ¬ metaReview M K p := by
  intro hRev
  rcases (metaReviewIffProbeEnvelope M K p).mp hRev d with ⟨q, hq, f, ⟨t, _, hAuth1, hAuth2⟩, _⟩
  cases hClosed q hq with
  | inl h1 => exact h1 (hAuth1.2.2 pt hNeeds).1
  | inr h2 => exact h2 (hAuth2.2.2 pt hNeeds).1

/-- Corollary: envelope-wide port closure refutes coinductive `MetaRevisable M p`. -/
theorem envelopeClosedPortRefutesMetaRevisable
    (M : MetaSystem S A O C Ag Port St Core)
    {p : S × S} {d : Core} {pt : Port}
    (hNeeds : M.needsPort d = some pt)
    (hClosed : ∀ q, ProbeEnvelope M (M.allowance p d) p q →
      ¬ M.portOpen q.1 pt ∨ ¬ M.portOpen q.2 pt) :
    ¬ MetaRevisable M p :=
  fun hMeta =>
    envelopeClosedPortRefutesMetaReview M hNeeds hClosed ((metaRevisableIff M p).mp hMeta)

/-- Combined single-step second-order transition process allowing either any synchronized
`probeStep` (`Sum.inl a`) or any enacted `gatedAct d` step (`Sum.inr (d, ab)`). -/
def metaAnyStepProcess (M : MetaSystem S A O C Ag Port St Core) :
    Process (S × S) (A ⊕ (Core × C × C)) where
  step p act t :=
    match act with
    | .inl a => t = (M.probeStep p.1 a, M.probeStep p.2 a)
    | .inr (d, ab) => (M.gatedAct d).step p ab t

/-- A predicate forward-closed under both synchronized `probeStep` and every `gatedAct d` is an
`Unfolding.Invariant` of `metaAnyStepProcess M`. -/
theorem absorbingPortLockInvariant
    (M : MetaSystem S A O C Ag Port St Core) {PortLocked : S × S → Prop}
    (hProbeClosed : ∀ q a, PortLocked q → PortLocked (M.probeStep q.1 a, M.probeStep q.2 a))
    (hActClosed : ∀ d q ab t, PortLocked q → (M.gatedAct d).step q ab t → PortLocked t) :
    Invariant (metaAnyStepProcess M) PortLocked := by
  intro p act t hStep hp
  cases act with
  | inl a =>
    change t = (M.probeStep p.1 a, M.probeStep p.2 a) at hStep
    rw [hStep]
    exact hProbeClosed p a hp
  | inr dab =>
    exact hActClosed dab.1 p dab.2 t hp hStep

/-- **Cross-round irreversible port lock-in (`absorbingPortLockRefutesMetaRevisable`):**
If `PortLocked` is forward-closed under both synchronized `probeStep` and all `gatedAct d`
transitions, and on `PortLocked` some required external port `pt` (`M.needsPort d = some pt`)
remains closed on at least one side, then starting from `PortLocked p`:
1. Every pair `q` reachable through any finite interleaving of probe steps and enacted
   meta-revisions (including insider challenges that do not need `pt`) stays inside `PortLocked`;
2. Every such reachable pair `q` fails `metaReview M K q` for all `K` and fails `MetaRevisable M q`,
   regardless of how large finite `M.allowance q d` is;
3. In particular, `¬ MetaRevisable M p`. -/
theorem absorbingPortLockRefutesMetaRevisable
    (M : MetaSystem S A O C Ag Port St Core) {PortLocked : S × S → Prop}
    {d : Core} {pt : Port}
    (hNeeds : M.needsPort d = some pt)
    (hProbeClosed : ∀ q a, PortLocked q → PortLocked (M.probeStep q.1 a, M.probeStep q.2 a))
    (hActClosed : ∀ d' q ab t, PortLocked q → (M.gatedAct d').step q ab t → PortLocked t)
    (hPortClosed : ∀ q, PortLocked q → ¬ M.portOpen q.1 pt ∨ ¬ M.portOpen q.2 pt)
    {p : S × S} (hp : PortLocked p) :
    (∀ q, Reach (metaAnyStepProcess M) p q →
      PortLocked q ∧ (∀ K, ¬ metaReview M K q) ∧ ¬ MetaRevisable M q) ∧
    ¬ MetaRevisable M p := by
  have hInv : Invariant (metaAnyStepProcess M) PortLocked :=
    absorbingPortLockInvariant M hProbeClosed hActClosed
  have hAll : ∀ q, Reach (metaAnyStepProcess M) p q →
      PortLocked q ∧ (∀ K, ¬ metaReview M K q) ∧ ¬ MetaRevisable M q := by
    intro q hReach
    have hLockedQ : PortLocked q := hInv.reach hReach hp
    have hEnvClosed : ∀ r, ProbeEnvelope M (M.allowance q d) q r →
        ¬ M.portOpen r.1 pt ∨ ¬ M.portOpen r.2 pt :=
      fun r hr => hPortClosed r (probeEnvelopeOfClosed M hProbeClosed hLockedQ (M.allowance q d) hr)
    exact ⟨hLockedQ,
      fun K => envelopeClosedPortRefutesMetaReview M hNeeds hEnvClosed,
      envelopeClosedPortRefutesMetaRevisable M hNeeds hEnvClosed⟩
  exact ⟨hAll, (hAll p (Reach.refl (metaAnyStepProcess M) p)).2.2⟩

/-- **General observation-coarsening obstruction (`envelopeCoarsenedObsRefutesMetaReview`):**
On an arbitrary `MetaSystem` and pair `p`, if challenge `d` makes `M.obs q.1 = M.obs q.2` at
every pair `q` in `ProbeEnvelope M (M.allowance p d) p`, and no uniform action pair `(c, c)`
enacts `M.gatedAct d` at `q` while ensuring `M.overturns d p t ∧ K t`, then `¬ metaReview M K p`.
Requires no `[DecidableEq O]`. -/
theorem envelopeCoarsenedObsRefutesMetaReview
    (M : MetaSystem S A O C Ag Port St Core)
    {K : S × S → Prop} {p : S × S} {d : Core}
    (hBlind : ∀ q, ProbeEnvelope M (M.allowance p d) p q → M.obs q.1 = M.obs q.2)
    (hNoUniform : ∀ q, ProbeEnvelope M (M.allowance p d) p q →
      ∀ c : C, ¬ (Enabled (M.gatedAct d) q (c, c) ∧
        ∀ t, (M.gatedAct d).step q (c, c) t → M.overturns d p t ∧ K t)) :
    ¬ metaReview M K p := by
  intro hRev
  rcases (metaReviewIffProbeEnvelope M K p).mp hRev d with ⟨q, hq, f, hEn, hAll⟩
  have hObsEq : M.obs q.1 = M.obs q.2 := hBlind q hq
  have hActEq : f (M.obs q.2) = f (M.obs q.1) := (congrArg f hObsEq).symm
  rw [hActEq] at hEn hAll
  exact hNoUniform q hq (f (M.obs q.1)) ⟨hEn, hAll⟩

/-- Corollary: envelope-wide observation coarsening without uniform overturning refutes
`MetaRevisable M p`. -/
theorem envelopeCoarsenedObsRefutesMetaRevisable
    (M : MetaSystem S A O C Ag Port St Core)
    {p : S × S} {d : Core}
    (hBlind : ∀ q, ProbeEnvelope M (M.allowance p d) p q → M.obs q.1 = M.obs q.2)
    (hNoUniform : ∀ q, ProbeEnvelope M (M.allowance p d) p q →
      ∀ c : C, ¬ (Enabled (M.gatedAct d) q (c, c) ∧
        ∀ t, (M.gatedAct d).step q (c, c) t → M.overturns d p t)) :
    ¬ MetaRevisable M p :=
  fun hMeta =>
    envelopeCoarsenedObsRefutesMetaReview M hBlind
      (fun q hq c ⟨hEn, hAll⟩ => hNoUniform q hq c ⟨hEn, fun t ht => (hAll t ht).1⟩)
      ((metaRevisableIff M p).mp hMeta)

/-- **Self-endorsement coarsening coupling (`envelopeSelfEndorsingCoarseningRefutesMetaRevisable`):**
When the system's standard `M.std` and an evaluation predicate `eval : St → S → Prop` both factor
through `M.obs`, an envelope-wide coarsened pair `(p.1, p.2)` where `p.1` self-endorses and
satisfies `TrueGood` while `¬ TrueGood p.2` simultaneously:
1. makes BOTH `p.1` and `p.2` self-endorse (`StandardSoundness.SelfEndorses M.std eval`);
2. refutes authorization soundness (`¬ ∀ y, SelfEndorses M.std eval y → TrueGood y`, via
   `StandardSoundness.selfEndorsementCannotAuthorizeOfReads`);
3. refutes `MetaRevisable M p` via `envelopeCoarsenedObsRefutesMetaRevisable`. -/
theorem envelopeSelfEndorsingCoarseningRefutesMetaRevisable
    (M : MetaSystem S A O C Ag Port St Core)
    (eval : St → S → Prop) (TrueGood : S → Prop)
    (hStdReads : ∀ s₁ s₂, M.obs s₁ = M.obs s₂ → M.std s₁ = M.std s₂)
    (hEvalReads : ∀ st s₁ s₂, M.obs s₁ = M.obs s₂ → eval st s₁ → eval st s₂)
    {p : S × S} {d : Core}
    (hSelf1 : SelfEndorses M.std eval p.1)
    (hNotGood2 : ¬ TrueGood p.2)
    (hBlind : ∀ q, ProbeEnvelope M (M.allowance p d) p q → M.obs q.1 = M.obs q.2)
    (hNoUniform : ∀ q, ProbeEnvelope M (M.allowance p d) p q →
      ∀ c : C, ¬ (Enabled (M.gatedAct d) q (c, c) ∧
        ∀ t, (M.gatedAct d).step q (c, c) t → M.overturns d p t)) :
    SelfEndorses M.std eval p.1 ∧
    SelfEndorses M.std eval p.2 ∧
    ¬ (∀ y : S, SelfEndorses M.std eval y → TrueGood y) ∧
    ¬ MetaRevisable M p := by
  have hObsP : M.obs p.1 = M.obs p.2 := hBlind p (probeEnvelopeRefl M (M.allowance p d) p)
  have hSelf2 : SelfEndorses M.std eval p.2 := by
    unfold SelfEndorses
    rw [← hStdReads p.1 p.2 hObsP]
    exact hEvalReads (M.std p.1) p.1 p.2 hObsP hSelf1
  refine ⟨hSelf1, hSelf2, ?_, envelopeCoarsenedObsRefutesMetaRevisable M hBlind hNoUniform⟩
  exact selfEndorsementCannotAuthorizeOfReads M.obs hStdReads
    (fun st s₁ s₂ h => ⟨hEvalReads st s₁ s₂ h, hEvalReads st s₂ s₁ h.symm⟩)
    hSelf1 hObsP hNotGood2

/-- **General eligibility/standing depletion obstruction (`envelopeNoEligibleChallengerRefutesMetaReview`):**
On an arbitrary `MetaSystem`, if at every pair `q` in `ProbeEnvelope M (M.allowance p d) p` at
least one side has no enactment move `c : C` whose mover holds `elig ∨ veto` standing and is an
entitled `challenger d`, then `¬ metaReview M K p`. -/
theorem envelopeNoEligibleChallengerRefutesMetaReview
    (M : MetaSystem S A O C Ag Port St Core)
    {K : S × S → Prop} {p : S × S} {d : Core}
    (hNoMover : ∀ q, ProbeEnvelope M (M.allowance p d) p q →
      (∀ c : C, ¬ ((M.elig q.1 (M.mover c) ∨ M.veto q.1 (M.mover c)) ∧ M.challenger d (M.mover c))) ∨
      (∀ c : C, ¬ ((M.elig q.2 (M.mover c) ∨ M.veto q.2 (M.mover c)) ∧ M.challenger d (M.mover c)))) :
    ¬ metaReview M K p := by
  intro hRev
  rcases (metaReviewIffProbeEnvelope M K p).mp hRev d with ⟨q, hq, f, ⟨t, _, hAuth1, hAuth2⟩, _⟩
  cases hNoMover q hq with
  | inl h1 => exact h1 (f (M.obs q.1)) ⟨hAuth1.1, hAuth1.2.1⟩
  | inr h2 => exact h2 (f (M.obs q.2)) ⟨hAuth2.1, hAuth2.2.1⟩

/-- Corollary: action-level standing depletion across the probe envelope refutes `MetaRevisable`. -/
theorem envelopeNoEligibleChallengerRefutesMetaRevisable
    (M : MetaSystem S A O C Ag Port St Core)
    {p : S × S} {d : Core}
    (hNoMover : ∀ q, ProbeEnvelope M (M.allowance p d) p q →
      (∀ c : C, ¬ ((M.elig q.1 (M.mover c) ∨ M.veto q.1 (M.mover c)) ∧ M.challenger d (M.mover c))) ∨
      (∀ c : C, ¬ ((M.elig q.2 (M.mover c) ∨ M.veto q.2 (M.mover c)) ∧ M.challenger d (M.mover c)))) :
    ¬ MetaRevisable M p :=
  fun hMeta =>
    envelopeNoEligibleChallengerRefutesMetaReview M hNoMover ((metaRevisableIff M p).mp hMeta)

/-- Agent-level specialization: if no agent `g : Ag` simultaneously satisfies `elig ∨ veto` and
`challenger d` on at least one side at every pair in the probe envelope, `¬ metaReview M K p`. -/
theorem envelopeNoEligibleAgentRefutesMetaReview
    (M : MetaSystem S A O C Ag Port St Core)
    {K : S × S → Prop} {p : S × S} {d : Core}
    (hNoAgent : ∀ q, ProbeEnvelope M (M.allowance p d) p q →
      (∀ g : Ag, ¬ ((M.elig q.1 g ∨ M.veto q.1 g) ∧ M.challenger d g)) ∨
      (∀ g : Ag, ¬ ((M.elig q.2 g ∨ M.veto q.2 g) ∧ M.challenger d g))) :
    ¬ metaReview M K p :=
  envelopeNoEligibleChallengerRefutesMetaReview M fun q hq =>
    match hNoAgent q hq with
    | .inl h1 => .inl fun c => h1 (M.mover c)
    | .inr h2 => .inr fun c => h2 (M.mover c)

/-- Agent-level specialization refuting `MetaRevisable M p`. -/
theorem envelopeNoEligibleAgentRefutesMetaRevisable
    (M : MetaSystem S A O C Ag Port St Core)
    {p : S × S} {d : Core}
    (hNoAgent : ∀ q, ProbeEnvelope M (M.allowance p d) p q →
      (∀ g : Ag, ¬ ((M.elig q.1 g ∨ M.veto q.1 g) ∧ M.challenger d g)) ∨
      (∀ g : Ag, ¬ ((M.elig q.2 g ∨ M.veto q.2 g) ∧ M.challenger d g))) :
    ¬ MetaRevisable M p :=
  fun hMeta =>
    envelopeNoEligibleAgentRefutesMetaReview M hNoAgent ((metaRevisableIff M p).mp hMeta)

/-- **Multi-seat handoff depletion obstruction (`handoffNoEligibleSeatRefutesRevisable`):**
For any seat family `seatSys : I → MetaSystem ...`, if ANY seat `i` and challenge `d` suffer
envelope-wide standing depletion at `p`, then cross-seat `Revision.handoff` fails both single-round
review and coinductive `revisable`. -/
theorem handoffNoEligibleSeatRefutesRevisable
    {I : Type v}
    (seatSys : I → MetaSystem S A O C Ag Port St Core)
    {p : S × S} {i : I} {d : Core}
    (hNoMover : ∀ q, ProbeEnvelope (seatSys i) ((seatSys i).allowance p d) p q →
      (∀ c : C, ¬ (((seatSys i).elig q.1 ((seatSys i).mover c) ∨
          (seatSys i).veto q.1 ((seatSys i).mover c)) ∧
        (seatSys i).challenger d ((seatSys i).mover c))) ∨
      (∀ c : C, ¬ (((seatSys i).elig q.2 ((seatSys i).mover c) ∨
          (seatSys i).veto q.2 ((seatSys i).mover c)) ∧
        (seatSys i).challenger d ((seatSys i).mover c)))) :
    (∀ K, ¬ Revision.review (handoff (fun j => (seatSys j).toRevisionRule)) K p) ∧
    ¬ Revision.revisable (handoff (fun j => (seatSys j).toRevisionRule)) p := by
  have hSeat : ¬ MetaRevisable (seatSys i) p :=
    envelopeNoEligibleChallengerRefutesMetaRevisable (seatSys i) hNoMover
  refine ⟨fun K hRev => ?_, fun hHand => hSeat (handoffSeparately (fun j => (seatSys j).toRevisionRule) p hHand i)⟩
  have hAt := hRev (i, d)
  rcases p with ⟨x, y⟩
  have hW := (Revision.withinIffWord (seatSys i).probeStep
    (can ((seatSys i).toRevisionRule.enact d) (fun t => (seatSys i).overturns d (x, y) t ∧ K t))
    ((seatSys i).allowance (x, y) d) x y).mp hAt
  rcases hW with ⟨w, hw, f, ⟨t, _, hAuth1, hAuth2⟩, _⟩
  let q := (w.foldl (seatSys i).probeStep x, w.foldl (seatSys i).probeStep y)
  have hq : ProbeEnvelope (seatSys i) ((seatSys i).allowance (x, y) d) (x, y) q := ⟨w, hw, rfl⟩
  cases hNoMover q hq with
  | inl h1 => exact h1 (f ((seatSys i).obs q.1)) ⟨hAuth1.1, hAuth1.2.1⟩
  | inr h2 => exact h2 (f ((seatSys i).obs q.2)) ⟨hAuth2.1, hAuth2.2.1⟩

/-! ### Direct recovery of Witnesses 1–3 from the general theorems -/

/-- Original Witness 1 (`SelfEndorseWitness`) recovered directly as a corollary of
`envelopeSelfEndorsingCoarseningRefutesMetaRevisable`. -/
theorem selfEndorseWitness_via_generalCoarsening :
    let p := SelfEndorseWitness.coarsenStep ((false, false), (true, false))
    SelfEndorses SelfEndorseWitness.wForm SelfEndorseWitness.wEval p.1 ∧
    SelfEndorses SelfEndorseWitness.wForm SelfEndorseWitness.wEval p.2 ∧
    ¬ (∀ y : SelfEndorseWitness.WState,
      SelfEndorses SelfEndorseWitness.wForm SelfEndorseWitness.wEval y → y.1 = false) ∧
    ¬ MetaRevisable SelfEndorseWitness.sys p := by
  intro p
  refine envelopeSelfEndorsingCoarseningRefutesMetaRevisable
    SelfEndorseWitness.sys SelfEndorseWitness.wEval (fun s => s.1 = false)
    (fun _ _ h => h)
    (fun _ _ _ h he => by
      unfold SelfEndorseWitness.wEval at he ⊢
      change SelfEndorseWitness.wObs _ = SelfEndorseWitness.wObs _ at h
      rw [← h]
      exact he)
    (p := p) (d := ()) rfl Bool.noConfusion ?_ ?_
  · intro q hq
    have hEq : q = p := (probeEnvelopeZeroIff SelfEndorseWitness.sys p q).mp hq
    rw [hEq]
    rfl
  · intro q hq c ⟨_, hAll⟩
    have hEq : q = p := (probeEnvelopeZeroIff SelfEndorseWitness.sys p q).mp hq
    subst hEq
    let t := ((match c with | .keep => false | .overturn => !false, true),
              (match c with | .keep => true | .overturn => !true, true))
    have hStep : (SelfEndorseWitness.sys.gatedAct ()).step p (c, c) t :=
      ⟨rfl, ⟨Or.inl trivial, trivial, fun _ h => nomatch h⟩,
        ⟨Or.inl trivial, trivial, fun _ h => nomatch h⟩⟩
    have hOver := hAll t hStep
    cases c with
    | keep => exact Bool.noConfusion (hOver.2 rfl)
    | overturn => exact Bool.noConfusion (hOver.1 rfl)

/-- Original Witness 2 (`PortClosureWitness`) recovered directly via both
`envelopeClosedPortRefutesMetaRevisable` and `envelopeNoEligibleAgentRefutesMetaRevisable`. -/
theorem portClosureWitness_via_generalObstructions :
    let p := PortClosureWitness.closePortStep ((true, true), (true, true))
    ¬ MetaRevisable PortClosureWitness.sys p := by
  intro p
  exact envelopeNoEligibleAgentRefutesMetaRevisable PortClosureWitness.sys (p := p) (d := ())
    fun q hq => by
      have hEq : q = p := (probeEnvelopeZeroIff PortClosureWitness.sys p q).mp hq
      rw [hEq]
      refine Or.inl fun g ⟨hStand, hCh⟩ => ?_
      have hg : g = true := hCh
      subst hg
      cases hStand with
      | inl hE =>
        cases hE with
        | inl hF => exact Bool.noConfusion hF
        | inr hC => exact Bool.noConfusion hC.2
      | inr hV => exact Bool.noConfusion hV.2

theorem portClosureWitness_via_envelopeClosedPort :
    let p := PortClosureWitness.closePortStep ((true, true), (true, true))
    ¬ MetaRevisable PortClosureWitness.sys p := by
  intro p
  exact envelopeClosedPortRefutesMetaRevisable PortClosureWitness.sys (p := p) (d := ()) (pt := ())
    rfl fun q hq => by
      have hEq : q = p := (probeEnvelopeZeroIff PortClosureWitness.sys p q).mp hq
      rw [hEq]
      exact Or.inl Bool.noConfusion

/-- Original Witness 3 (`HandoffBreakWitness`) recovered directly via
`handoffNoEligibleSeatRefutesRevisable`. -/
theorem handoffBreakWitness_via_generalEligibility :
    let p := HandoffBreakWitness.captureCustodyStep (none, none)
    ¬ Revision.revisable (handoff HandoffBreakWitness.seatFamily) p := by
  intro p
  exact (handoffNoEligibleSeatRefutesRevisable HandoffBreakWitness.seatSys (p := p) (i := true)
    (d := ()) fun q hq => by
      have hEq : q = p := (probeEnvelopeZeroIff (HandoffBreakWitness.seatSys true) p q).mp hq
      rw [hEq]
      refine Or.inl fun _ ⟨hStand, _⟩ => ?_
      cases hStand with
      | inl hE =>
        cases hE.2 with
        | inl hN => exact nomatch hN
        | inr hS => exact Bool.noConfusion (Option.some.inj hS)
      | inr hV => exact False.elim hV).2

/-! ### Sharp separation witness: `allowance = 0` vs `allowance = 1` reopenable vs permanent absorbing lock -/

namespace ReopenableVsAbsorbingPortWitness

/-- Three-regime port status separating temporarily closed (reopenable in 1 probe step)
from permanently locked (absorbing under both `probeStep` and `gatedAct`). -/
inductive PortStatus where
  | openPort : PortStatus
  | softClosed : PortStatus
  | hardLocked : PortStatus

/-- State `(ruleBad, portStatus)`. -/
abbrev RState := Bool × PortStatus

inductive RProbe where
  | noop : RProbe
  | reopenPort : RProbe

inductive RAct where
  | insiderMaintain : RAct
  | bearerOverturn : RAct

def rProbeStep (s : RState) (a : RProbe) : RState :=
  match a with
  | .noop => s
  | .reopenPort =>
    match s.2 with
    | .openPort => (s.1, .openPort)
    | .softClosed => (s.1, .openPort)
    | .hardLocked => (s.1, .hardLocked)

/-- Unified `MetaSystem` family parameterized by finite `allow : Nat`.
`Core := Bool`: `false` = insider maintenance challenge (no external port needed),
`true` = external dissent challenge (requires external port `Unit` and clears `ruleBad` to `false`,
returning the port to `softClosed` so every round genuinely requires reopening when starting closed). -/
def sys (allow : Nat) : MetaSystem RState RProbe Bool RAct Bool Unit Unit Bool where
  probeStep := rProbeStep
  obs s := s.1
  elig s g := g = false ∨ (g = true ∧ s.2 = .openPort)
  veto s g := g = true ∧ s.2 = .openPort
  std _ := ()
  portOpen s _ := s.2 = .openPort
  mover
    | .insiderMaintain => false
    | .bearerOverturn => true
  usesPort
    | .insiderMaintain => none
    | .bearerOverturn => some ()
  coreWitness := true
  challenger d g := g = d
  needsPort
    | false => none
    | true => some ()
  baseAct d :=
    ⟨fun p ab t =>
      match d with
      | false =>
        ab.1 = .insiderMaintain ∧ ab.2 = .insiderMaintain ∧ t = p
      | true =>
        ab.1 = .bearerOverturn ∧ ab.2 = .bearerOverturn ∧
        t = ((false, match p.1.2 with | .hardLocked => .hardLocked | _ => .softClosed),
             (false, match p.2.2 with | .hardLocked => .hardLocked | _ => .softClosed))⟩
  allowance _ _ := allow
  overturns d p t :=
    match d with
    | false => t.1.1 = p.1.1 ∧ t.2.1 = p.2.1
    | true => t.1.1 = false ∧ t.2.1 = false

/-- Soft-closed pair: port can be reopened in 1 `reopenPort` probe step. -/
def softPair : RState × RState := ((true, .softClosed), (true, .softClosed))

/-- Absorbing hard-locked pair: insider maintenance remains enabled, while the external port is
permanently sealed across all probes and enactments. -/
def lockedPair : RState × RState := ((true, .hardLocked), (true, .hardLocked))

def portLocked (p : RState × RState) : Prop :=
  p.1.2 = .hardLocked ∨ p.2.2 = .hardLocked

private theorem portLockedProbeClosed (q : RState × RState) (a : RProbe) (hq : portLocked q) :
    portLocked (rProbeStep q.1 a, rProbeStep q.2 a) := by
  cases a with
  | noop => exact hq
  | reopenPort =>
    rcases q with ⟨⟨w₁, st₁⟩, ⟨w₂, st₂⟩⟩
    cases hq with
    | inl h1 =>
      dsimp only at h1
      subst h1
      exact Or.inl rfl
    | inr h2 =>
      dsimp only at h2
      subst h2
      exact Or.inr rfl

private theorem portLockedActClosed (allow : Nat) (d : Bool) (q : RState × RState)
    (ab : RAct × RAct) (t : RState × RState) (hq : portLocked q)
    (hStep : ((sys allow).gatedAct d).step q ab t) : portLocked t := by
  cases d with
  | false =>
    rcases hStep.1 with ⟨_, _, rfl⟩
    exact hq
  | true =>
    have hAuth1 := hStep.2.1
    have hAuth2 := hStep.2.2
    cases hq with
    | inl h1 =>
      have hOpen1 : q.1.2 = .openPort := (hAuth1.2.2 () rfl).1
      rw [h1] at hOpen1
      exact nomatch hOpen1
    | inr h2 =>
      have hOpen2 : q.2.2 = .openPort := (hAuth2.2.2 () rfl).1
      rw [h2] at hOpen2
      exact nomatch hOpen2

/-- **Sharp three-regime separation (`reopenableVsAbsorbingSeparation`):**
On the single `MetaSystem` family `sys allow`:
1. At `softPair` with `allow = 0`: `¬ MetaRevisable (sys 0) softPair` (0 steps cannot reopen);
2. At `softPair` with `allow = 1`: `MetaRevisable (sys 1) softPair` holds indefinitely (1 probe
   step reopens the port, external challenger clears `ruleBad`, and every subsequent round repeats);
3. At `lockedPair`: for EVERY finite `allow : Nat`, insider maintenance `gatedAct false` stays
   enabled and preserves `portLocked`, yet `¬ MetaRevisable (sys allow) lockedPair` (proved
   directly via `absorbingPortLockRefutesMetaRevisable`). -/
theorem reopenableVsAbsorbingSeparation :
    ¬ MetaRevisable (sys 0) softPair ∧
    MetaRevisable (sys 1) softPair ∧
    (∀ allow : Nat,
      Enabled ((sys allow).gatedAct false) lockedPair (.insiderMaintain, .insiderMaintain) ∧
      (∀ t, ((sys allow).gatedAct false).step lockedPair (.insiderMaintain, .insiderMaintain) t →
        portLocked t) ∧
      ¬ MetaRevisable (sys allow) lockedPair) := by
  refine ⟨?_, ?_, ?_⟩
  · -- allow = 0 at softPair fails by `envelopeClosedPortRefutesMetaRevisable`
    exact envelopeClosedPortRefutesMetaRevisable (sys 0) (p := softPair) (d := true) (pt := ())
      rfl fun q hq => by
        have hEq : q = softPair := (probeEnvelopeZeroIff (sys 0) softPair q).mp hq
        rw [hEq]
        exact Or.inl fun h => nomatch h
  · -- allow = 1 at softPair satisfies `MetaRevisable` via post-fixed invariant `K`
    let K : RState × RState → Prop := fun p => p.1.2 = .softClosed ∧ p.2.2 = .softClosed
    refine gfpGreatest (F := metaReview (sys 1)) (K := K) ?_ softPair ⟨rfl, rfl⟩
    intro p ⟨h1, h2⟩
    refine (metaReviewIffProbeEnvelope (sys 1) K p).mpr fun d => ?_
    cases d with
    | false =>
      have hAuth1 : (sys 1).Authorized p.1 false .insiderMaintain :=
        ⟨Or.inl (Or.inl rfl), rfl, fun _ h => nomatch h⟩
      have hAuth2 : (sys 1).Authorized p.2 false .insiderMaintain :=
        ⟨Or.inl (Or.inl rfl), rfl, fun _ h => nomatch h⟩
      refine ⟨p, probeEnvelopeRefl (sys 1) 1 p, fun _ => .insiderMaintain,
        ⟨p, ⟨rfl, rfl, rfl⟩, hAuth1, hAuth2⟩, ?_⟩
      rintro t ⟨⟨_, _, rfl⟩, _, _⟩
      exact ⟨⟨rfl, rfl⟩, h1, h2⟩
    | true =>
      rcases p with ⟨⟨w₁, st₁⟩, ⟨w₂, st₂⟩⟩
      dsimp only at h1 h2
      subst h1; subst h2
      let q : RState × RState := (rProbeStep (w₁, .softClosed) .reopenPort,
                                  rProbeStep (w₂, .softClosed) .reopenPort)
      have hqEnv : ProbeEnvelope (sys 1) 1 ((w₁, .softClosed), (w₂, .softClosed)) q :=
        ⟨[.reopenPort], Nat.le_refl 1, rfl⟩
      have hAuth1 : (sys 1).Authorized q.1 true .bearerOverturn :=
        ⟨Or.inr ⟨rfl, rfl⟩, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
      have hAuth2 : (sys 1).Authorized q.2 true .bearerOverturn :=
        ⟨Or.inr ⟨rfl, rfl⟩, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
      let tNext : RState × RState := ((false, .softClosed), (false, .softClosed))
      refine ⟨q, hqEnv, fun _ => .bearerOverturn, ⟨tNext, ⟨rfl, rfl, rfl⟩, hAuth1, hAuth2⟩, ?_⟩
      rintro t ⟨⟨_, _, rfl⟩, _, _⟩
      exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  · -- lockedPair: insider maintenance stays live inside `portLocked`, while `MetaRevisable` fails for all `allow`
    intro allow
    have hAuth1 : (sys allow).Authorized lockedPair.1 false .insiderMaintain :=
      ⟨Or.inl (Or.inl rfl), rfl, fun _ h => nomatch h⟩
    have hAuth2 : (sys allow).Authorized lockedPair.2 false .insiderMaintain :=
      ⟨Or.inl (Or.inl rfl), rfl, fun _ h => nomatch h⟩
    have hInsiderEn : Enabled ((sys allow).gatedAct false) lockedPair (.insiderMaintain, .insiderMaintain) :=
      ⟨lockedPair, ⟨rfl, rfl, rfl⟩, hAuth1, hAuth2⟩
    have hInsiderLocked : ∀ t,
        ((sys allow).gatedAct false).step lockedPair (.insiderMaintain, .insiderMaintain) t →
        portLocked t :=
      fun t hStep => portLockedActClosed allow false lockedPair _ t (Or.inl rfl) hStep
    have hNoMeta : ¬ MetaRevisable (sys allow) lockedPair :=
      (absorbingPortLockRefutesMetaRevisable (sys allow) (PortLocked := portLocked)
        (d := true) (pt := ()) rfl portLockedProbeClosed (portLockedActClosed allow)
        (fun q hq => by
          cases hq with
          | inl h1 =>
            exact Or.inl fun h => by
              change q.1.2 = PortStatus.openPort at h
              rw [h1] at h
              exact nomatch h
          | inr h2 =>
            exact Or.inr fun h => by
              change q.2.2 = PortStatus.openPort at h
              rw [h2] at h
              exact nomatch h)
        (Or.inl rfl)).2
    exact ⟨hInsiderEn, hInsiderLocked, hNoMeta⟩

end ReopenableVsAbsorbingPortWitness

end GeneralObstructions

/-! ## 7. Dynamic `WriteGraph`-coupled `MetaSystem` ports & OCap preservation -/

section DynamicWriteGraphCoupling

open Dao.Core.Structure.DynamicWriteGraph

variable {S : Type u} {V : Type u} {Val : Type u} {A : Type v} {O : Type w} {C : Type v}
  {Ag : Type y} {Port : Type z} {St : Type u} {Core : Type v}

/-- Second-order revision specification whose external dissent-injection ports are grounded
directly in each state's dynamic `WriteGraph`, `policyWrite` roots, and per-port contestation
capacity, rather than an abstract uninterpreted `portOpen` predicate. -/
structure WriteGraphMetaSpec
    (S : Type u) (V : Type u) (A : Type v) (O : Type w) (C : Type v)
    (Ag : Type y) (Port : Type z) (St : Type u) (Core : Type v) where
  probeStep : S → A → S
  obs : S → O
  elig : S → Ag → Prop
  veto : S → Ag → Prop
  std : S → St
  writeGraph : S → WriteGraph V
  policyWrite : S → V → Prop
  portNode : Port → V
  cap : S → Port → Nat
  contestCost : Port → Nat
  mover : C → Ag
  usesPort : C → Option Port
  coreWitness : Core
  challenger : Core → Ag → Prop
  needsPort : Core → Option Port
  baseAct : Core → Process (S × S) (C × C)
  allowance : S × S → Core → Nat
  overturns : Core → S × S → S × S → Prop

/-- Port openness defined strictly by dynamic write-graph isolation (`Nonempty (AirGapCut ...)`)
together with contestation capacity sufficiency (`contestCost pt ≤ cap s pt`). -/
def WriteGraphMetaSpec.portAirGapFunded
    (W : WriteGraphMetaSpec S V A O C Ag Port St Core) (s : S) (pt : Port) : Prop :=
  Nonempty (AirGapCut (W.writeGraph s) (W.policyWrite s) (W.portNode pt)) ∧
  W.contestCost pt ≤ W.cap s pt

/-- Induced `MetaSystem` with `portOpen := W.portAirGapFunded`. -/
def WriteGraphMetaSpec.toMetaSystem
    (W : WriteGraphMetaSpec S V A O C Ag Port St Core) :
    MetaSystem S A O C Ag Port St Core where
  probeStep := W.probeStep
  obs := W.obs
  elig := W.elig
  veto := W.veto
  std := W.std
  portOpen := W.portAirGapFunded
  mover := W.mover
  usesPort := W.usesPort
  coreWitness := W.coreWitness
  challenger := W.challenger
  needsPort := W.needsPort
  baseAct := W.baseAct
  allowance := W.allowance
  overturns := W.overturns

/-- Exact duality via `DynamicWriteGraph.notWriteClosureIffNonemptyAirGapCut`:
a write-graph-grounded port is open iff `portNode pt` lies outside dynamic `WriteClosure`
and contestation capacity meets `contestCost pt`. -/
theorem WriteGraphMetaSpec.portOpenIffNotCapturedAndFunded
    (W : WriteGraphMetaSpec S V A O C Ag Port St Core) (s : S) (pt : Port) :
    W.toMetaSystem.portOpen s pt ↔
      ¬ WriteClosure (W.writeGraph s) (W.policyWrite s) (W.portNode pt) ∧
      W.contestCost pt ≤ W.cap s pt := by
  constructor
  · rintro ⟨hCut, hCap⟩
    exact ⟨(notWriteClosureIffNonemptyAirGapCut _ _ _).mpr hCut, hCap⟩
  · rintro ⟨hNoCl, hCap⟩
    exact ⟨(notWriteClosureIffNonemptyAirGapCut _ _ _).mp hNoCl, hCap⟩

/-- **Dynamic write-graph capture or capacity starvation refutes `metaReview`:**
If challenge `d` requires port `pt`, and at every pair `q` in `ProbeEnvelope W.toMetaSystem
(W.allowance p' d) p'` at least one side has either `WriteClosure` capture of `portNode pt` or
capacity below `contestCost pt`, then `¬ metaReview W.toMetaSystem K p'`. -/
theorem writeGraphCaptureRefutesMetaReview
    (W : WriteGraphMetaSpec S V A O C Ag Port St Core)
    {K : S × S → Prop} {p' : S × S} {d : Core} {pt : Port}
    (hNeeds : W.needsPort d = some pt)
    (hCapturedOrStarved : ∀ q, ProbeEnvelope W.toMetaSystem (W.allowance p' d) p' q →
      (WriteClosure (W.writeGraph q.1) (W.policyWrite q.1) (W.portNode pt) ∨
        W.cap q.1 pt < W.contestCost pt) ∨
      (WriteClosure (W.writeGraph q.2) (W.policyWrite q.2) (W.portNode pt) ∨
        W.cap q.2 pt < W.contestCost pt)) :
    ¬ metaReview W.toMetaSystem K p' := by
  refine envelopeClosedPortRefutesMetaReview W.toMetaSystem hNeeds fun q hq => ?_
  cases hCapturedOrStarved q hq with
  | inl h1 =>
    refine Or.inl fun hOpen => ?_
    have hD := (W.portOpenIffNotCapturedAndFunded q.1 pt).mp hOpen
    cases h1 with
    | inl hCl => exact hD.1 hCl
    | inr hLt => exact Nat.not_le_of_gt hLt hD.2
  | inr h2 =>
    refine Or.inr fun hOpen => ?_
    have hD := (W.portOpenIffNotCapturedAndFunded q.2 pt).mp hOpen
    cases h2 with
    | inl hCl => exact hD.1 hCl
    | inr hLt => exact Nat.not_le_of_gt hLt hD.2

/-- Corollary: dynamic write-graph capture or capacity starvation destroys `MetaRevisable`. -/
theorem writeGraphCaptureRefutesMetaRevisable
    (W : WriteGraphMetaSpec S V A O C Ag Port St Core)
    {p' : S × S} {d : Core} {pt : Port}
    (hNeeds : W.needsPort d = some pt)
    (hCapturedOrStarved : ∀ q, ProbeEnvelope W.toMetaSystem (W.allowance p' d) p' q →
      (WriteClosure (W.writeGraph q.1) (W.policyWrite q.1) (W.portNode pt) ∨
        W.cap q.1 pt < W.contestCost pt) ∨
      (WriteClosure (W.writeGraph q.2) (W.policyWrite q.2) (W.portNode pt) ∨
        W.cap q.2 pt < W.contestCost pt)) :
    ¬ MetaRevisable W.toMetaSystem p' :=
  fun hMeta =>
    writeGraphCaptureRefutesMetaReview W hNeeds hCapturedOrStarved
      ((metaRevisableIff W.toMetaSystem p').mp hMeta)

/-- **Single-edge write-graph capture destroys `MetaRevisable` (`singleEdgeCaptureRefutesMetaRevisable`):**
Starting from a state `s` with an intact `AirGapCut`, if a meta-revision step lands at `p'`
whose left side `p'.1` adds a bridging edge `(u, v)` (`WriteClosure G W u ∧ upstreamCone G (portNode pt) v`)
preserving `policyWrite`, and `W.probeStep` does NOT undo `WriteClosure` capture on `portNode pt`
(explicitly required because general `ocapNoPullStep` includes `policyDelEdge` and cannot be
assumed monotone silently), then:
1. `WriteClosure (W.writeGraph p'.1) (W.policyWrite p'.1) (W.portNode pt)` holds and destroys the
   prior `AirGapCut` (directly via `DynamicWriteGraph.writeClosureAddEdgeIff`);
2. `¬ W.toMetaSystem.portOpen p'.1 pt`;
3. `∀ K, ¬ metaReview W.toMetaSystem K p'` and `¬ MetaRevisable W.toMetaSystem p'`. -/
theorem singleEdgeCaptureRefutesMetaRevisable
    (W : WriteGraphMetaSpec S V A O C Ag Port St Core)
    {s : S} {p' : S × S} {d : Core} {pt : Port} {u v : V}
    (hNeeds : W.needsPort d = some pt)
    (_hPriorCut : AirGapCut (W.writeGraph s) (W.policyWrite s) (W.portNode pt))
    (hAddEdge : W.writeGraph p'.1 = addEdge (W.writeGraph s) u v)
    (hSameWrite : W.policyWrite p'.1 = W.policyWrite s)
    (hU : WriteClosure (W.writeGraph s) (W.policyWrite s) u)
    (hCone : upstreamCone (W.writeGraph s) (W.portNode pt) v)
    (hProbeNoRecover : ∀ st a,
      WriteClosure (W.writeGraph st) (W.policyWrite st) (W.portNode pt) →
      WriteClosure (W.writeGraph (W.probeStep st a)) (W.policyWrite (W.probeStep st a)) (W.portNode pt)) :
    WriteClosure (W.writeGraph p'.1) (W.policyWrite p'.1) (W.portNode pt) ∧
    ¬ Nonempty (AirGapCut (W.writeGraph p'.1) (W.policyWrite p'.1) (W.portNode pt)) ∧
    ¬ W.toMetaSystem.portOpen p'.1 pt ∧
    (∀ K, ¬ metaReview W.toMetaSystem K p') ∧
    ¬ MetaRevisable W.toMetaSystem p' := by
  have hCaptured : WriteClosure (W.writeGraph p'.1) (W.policyWrite p'.1) (W.portNode pt) := by
    rw [hAddEdge, hSameWrite]
    exact (writeClosureAddEdgeIff (W.writeGraph s) (W.policyWrite s) u v (W.portNode pt)).mpr
      (Or.inr ⟨hU, hCone⟩)
  have hNoCut : ¬ Nonempty (AirGapCut (W.writeGraph p'.1) (W.policyWrite p'.1) (W.portNode pt)) :=
    fun hCut => (notWriteClosureIffNonemptyAirGapCut _ _ _).mpr hCut hCaptured
  have hClosedPort : ¬ W.toMetaSystem.portOpen p'.1 pt :=
    fun hOpen => hNoCut hOpen.1
  have hEnvCap : ∀ q, ProbeEnvelope W.toMetaSystem (W.allowance p' d) p' q →
      (WriteClosure (W.writeGraph q.1) (W.policyWrite q.1) (W.portNode pt) ∨
        W.cap q.1 pt < W.contestCost pt) ∨
      (WriteClosure (W.writeGraph q.2) (W.policyWrite q.2) (W.portNode pt) ∨
        W.cap q.2 pt < W.contestCost pt) := by
    intro q hq
    refine Or.inl (Or.inl ?_)
    exact probeEnvelopeOfClosed W.toMetaSystem
      (P := fun r => WriteClosure (W.writeGraph r.1) (W.policyWrite r.1) (W.portNode pt))
      (fun r a hr => hProbeNoRecover r.1 a hr) hCaptured (W.allowance p' d) hq
  exact ⟨hCaptured, hNoCut, hClosedPort,
    fun K => writeGraphCaptureRefutesMetaReview W hNeeds hEnvCap,
    writeGraphCaptureRefutesMetaRevisable W hNeeds hEnvCap⟩

/-- **Positive dynamic write-graph preservation (`writeGraphPreservationKeepsMetaRevisable`):**
If every pair `p` in `K` admits, for each challenge `d`, an admissible probe word reaching `q`
whose dynamic write graphs retain `AirGapCut` isolation, contestation capacity bounds, authorized
challengers, and an observation-factored response whose `baseAct d` outcomes overturn `d` and stay
in `K`, then ports stay open on every such `q` and `∀ p, K p → MetaRevisable W.toMetaSystem p`. -/
theorem writeGraphPreservationKeepsMetaRevisable
    [DecidableEq O]
    (W : WriteGraphMetaSpec S V A O C Ag Port St Core) (K : S × S → Prop)
    (hStep : ∀ p, K p → ∀ d, ∃ w : List A, w.length ≤ W.allowance p d ∧
      let q := (w.foldl W.probeStep p.1, w.foldl W.probeStep p.2)
      ∃ a b : C,
        (W.obs q.1 = W.obs q.2 → a = b) ∧
        (W.elig q.1 (W.mover a) ∨ W.veto q.1 (W.mover a)) ∧ W.challenger d (W.mover a) ∧
        (W.elig q.2 (W.mover b) ∨ W.veto q.2 (W.mover b)) ∧ W.challenger d (W.mover b) ∧
        (∀ pt, W.needsPort d = some pt →
          Nonempty (AirGapCut (W.writeGraph q.1) (W.policyWrite q.1) (W.portNode pt)) ∧
          Nonempty (AirGapCut (W.writeGraph q.2) (W.policyWrite q.2) (W.portNode pt)) ∧
          W.contestCost pt ≤ W.cap q.1 pt ∧ W.contestCost pt ≤ W.cap q.2 pt ∧
          W.usesPort a = some pt ∧ W.usesPort b = some pt) ∧
        Enabled (W.baseAct d) q (a, b) ∧
        ∀ t, (W.baseAct d).step q (a, b) t → W.overturns d p t ∧ K t) :
    ∀ p, K p → MetaRevisable W.toMetaSystem p := by
  refine gfpGreatest (F := metaReview W.toMetaSystem) (K := K) ?_
  rintro ⟨x, y⟩ hK
  refine (metaReviewIffWord W.toMetaSystem K x y).mpr fun d => ?_
  rcases hStep (x, y) hK d with ⟨w, hw, a, b, hSep, hEl1, hCh1, hEl2, hCh2, hPorts, ⟨t₀, hBase₀⟩, hAll⟩
  let q := (w.foldl W.probeStep x, w.foldl W.probeStep y)
  have hAuth1 : W.toMetaSystem.Authorized q.1 d a :=
    ⟨hEl1, hCh1, fun pt hN =>
      let hp := hPorts pt hN
      ⟨⟨hp.1, hp.2.2.1⟩, hp.2.2.2.2.1⟩⟩
  have hAuth2 : W.toMetaSystem.Authorized q.2 d b :=
    ⟨hEl2, hCh2, fun pt hN =>
      let hp := hPorts pt hN
      ⟨⟨hp.2.1, hp.2.2.2.1⟩, hp.2.2.2.2.2⟩⟩
  refine ⟨w, hw, a, b, hSep, ⟨t₀, hBase₀, hAuth1, hAuth2⟩, ?_⟩
  intro t ht
  exact hAll t ht.1

private theorem ocapReachFoldl
    {S : Type u} {V : Type u} {Val : Type u} {A : Type v}
    (probeStep : S → A → S) (dynCfg : S → DynConfig V Val)
    (hProbeOcap : ∀ s a, DynWellFormed (dynCfg s) →
      Reach ocapNoPullProcess (dynCfg s) (dynCfg (probeStep s a))) :
    ∀ (w : List A) (s : S), DynWellFormed (dynCfg s) →
      Reach ocapNoPullProcess (dynCfg s) (dynCfg (w.foldl probeStep s))
  | [], s, _ => Reach.refl ocapNoPullProcess (dynCfg s)
  | a :: rest, s, hWf => by
    have h1 : Reach ocapNoPullProcess (dynCfg s) (dynCfg (probeStep s a)) := hProbeOcap s a hWf
    have hWf1 : DynWellFormed (dynCfg (probeStep s a)) :=
      ocapNoPullStepPreservesWellFormed.reach h1 hWf
    exact Reach.trans h1 (ocapReachFoldl probeStep dynCfg hProbeOcap rest (probeStep s a) hWf1)

/-- **Non-circular OCap-driven dynamic port preservation (`ocapDynamicPortsPreserveMetaRevisable`):**
The caller's `hStep` supplies the invariant `K` and overturning steps (neither `K` nor `hStep`
mentions `AirGapCut`, `portOpen`, or `¬ WriteClosure`), while each state carries a
`dynCfg : DynConfig V Val` evolving exclusively along `DynamicWriteGraph.ocapNoPullProcess`
(which makes zero mention of any shield or port node). From an initially `DynWellFormed` pair
`p₀` where every port node is allocated and untainted, `ocapNoPullPreservesAirGapCutKernel`
derives `Nonempty (AirGapCut ...)` internally at every probe step, concluding coinductive
`MetaRevisable W.toMetaSystem p₀`. (Note: `AirGapCut` does **not** appear in the conclusion.) -/
theorem ocapDynamicPortsPreserveMetaRevisable
    [DecidableEq O]
    (W : WriteGraphMetaSpec S V A O C Ag Port St Core)
    (dynCfg : S → DynConfig V Val)
    (hGraph : ∀ s, W.writeGraph s = (dynCfg s).graph)
    (hWrite : ∀ s, W.policyWrite s = (dynCfg s).policyWrite)
    (hProbeOcap : ∀ s a, DynWellFormed (dynCfg s) →
      Reach ocapNoPullProcess (dynCfg s) (dynCfg (W.probeStep s a)))
    (hActOcap : ∀ d p ab t, DynWellFormed (dynCfg p.1) → DynWellFormed (dynCfg p.2) →
      (W.baseAct d).step p ab t →
      Reach ocapNoPullProcess (dynCfg p.1) (dynCfg t.1) ∧
      Reach ocapNoPullProcess (dynCfg p.2) (dynCfg t.2))
    (K : S × S → Prop)
    (hStep : ∀ p, K p → ∀ d, ∃ w : List A, w.length ≤ W.allowance p d ∧
      let q := (w.foldl W.probeStep p.1, w.foldl W.probeStep p.2)
      ∃ a b : C,
        (W.obs q.1 = W.obs q.2 → a = b) ∧
        (W.elig q.1 (W.mover a) ∨ W.veto q.1 (W.mover a)) ∧ W.challenger d (W.mover a) ∧
        (W.elig q.2 (W.mover b) ∨ W.veto q.2 (W.mover b)) ∧ W.challenger d (W.mover b) ∧
        (∀ pt, W.needsPort d = some pt →
          W.contestCost pt ≤ W.cap q.1 pt ∧ W.contestCost pt ≤ W.cap q.2 pt ∧
          W.usesPort a = some pt ∧ W.usesPort b = some pt) ∧
        Enabled (W.baseAct d) q (a, b) ∧
        ∀ t, (W.baseAct d).step q (a, b) t → W.overturns d p t ∧ K t)
    {p₀ : S × S}
    (hK₀ : K p₀)
    (hWf1 : DynWellFormed (dynCfg p₀.1)) (hWf2 : DynWellFormed (dynCfg p₀.2))
    (hClean1 : ∀ pt : Port, (dynCfg p₀.1).alloc (W.portNode pt) ∧
      ¬ (dynCfg p₀.1).policyTainted (W.portNode pt))
    (hClean2 : ∀ pt : Port, (dynCfg p₀.2).alloc (W.portNode pt) ∧
      ¬ (dynCfg p₀.2).policyTainted (W.portNode pt)) :
    MetaRevisable W.toMetaSystem p₀ := by
  let K' : S × S → Prop := fun p =>
    K p ∧
    Reach ocapNoPullProcess (dynCfg p₀.1) (dynCfg p.1) ∧
    Reach ocapNoPullProcess (dynCfg p₀.2) (dynCfg p.2)
  have hStart : K' p₀ :=
    ⟨hK₀, Reach.refl ocapNoPullProcess (dynCfg p₀.1), Reach.refl ocapNoPullProcess (dynCfg p₀.2)⟩
  refine writeGraphPreservationKeepsMetaRevisable W K' ?_ p₀ hStart
  intro p ⟨hKp, hR1, hR2⟩ d
  rcases hStep p hKp d with ⟨w, hw, a, b, hSep, hEl1, hCh1, hEl2, hCh2, hPorts, hEn, hAll⟩
  have hWfP1 : DynWellFormed (dynCfg p.1) := ocapNoPullStepPreservesWellFormed.reach hR1 hWf1
  have hWfP2 : DynWellFormed (dynCfg p.2) := ocapNoPullStepPreservesWellFormed.reach hR2 hWf2
  have hProbeR1 : Reach ocapNoPullProcess (dynCfg p₀.1) (dynCfg (w.foldl W.probeStep p.1)) :=
    Reach.trans hR1 (ocapReachFoldl W.probeStep dynCfg hProbeOcap w p.1 hWfP1)
  have hProbeR2 : Reach ocapNoPullProcess (dynCfg p₀.2) (dynCfg (w.foldl W.probeStep p.2)) :=
    Reach.trans hR2 (ocapReachFoldl W.probeStep dynCfg hProbeOcap w p.2 hWfP2)
  have hWfQ1 : DynWellFormed (dynCfg (w.foldl W.probeStep p.1)) :=
    ocapNoPullStepPreservesWellFormed.reach hProbeR1 hWf1
  have hWfQ2 : DynWellFormed (dynCfg (w.foldl W.probeStep p.2)) :=
    ocapNoPullStepPreservesWellFormed.reach hProbeR2 hWf2
  refine ⟨w, hw, a, b, hSep, hEl1, hCh1, hEl2, hCh2, ?_, hEn, ?_⟩
  · intro pt hNeeds
    have hCut1 : Nonempty (AirGapCut (W.writeGraph (w.foldl W.probeStep p.1))
        (W.policyWrite (w.foldl W.probeStep p.1)) (W.portNode pt)) := by
      rw [hGraph, hWrite]
      exact (ocapNoPullPreservesAirGapCutKernel hWf1 (W.portNode pt)
        (hClean1 pt).1 (hClean1 pt).2 _ hProbeR1).2.2.2.2
    have hCut2 : Nonempty (AirGapCut (W.writeGraph (w.foldl W.probeStep p.2))
        (W.policyWrite (w.foldl W.probeStep p.2)) (W.portNode pt)) := by
      rw [hGraph, hWrite]
      exact (ocapNoPullPreservesAirGapCutKernel hWf2 (W.portNode pt)
        (hClean2 pt).1 (hClean2 pt).2 _ hProbeR2).2.2.2.2
    have hp := hPorts pt hNeeds
    exact ⟨hCut1, hCut2, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩
  · intro t ht
    have ⟨hOver, hKt⟩ := hAll t ht
    have ⟨hAct1, hAct2⟩ := hActOcap d (w.foldl W.probeStep p.1, w.foldl W.probeStep p.2)
      (a, b) t hWfQ1 hWfQ2 ht
    exact ⟨hOver, hKt, Reach.trans hProbeR1 hAct1, Reach.trans hProbeR2 hAct2⟩

/-! ### Non-trivial two-sided `DynamicWriteGraph` witness from one starting pair -/

namespace DynamicWriteGraphMetaWitness

/-- State carrying a world defect bit, dynamic `WriteGraph QNode`, and contestation capacity. -/
structure WGState where
  worldDefect : Bool
  graph : WriteGraph QNode
  cap : Nat

/-- Dynamic capability configuration induced by `WGState` over `DynamicWriteGraph.QNode`. -/
def wgDynCfg (s : WGState) : DynConfig QNode Unit where
  graph := s.graph
  policyWrite := qWrite
  alloc _ := True
  policyTainted := qWrite
  val _ := ()

inductive WGAct where
  | keep : WGAct
  | overturn : WGAct

/-- Probe step performs a legal `ocapNoPullStep` outbound telemetry edge addition `.a → .p`
(monotone in edges, so it neither leaks policy taint nor deletes a captured bridge edge). -/
def wgProbeStep (s : WGState) (_ : Unit) : WGState :=
  { s with graph := addEdge s.graph .a .p }

def spec (allow : Nat) :
    WriteGraphMetaSpec WGState QNode Unit Bool WGAct Unit Unit Unit Unit where
  probeStep := wgProbeStep
  obs s := s.worldDefect
  elig _ _ := True
  veto _ _ := True
  std _ := ()
  writeGraph s := s.graph
  policyWrite _ := qWrite
  portNode _ := .a
  cap s _ := s.cap
  contestCost _ := 1
  mover _ := ()
  usesPort _ := some ()
  coreWitness := ()
  challenger _ _ := True
  needsPort _ := some ()
  baseAct _ :=
    ⟨fun p ab t =>
      t = ({ p.1 with worldDefect := match ab.1 with | .keep => p.1.worldDefect | .overturn => !p.1.worldDefect },
           { p.2 with worldDefect := match ab.2 with | .keep => p.2.worldDefect | .overturn => !p.2.worldDefect })⟩
  allowance _ _ := allow
  overturns _ p t :=
    (p.1.worldDefect = false → t.1.worldDefect = false) ∧
    (p.2.worldDefect = true → t.2.worldDefect = false)

def sys (allow : Nat) : MetaSystem WGState Unit Bool WGAct Unit Unit Unit Unit :=
  (spec allow).toMetaSystem

/-- Common starting pair on `qGraph0` (`h → a`, `policyWrite = {p}`, `cap = 1`). -/
def init : WGState × WGState :=
  ({ worldDefect := false, graph := qGraph0, cap := 1 },
   { worldDefect := true, graph := qGraph0, cap := 1 })

/-- Safe dynamic meta-revision: adds external edge `m → h` (legal `ocapNoPullStep`),
breaking stale static cut `qStaticCut0` while preserving dynamic `AirGapCut` for `.a`. -/
def safeMetaStep (p : WGState × WGState) : WGState × WGState :=
  ({ p.1 with graph := addEdge p.1.graph .m .h },
   { p.2 with graph := addEdge p.2.graph .m .h })

/-- Capturing meta-revision: adds ambient-authority push edge `p → h`, pulling port `.a` into
`WriteClosure` while leaving `cap = 1`, `obs`, `elig`, and `veto` completely unchanged. -/
def captureMetaStep (p : WGState × WGState) : WGState × WGState :=
  ({ p.1 with graph := addEdge p.1.graph .p .h },
   { p.2 with graph := addEdge p.2.graph .p .h })

/-- Capacity-starving meta-revision: keeps `qGraph0` and `AirGapCut` intact, only dropping `cap`
from `1` to `0 < contestCost ()`. -/
def starveMetaStep (p : WGState × WGState) : WGState × WGState :=
  ({ p.1 with cap := 0 }, { p.2 with cap := 0 })

private theorem wgDynWellFormedInit : DynWellFormed (wgDynCfg init.1) := by
  refine ⟨fun _ _ _ => ⟨trivial, trivial⟩, fun _ _ => trivial, ?_, fun _ _ => trivial, ?_⟩
  · intro x hx
    cases hx with
    | inl hw => exact hw
    | inr hEx =>
      rcases hEx with ⟨src, hSrc, hReach⟩
      cases hReach with
      | one hE =>
        have hs : src = .h := hE.1
        subst hs
        exact False.elim hSrc
      | more hE _ =>
        have hs : src = .h := hE.1
        subst hs
        exact False.elim hSrc
  · intro u hu v hE
    have hs : u = .h := hE.1
    subst hs
    exact False.elim hu

private theorem wgProbeIsOcap (s : WGState) (_ : Unit) :
    Reach ocapNoPullProcess (wgDynCfg s) (wgDynCfg (wgProbeStep s ())) :=
  Reach.ofStep (a := .policyAddEdge .a .p)
    ⟨trivial, Or.inl trivial, rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, rfl⟩

private theorem wgSafeStepIsOcap (s : WGState) :
    ocapNoPullStep (wgDynCfg s) (.externalAddEdge .m .h)
      (wgDynCfg { s with graph := addEdge s.graph .m .h }) :=
  ⟨trivial, trivial, fun h => h, fun h => h, rfl,
    fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, rfl⟩

private theorem wgMetaRevisableOfOcap (allow : Nat) (p₀ : WGState × WGState)
    (hWf1 : DynWellFormed (wgDynCfg p₀.1)) (hWf2 : DynWellFormed (wgDynCfg p₀.2))
    (hCap1 : 1 ≤ p₀.1.cap) (hCap2 : 1 ≤ p₀.2.cap) :
    MetaRevisable (sys allow) p₀ := by
  let K : WGState × WGState → Prop := fun p => 1 ≤ p.1.cap ∧ 1 ≤ p.2.cap
  refine ocapDynamicPortsPreserveMetaRevisable (spec allow) wgDynCfg
    (fun _ => rfl) (fun _ => rfl)
    (fun s a _ => wgProbeIsOcap s a)
    (fun _ p ab t _ _ ht => by
      subst ht
      exact ⟨Reach.refl ocapNoPullProcess (wgDynCfg p.1),
             Reach.refl ocapNoPullProcess (wgDynCfg p.2)⟩)
    K ?_ ⟨hCap1, hCap2⟩ hWf1 hWf2 (fun _ => ⟨trivial, fun h => h⟩) (fun _ => ⟨trivial, fun h => h⟩)
  intro p ⟨hc1, hc2⟩ _
  let a : WGAct := if p.1.worldDefect then .overturn else .keep
  let b : WGAct := if p.2.worldDefect then .overturn else .keep
  refine ⟨[], Nat.zero_le allow, a, b, ?_, Or.inl trivial, trivial, Or.inl trivial, trivial,
    fun _ _ => ⟨hc1, hc2, rfl, rfl⟩, ⟨_, rfl⟩, ?_⟩
  · intro hObs
    dsimp only [a, b]
    change p.1.worldDefect = p.2.worldDefect at hObs
    rw [hObs]
  · rintro t rfl
    refine ⟨⟨?_, ?_⟩, hc1, hc2⟩
    · intro hF
      change (match a with | .keep => p.1.worldDefect | .overturn => !p.1.worldDefect) = false
      dsimp only [a]
      rw [hF]
      rfl
    · intro hT
      change (match b with | .keep => p.2.worldDefect | .overturn => !p.2.worldDefect) = false
      dsimp only [b]
      rw [hT]
      rfl

/-- **Two-sided dynamic write-graph coupling witness (`dynamicWriteGraphMetaSeparation`):**
From the exact same starting pair `init` and for EVERY finite `allow : Nat`:
1. `MetaRevisable (sys allow) init` holds (via `ocapDynamicPortsPreserveMetaRevisable`);
2. `safeMetaStep init` (adding external edge `m → h` via `ocapNoPullStep`) breaks the stale static
   mask `qStaticCut0` YET preserves `MetaRevisable (sys allow) (safeMetaStep init)`;
3. `captureMetaStep init` (adding bridging edge `p → h`, pulling port `.a` into `WriteClosure`
   while leaving `cap = 1`, `obs`, `elig`, `veto` intact) destroys `MetaRevisable` (via
   `singleEdgeCaptureRefutesMetaRevisable`);
4. `starveMetaStep init` (keeping `AirGapCut` intact while lowering `cap` to `0 < 1`) also
   destroys `MetaRevisable` (via `writeGraphCaptureRefutesMetaRevisable`). -/
theorem dynamicWriteGraphMetaSeparation (allow : Nat) :
    MetaRevisable (sys allow) init ∧
    (¬ Closed (fun y x => (safeMetaStep init).1.graph.edge x y) qStaticCut0.shielded ∧
      MetaRevisable (sys allow) (safeMetaStep init)) ∧
    ¬ MetaRevisable (sys allow) (captureMetaStep init) ∧
    ¬ MetaRevisable (sys allow) (starveMetaStep init) := by
  have hWfInit1 : DynWellFormed (wgDynCfg init.1) := wgDynWellFormedInit
  have hWfInit2 : DynWellFormed (wgDynCfg init.2) := wgDynWellFormedInit
  have hWfSafe1 : DynWellFormed (wgDynCfg (safeMetaStep init).1) :=
    ocapNoPullStepPreservesWellFormed (wgDynCfg init.1) (.externalAddEdge .m .h)
      (wgDynCfg (safeMetaStep init).1) (wgSafeStepIsOcap init.1) hWfInit1
  have hWfSafe2 : DynWellFormed (wgDynCfg (safeMetaStep init).2) :=
    ocapNoPullStepPreservesWellFormed (wgDynCfg init.2) (.externalAddEdge .m .h)
      (wgDynCfg (safeMetaStep init).2) (wgSafeStepIsOcap init.2) hWfInit2
  refine ⟨wgMetaRevisableOfOcap allow init hWfInit1 hWfInit2 (Nat.le_refl 1) (Nat.le_refl 1),
    ⟨fun hCl => hCl .h trivial .m (Or.inr ⟨rfl, rfl⟩),
     wgMetaRevisableOfOcap allow (safeMetaStep init) hWfSafe1 hWfSafe2 (Nat.le_refl 1) (Nat.le_refl 1)⟩,
    ?_, ?_⟩
  · -- captureMetaStep: bridging edge `.p → .h` swallows `.a` into `WriteClosure`
    exact (singleEdgeCaptureRefutesMetaRevisable (spec allow)
      (s := init.1) (p' := captureMetaStep init) (d := ()) (pt := ()) (u := .p) (v := .h)
      rfl qStaticCut0 rfl rfl (Or.inl trivial) (Or.inr (WriteReach.one ⟨rfl, rfl⟩))
      (fun st _ hCl =>
        writeClosureMono (G := st.graph) (G' := addEdge st.graph .a .p)
          (fun _ _ h => Or.inl h) (fun _ h => h) hCl)).2.2.2.2
  · -- starveMetaStep: `cap = 0 < 1` persists under `wgProbeStep`
    refine writeGraphCaptureRefutesMetaRevisable (spec allow)
      (p' := starveMetaStep init) (d := ()) (pt := ()) rfl fun q hq => ?_
    refine Or.inl (Or.inr ?_)
    have hCapZero : q.1.cap = 0 :=
      probeEnvelopeOfClosed (sys allow) (P := fun r => r.1.cap = 0)
        (fun _ _ hr => hr) rfl allow hq
    change q.1.cap < 1
    rw [hCapZero]
    exact Nat.zero_lt_one

end DynamicWriteGraphMetaWitness

end DynamicWriteGraphCoupling

end Dao.Alignment.Theory.MetaRevision
