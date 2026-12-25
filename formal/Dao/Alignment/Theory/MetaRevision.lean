import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.FiniteResponse
import Dao.Core.Structure.JointChoice
import Dao.Core.Structure.StandardSoundness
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

**Assumes.** The external challenge anchor (`Core`, with witness `coreWitness`), transition laws,
observations, and evaluation predicates are supplied as inputs. Fixed non-empty `Core` prevents a
meta-change from passing vacuously by shrinking the set of affected challengers to empty.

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

end Dao.Alignment.Theory.MetaRevision
