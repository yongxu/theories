import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Boundaries
import Dao.Core.Dissipation.Deadlines

set_option genInjectivity false
set_option autoImplicit false

/-!
# Gated Change, Self-Endorsement, and Re-Revisable Standards

**Main theorem.** `ReRevisableBy.notOfSilenced`: in a region closed under every step where no
move is allowed, a recoverable state at which the standard fails refutes re-revisability.

**Main theorem.** `ReRevisableBy.repairsInTime`: on the course process, which fixes the past and
allows revising the future, given re-revisability, a failing state admits a repair keeping what it
is for exactly when the repair starts before the original course's point of no return; completion
may occur later on a revised course.

Restores and connects to the live kernel the gated-change laws and the soundness, self-endorsement,
composition, and re-revisability results from the archived Becoming/Gated.lean and
Becoming/Soundness.lean modules in `archive/v1-final`.

1. **Gated change** (§1): when moves outside a gate (or not allowed at a configuration) keep a
   quantity or preserve or reflect a property, every change or departure along a trace splits at a
   gated or allowed step (given decidable equality for locating a changing step, or decidable
   allowance for splitting at an allowed step), and every origin passes a gate (for a
   propositional gate, given decidability of the gate). Asked of every process with a
   propositional gate, the origin law is equivalent to double-negation elimination.
2. **Self-endorsement, frontier closure, and composition** (§2): where both the standard formed
   and its verdict read only a view of the formation, self-endorsement cannot soundly authorize a
   target that fails at another formation with the same view (using `Fixpoint.SoundFor`,
   `Fixpoint.BestSound`, `Boundaries.ParamIndep`, and `Observation.Unread`). A witness shows that
   self-endorsement can still be exact when the target reads the standard itself. Sound standards
   compose under pooling, refinement, coarser-reading loss, and delegation.
3. **Re-revisability by those a standard acts on** (§3): a standard is re-revisable when only
   allowed moves change it (`KeptByAt`) and every recoverable failure admits a repairing trace.
   Failure kernels, locks, silenced regions, and closed-capture locks refute re-revisability;
   sharpness witnesses show that the silenced obstruction needs the only-allowed premise and that
   repairability need not settle (failure remains reachable from every state, though not forced on
   every infinite execution).
4. **Repair in time** (§4): connects `RecoverableBy` on the course process to
   `Deadlines.Recoverable` and `Deadlines.NoReturnAt`.

What was intentionally not copied from the archive: the Web-specific `best_readOffCouplings`
corollary (the general maximality result is already `Fixpoint.bestSoundFor` and
`Fixpoint.SoundFor.withinBest`, while the archived identification of bidirectional coupling-based
reading with modal closure is not restored here) and the archived RuleHandoff protocol derivations
(the voting gate, roster membership, and permanent empty-participation lock valid for every gate;
live `VoteHandoff` models a different protocol, while the general lock
`ReRevisableBy.notOfLocked`, multi-mover `ReRevisableAmong`, and `ReRevisableBy.notOfSilenced`
carry the underlying mechanism).

That these conditions are needed for a standard to be legitimate for its target is argued, not
proved here; legitimacy stays supplied from outside.
-/

namespace Dao.Core.Structure.StandardSoundness

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Boundaries
open Dao.Core.Dissipation.Deadlines

universe u v w z

/-! ## 1. Gated change: what only a class of moves can change -/

section Gated

variable {S : Type u} {A : Type v} {R : Type w}

/-- Every step by an ungated move keeps `q`. -/
def KeptBy (P : Process S A) (gate : A → Bool) (q : S → R) : Prop :=
  ∀ s a t, P.step s a t → gate a = false → q t = q s

/-- A course of ungated moves keeps what every ungated step keeps. -/
theorem keptAlong {P : Process S A} {gate : A → Bool} {q : S → R} (kept : KeptBy P gate q) :
    ∀ {s t : S} {plan : List A}, Trace P s plan t → (∀ a, a ∈ plan → gate a = false) → q t = q s
  | _, _, [], .nil _, _ => rfl
  | _, _, a :: _, .cons step tail, ungated =>
    (keptAlong kept tail fun b mem => ungated b (.tail a mem)).trans
      (kept _ _ _ step (ungated a (.head _)))

/-- A quantity is kept along every course of ungated moves exactly when every ungated step keeps
it. -/
theorem keptAlongIff {P : Process S A} {gate : A → Bool} {q : S → R} :
    (∀ s plan t, Trace P s plan t → (∀ a, a ∈ plan → gate a = false) → q t = q s) ↔
      KeptBy P gate q :=
  ⟨fun along s a t step ungated =>
    along s [a] t (.cons step (.nil t)) fun _ mem =>
      match mem with
      | .head _ => ungated,
   fun kept _ _ _ path ungated => keptAlong kept path ungated⟩

/-- With equality of values decided, a course that changes `q` splits into a prefix keeping it, a
gated step changing it, and the rest. -/
theorem changeLocated [DecidableEq R] {P : Process S A} {gate : A → Bool} {q : S → R}
    (kept : KeptBy P gate q) :
    ∀ {s t : S} {plan : List A}, Trace P s plan t → q t ≠ q s →
      ∃ pre a post m m', plan = pre ++ a :: post ∧ Trace P s pre m ∧ q m = q s ∧
        P.step m a m' ∧ gate a = true ∧ q m' ≠ q m ∧ Trace P m' post t
  | _, _, [], .nil _, changed => absurd rfl changed
  | s, _, a :: rest, .cons (m := m) step tail, changed =>
    match decEq (q m) (q s) with
    | isFalse moved =>
      match gated : gate a with
      | true => ⟨[], a, rest, s, m, rfl, .nil s, rfl, step, gated, moved, tail⟩
      | false => absurd (kept _ _ _ step gated) moved
    | isTrue same =>
      match changeLocated kept tail fun same' => changed (same'.trans same) with
      | ⟨pre, b, post, n, n', split, path, keep, stepB, gatedB, movedB, rest'⟩ =>
        ⟨a :: pre, b, post, n, n', congrArg (List.cons a) split, .cons step path,
         keep.trans same, stepB, gatedB, movedB, rest'⟩

/-- Every step by an ungated move preserves `p`: holding before the step, it holds after. -/
def PreservedBy (P : Process S A) (gate : A → Bool) (p : S → Prop) : Prop :=
  ∀ s a t, P.step s a t → gate a = false → p s → p t

/-- Every step by an ungated move reflects `p`: holding after the step, it held before. -/
def ReflectedBy (P : Process S A) (gate : A → Bool) (p : S → Prop) : Prop :=
  ∀ s a t, P.step s a t → gate a = false → p t → p s

/-- Keeping a quantity is preserving every value of it. -/
theorem keptByIffPreserved {P : Process S A} {gate : A → Bool} {q : S → R} :
    KeptBy P gate q ↔ ∀ c, PreservedBy P gate (fun s => q s = c) :=
  ⟨fun kept _ s a t step ungated holds => (kept s a t step ungated).trans holds,
   fun preserved s a t step ungated => preserved (q s) s a t step ungated rfl⟩

/-- Keeping a quantity is reflecting every value of it. -/
theorem keptByIffReflected {P : Process S A} {gate : A → Bool} {q : S → R} :
    KeptBy P gate q ↔ ∀ c, ReflectedBy P gate (fun s => q s = c) :=
  ⟨fun kept _ s a t step ungated holds => (kept s a t step ungated).symm.trans holds,
   fun reflected s a t step ungated => (reflected (q t) s a t step ungated rfl).symm⟩

/-- A course of ungated moves preserves what every ungated step preserves. -/
theorem preservedAlong {P : Process S A} {gate : A → Bool} {p : S → Prop}
    (preserved : PreservedBy P gate p) :
    ∀ {s t : S} {plan : List A}, Trace P s plan t → (∀ a, a ∈ plan → gate a = false) → p s → p t
  | _, _, [], .nil _, _, holds => holds
  | _, _, a :: _, .cons step tail, ungated, holds =>
    preservedAlong preserved tail (fun b mem => ungated b (.tail a mem))
      (preserved _ _ _ step (ungated a (.head _)) holds)

/-- A property is preserved along every course of ungated moves exactly when every ungated step
preserves it. -/
theorem preservedAlongIff {P : Process S A} {gate : A → Bool} {p : S → Prop} :
    (∀ s plan t, Trace P s plan t → (∀ a, a ∈ plan → gate a = false) → p s → p t) ↔
      PreservedBy P gate p :=
  ⟨fun along s a t step ungated =>
    along s [a] t (.cons step (.nil t)) fun _ mem =>
      match mem with
      | .head _ => ungated,
   fun preserved _ _ _ path ungated => preservedAlong preserved path ungated⟩

/-- A course of ungated moves reflects what every ungated step reflects. -/
theorem reflectedAlong {P : Process S A} {gate : A → Bool} {p : S → Prop}
    (reflected : ReflectedBy P gate p) :
    ∀ {s t : S} {plan : List A}, Trace P s plan t → (∀ a, a ∈ plan → gate a = false) → p t → p s
  | _, _, [], .nil _, _, holds => holds
  | _, _, a :: _, .cons step tail, ungated, holds =>
    reflected _ _ _ step (ungated a (.head _))
      (reflectedAlong reflected tail (fun b mem => ungated b (.tail a mem)) holds)

/-- Every step by a move not allowed where it is made preserves `p`. -/
def PreservedByAt (P : Process S A) (allowed : S → A → Prop) (p : S → Prop) : Prop :=
  ∀ s a t, P.step s a t → ¬ allowed s a → p s → p t

/-- Every step by a move not allowed where it is made keeps `q`. -/
def KeptByAt (P : Process S A) (allowed : S → A → Prop) (q : S → R) : Prop :=
  ∀ s a t, P.step s a t → ¬ allowed s a → q t = q s

/-- A Boolean gate is the state-independent case of `PreservedByAt`. -/
theorem PreservedBy.allowed {P : Process S A} {gate : A → Bool} {p : S → Prop}
    (preserved : PreservedBy P gate p) : PreservedByAt P (fun _ a => gate a = true) p :=
  fun s a t step notAllowed => match gated : gate a with
    | true => absurd gated notAllowed
    | false => preserved s a t step gated

/-- Keeping a quantity preserves each of its values at any configuration. -/
theorem KeptByAt.preserved {P : Process S A} {allowed : S → A → Prop} {q : S → R}
    (kept : KeptByAt P allowed q) (c : R) : PreservedByAt P allowed (fun s => q s = c) :=
  fun s a t step notAllowed holds => (kept s a t step notAllowed).trans holds

/-- Where moves not allowed where they are made preserve `p`, and what is allowed is decided, a
course from where `p` holds to where it fails splits at an allowed step from a state where `p`
still holds. -/
theorem leavingPassesAllowed {P : Process S A} {allowed : S → A → Prop}
    (decides : ∀ s a, allowed s a ∨ ¬ allowed s a) {p : S → Prop}
    (preserved : PreservedByAt P allowed p) :
    ∀ {s t : S} {plan : List A}, Trace P s plan t → p s → ¬ p t →
      ∃ pre a post m m', plan = pre ++ a :: post ∧ Trace P s pre m ∧ p m ∧ P.step m a m' ∧
        allowed m a ∧ Trace P m' post t
  | _, _, [], .nil _, holds, fails => absurd holds fails
  | s, _, a :: post, .cons (m := m) step tail, holds, fails =>
    match decides s a with
    | .inl allow => ⟨[], a, post, s, m, rfl, .nil s, holds, step, allow, tail⟩
    | .inr notAllowed =>
      match leavingPassesAllowed decides preserved tail (preserved s a m step notAllowed holds)
          fails with
      | ⟨pre, b, post', m₁, m₁', split, before, holdsAt, stepAt, allowAt, rest⟩ =>
        ⟨a :: pre, b, post', m₁, m₁', split ▸ rfl, .cons step before, holdsAt, stepAt, allowAt,
          rest⟩

/-- A Boolean gate is always decided. -/
theorem gateDecides (gate : A → Bool) : ∀ (_ : S) a, gate a = true ∨ ¬ gate a = true :=
  fun _ a => match gate a with
    | true => .inl rfl
    | false => .inr Bool.noConfusion

/-- Where ungated moves preserve `p`, a course leaving `p` contains a gated move. -/
theorem leavingPassesGate {P : Process S A} {gate : A → Bool} {p : S → Prop}
    (preserved : PreservedBy P gate p) {s t : S} {plan : List A} (path : Trace P s plan t)
    (holds : p s) (fails : ¬ p t) : ∃ a, a ∈ plan ∧ gate a = true :=
  match leavingPassesAllowed (gateDecides gate) preserved.allowed path holds fails with
  | ⟨pre, a, _, _, _, split, _, _, _, gated, _⟩ => ⟨a, split ▸ memMiddle pre, gated⟩

/-- Where ungated moves keep `q`, a course that changes `q` contains a gated move. -/
theorem changePassesGate {P : Process S A} {gate : A → Bool} {q : S → R}
    (kept : KeptBy P gate q) {s t : S} {plan : List A} (path : Trace P s plan t)
    (changed : q t ≠ q s) : ∃ a, a ∈ plan ∧ gate a = true :=
  leavingPassesGate (keptByIffPreserved.mp kept (q s)) path rfl changed

/-- Where moves not allowed keep `q`, a course that changes `q` splits at an allowed step from a
state where `q` still equals its starting value. -/
theorem KeptByAt.changePasses {P : Process S A} {allowed : S → A → Prop}
    (decides : ∀ s a, allowed s a ∨ ¬ allowed s a) {q : S → R} (kept : KeptByAt P allowed q)
    {s t : S} {plan : List A} (path : Trace P s plan t) (changed : q t ≠ q s) :
    ∃ pre a post m m', plan = pre ++ a :: post ∧ Trace P s pre m ∧ q m = q s ∧ P.step m a m' ∧
      allowed m a ∧ Trace P m' post t :=
  leavingPassesAllowed decides (kept.preserved (q s)) path rfl changed

/-- Where ungated moves reflect `p`, a course ending where `p` holds started where it held, or
splits at a gated step after which `p` holds. Nothing about `p` is decided. -/
theorem origin {P : Process S A} {gate : A → Bool} {p : S → Prop}
    (reflected : ReflectedBy P gate p) :
    ∀ {s t : S} {plan : List A}, Trace P s plan t → p t →
      p s ∨ ∃ pre a post m m', plan = pre ++ a :: post ∧ Trace P s pre m ∧
        P.step m a m' ∧ gate a = true ∧ p m' ∧ Trace P m' post t
  | _, _, [], .nil _, holds => .inl holds
  | s, _, a :: rest, .cons (m := m) step tail, holds =>
    match origin reflected tail holds with
    | .inr ⟨pre, b, post, n, n', split, path, stepB, gatedB, holdsB, rest'⟩ =>
      .inr ⟨a :: pre, b, post, n, n', congrArg (List.cons a) split, .cons step path, stepB, gatedB,
        holdsB, rest'⟩
    | .inl holdsM =>
      match gated : gate a with
      | true => .inr ⟨[], a, rest, s, m, rfl, .nil s, step, gated, holdsM, tail⟩
      | false => .inl (reflected _ _ _ step gated holdsM)

/-- With a propositional gate, the origin law holds whenever each move's gate is decided. -/
theorem originOfDecides {P : Process S A} {gate : A → Prop} (decides : ∀ a, gate a ∨ ¬ gate a)
    {p : S → Prop} (reflected : ∀ s a t, P.step s a t → ¬ gate a → p t → p s) :
    ∀ {s t : S} {plan : List A}, Trace P s plan t → p t → p s ∨ ∃ a, a ∈ plan ∧ gate a
  | _, _, [], .nil _, holds => .inl holds
  | _, _, a :: _, .cons step tail, holds =>
    match originOfDecides decides reflected tail holds with
    | .inr ⟨b, mem, gatedB⟩ => .inr ⟨b, .tail a mem, gatedB⟩
    | .inl holdsM =>
      match decides a with
      | .inl gatedA => .inr ⟨a, .head _, gatedA⟩
      | .inr ungated => .inl (reflected _ _ _ step ungated holdsM)

/-- Asked of every process, the origin law with a propositional gate is equivalent to
double-negation elimination. -/
theorem originOfPropositionsIff :
    (∀ (S A : Type) (P : Process S A) (gate : A → Prop) (p : S → Prop),
      (∀ s a t, P.step s a t → ¬ gate a → p t → p s) →
      ∀ s plan t, Trace P s plan t → p t → p s ∨ ∃ a, a ∈ plan ∧ gate a) ↔
    ∀ Q : Prop, ¬ ¬ Q → Q :=
  ⟨fun law Q notNot =>
    match law Bool Unit ⟨fun s _ t => s = false ∧ t = true⟩ (fun _ => Q) (fun t => t = true)
        (fun _ _ _ _ fails _ => absurd fails notNot) false [()] true
        (.cons ⟨rfl, rfl⟩ (.nil true)) rfl with
    | .inl atFalse => nomatch atFalse
    | .inr ⟨_, _, holds⟩ => holds,
   fun eliminate _ _ _ _ _ reflected _ _ _ path holds =>
    originOfDecides
      (fun _ => eliminate _ fun neither => neither (.inr fun g => neither (.inl g)))
      reflected path holds⟩

end Gated

/-! ## 2. Self-endorsement, frontier closure, and sound-standard composition -/

section SelfEndorsement

variable {X : Type u} {St : Type v}

/-- Formation `x` forms the standard `form x`; `eval s y` is the verdict of `s` on `y`.
Self-endorsement holds when the standard a formation produces passes that formation. -/
def SelfEndorses (form : X → St) (eval : St → X → Prop) (x : X) : Prop :=
  eval (form x) x

/-- Where both the standard formed and its verdict read only a view of the formation,
self-endorsement cannot soundly authorize a target that fails at another formation with the same
view. -/
theorem selfEndorsementCannotAuthorizeOfReads {V : Type w} {form : X → St}
    {eval : St → X → Prop} (view : X → V)
    (formReads : ∀ x y, view x = view y → form x = form y)
    (evalReads : ∀ s x y, view x = view y → (eval s x ↔ eval s y))
    {Target : X → Prop} {x x₀ : X} (holds : SelfEndorses form eval x) (same : view x = view x₀)
    (fails : ¬ Target x₀) :
    ¬ ∀ y, SelfEndorses form eval y → Target y :=
  fun sound => SoundFor.refusesBlurred (Agree := fun a b => view a = view b)
    ⟨fun a ha b eq => by
      show eval (form b) b
      rw [← formReads a b eq]
      exact (evalReads (form a) a b eq).mp ha, sound⟩ same fails holds

/-- Closed self-endorsement authorizes `Target` exactly when it passes only what `BestSound`
passes. -/
theorem selfEndorsementAuthorizesIff {form : X → St} {eval : St → X → Prop}
    {R : X → X → Prop} {Target : X → Prop} (closed : Closed R (SelfEndorses form eval)) :
    (∀ y, SelfEndorses form eval y → Target y) ↔
      ∀ y, SelfEndorses form eval y → BestSound R Target y :=
  ⟨fun sound => SoundFor.withinBest ⟨closed, sound⟩,
   fun within y e => (bestSoundFor R Target).2 y (within y e)⟩

/-- Where a formation installs its own standard and its verdict on itself does not depend on which
standard it installs, self-endorsement cannot authorize a target that some installed standard fails
at that formation. -/
theorem selfEndorsementTrivial {D : Type w} (eval : St → D × St → Prop)
    (ind : ParamIndep (fun d s => SelfEndorses Prod.snd eval (d, s))) {Target : D → St → Prop}
    {d : D} {s s₀ : St} (holds : SelfEndorses Prod.snd eval (d, s)) (fails : ¬ Target d s₀) :
    ¬ ∀ d' s', SelfEndorses Prod.snd eval (d', s') → Target d' s' :=
  ParamIndep.cannotEntailDep (law := fun d s => SelfEndorses Prod.snd eval (d, s)) ind holds fails

/-- Self-endorsement can be exact for a target that reads the standard itself: it depends on the
installed standard and does not pass every formation. -/
theorem selfEndorsementSoundWitness :
    (∀ y : Bool × Bool,
        SelfEndorses Prod.snd (fun (s : Bool) (z : Bool × Bool) => z.1 = false ∧ s = true) y ↔
          (y.1 = false ∧ y.2 = true)) ∧
      ¬ ParamIndep (fun (d s : Bool) =>
          SelfEndorses Prod.snd (fun (s : Bool) (z : Bool × Bool) => z.1 = false ∧ s = true) (d, s)) ∧
      ¬ ∀ y : Bool × Bool,
          SelfEndorses Prod.snd (fun (s : Bool) (z : Bool × Bool) => z.1 = false ∧ s = true) y :=
  ⟨fun _ => Iff.rfl,
   fun ind => Bool.noConfusion (ind false true false ⟨rfl, rfl⟩).2,
   fun all => Bool.noConfusion (all (true, true)).1⟩

end SelfEndorsement

/-- Under a closed-capture loop where neither share nor rule reads beyond the share (`Unread`),
the loop's self-endorsement cannot authorize a target that fails at a start with the same share and
rule. -/
theorem captureSelfEndorsementCannotAuthorize {A : Type u} {B : Type v} {R : Type w}
    {f : A × B → R → A × B} {h : A × B → R → R} (unread : Unread f h)
    (reads : Nat → Bool) (t : Nat) (endorse : A → R → Prop) {Target : (A × B) × R → Prop}
    {c c' : (A × B) × R} (same : c.1.1 = c'.1.1) (same' : c.2 = c'.2)
    (holds : endorse (paced f h reads c t).1.1 (paced f h reads c t).2)
    (fails : ¬ Target c') :
    ¬ ∀ x, SelfEndorses (fun x => (paced f h reads x t).2)
        (fun r x => endorse (paced f h reads x t).1.1 r) x → Target x :=
  selfEndorsementCannotAuthorizeOfReads (fun x => (x.1.1, x.2))
    (fun x y eq => match Prod.mk.inj eq with
      | ⟨s1, s2⟩ => (unreadCourse unread reads s1 s2 t).2)
    (fun r x y eq => match Prod.mk.inj eq with
      | ⟨s1, s2⟩ => by rw [(unreadCourse unread reads s1 s2 t).1])
    holds (by show (c.1.1, c.2) = (c'.1.1, c'.2); rw [same, same']) fails

section FrontierThroughAgree

variable {H : Type u} {eligible : H → Prop} {better : H → H → Prop}

/-- A task performed by every admissible alternative, with at least one admissible alternative. -/
def Required (admissible : H → Prop) (task : H → Prop) : Prop :=
  (∃ a, admissible a) ∧ ∀ a, admissible a → task a

/-- A frontier whose eligibility and comparison read only through `Agree` is closed under it. -/
theorem frontierClosed {Agree : H → H → Prop}
    (eligibleReads : ∀ a b, Agree a b → eligible a → eligible b)
    (betterReads : ∀ a b c, Agree a b → better c b → better c a) :
    Closed Agree (Frontier eligible better) :=
  fun a ⟨el, und⟩ b agree =>
    ⟨eligibleReads a b agree el, fun c elc bet => und c elc (betterReads a b c agree bet)⟩

/-- A frontier read through `Agree` does not entail a task that fails at an `Agree`-partner of a
frontier member. -/
theorem frontierCannotEntail {Agree : H → H → Prop} {task : H → Prop}
    (eligibleReads : ∀ a b, Agree a b → eligible a → eligible b)
    (betterReads : ∀ a b c, Agree a b → better c b → better c a)
    {a b : H} (front : Frontier eligible better a) (agree : Agree a b) (no : ¬ task b) :
    ¬ ∀ x, Frontier eligible better x → task x :=
  Closed.cannotEntail (frontierClosed eligibleReads betterReads) front agree no

/-- A task required by a frontier read through `Agree` holds at every `Agree`-partner of a
frontier member. -/
theorem frontierRequiredReaches {Agree : H → H → Prop} {task : H → Prop}
    (eligibleReads : ∀ a b, Agree a b → eligible a → eligible b)
    (betterReads : ∀ a b c, Agree a b → better c b → better c a)
    (required : Required (Frontier eligible better) task)
    {a b : H} (front : Frontier eligible better a) (agree : Agree a b) : task b :=
  required.2 b (frontierClosed eligibleReads betterReads a front b agree)

end FrontierThroughAgree

section Composition

variable {U : Type u}

/-- Pooling two sound standards preserves soundness through what both readings keep apart. -/
theorem soundForPool {A₁ A₂ : U → U → Prop} {S₁ S₂ T₁ T₂ : U → Prop}
    (h₁ : SoundFor A₁ S₁ T₁) (h₂ : SoundFor A₂ S₂ T₂) :
    SoundFor (fun x y => A₁ x y ∧ A₂ x y) (fun u => S₁ u ∧ S₂ u) (fun u => T₁ u ∧ T₂ u) :=
  ⟨fun x ⟨s₁, s₂⟩ y ⟨a₁, a₂⟩ => ⟨h₁.1 x s₁ y a₁, h₂.1 x s₂ y a₂⟩,
   fun u ⟨s₁, s₂⟩ => ⟨h₁.2 u s₁, h₂.2 u s₂⟩⟩

/-- Refining the reading preserves soundness. -/
theorem soundForRefine {A A' : U → U → Prop} {S T : U → Prop}
    (finer : ∀ x y, A' x y → A x y) (h : SoundFor A S T) : SoundFor A' S T :=
  ⟨closedAntitoneRel finer h.1, h.2⟩

/-- A coarser reading that merges a passed case with a failure loses that case for every sound
standard through the coarser reading. -/
theorem soundForLostCoarser {A A' : U → U → Prop} {S T : U → Prop} (h : SoundFor A S T)
    {u₁ u₂ : U} (passes : S u₁) (joined : A' u₁ u₂) (no : ¬ T u₂) :
    ¬ A u₁ u₂ ∧ ∀ S', SoundFor A' S' T → ¬ S' u₁ :=
  ⟨fun apart => no (h.2 u₂ (h.1 u₁ passes u₂ apart)),
   fun _ sound' => sound'.refusesBlurred joined no⟩

/-- A delegated standard whose target is another sound standard passes at most the nested best. -/
theorem soundForChain {A₁ A₂ : U → U → Prop} {S₁ S₂ T : U → Prop}
    (h₁ : SoundFor A₁ S₁ S₂) (h₂ : SoundFor A₂ S₂ T) :
    ∀ u, S₁ u → BestSound A₁ (BestSound A₂ T) u :=
  SoundFor.withinBest ⟨h₁.1, fun u s₁ => h₂.withinBest u (h₁.2 u s₁)⟩

/-- An exact delegation forces the top target to be closed under each link's reading. -/
theorem exactChainClosed {A₁ A₂ : U → U → Prop} {S₁ S₂ T : U → Prop}
    (c₁ : Closed A₁ S₁) (e₁ : ∀ u, S₁ u ↔ S₂ u) (c₂ : Closed A₂ S₂) (e₂ : ∀ u, S₂ u ↔ T u) :
    Closed (fun x y => A₁ x y ∨ A₂ x y) T :=
  fun x tx y link => match link with
    | .inl a₁ => (e₂ y).mp ((e₁ y).mp (c₁ x ((e₁ x).mpr ((e₂ x).mpr tx)) y a₁))
    | .inr a₂ => (e₂ y).mp (c₂ x ((e₂ x).mpr tx) y a₂)

end Composition

/-! ## 3. Re-revisability by those a standard acts on -/

section ReRevisable

variable {S : Type u} {A : Type v} {R : Type w} {Ag : Type z}

/-- What the standard is for can still be kept along some finite trace from `s`. -/
def RecoverableBy (P : Process S A) (keeps : S → Prop) (s : S) : Prop :=
  ∃ plan t, Trace P s plan t ∧ keeps t

/-- `RecoverableBy` coincides with `Fixpoint.Diamond (Unfolding.Reach P)`. -/
theorem recoverableByIffDiamondReach (P : Process S A) (keeps : S → Prop) (s : S) :
    RecoverableBy P keeps s ↔ Diamond (Reach P) keeps s :=
  ⟨fun ⟨plan, t, path, keep⟩ => ⟨t, ⟨plan, path⟩, keep⟩,
   fun ⟨t, ⟨plan, path⟩, keep⟩ => ⟨plan, t, path, keep⟩⟩

/-- `q s` is the standard at `s`; `allowed s a` marks moves that may change it. Re-revisability
asks that only allowed moves change `q` and that every recoverable failure admits a repairing
course that keeps what the standard is for. -/
structure ReRevisableBy (P : Process S A) (allowed : S → A → Prop) (q : S → R) (Fails : R → Prop)
    (keeps : S → Prop) : Prop where
  only : KeptByAt P allowed q
  repairs : ∀ s, RecoverableBy P keeps s → Fails (q s) →
    ∃ plan t, Trace P s plan t ∧ ¬ Fails (q t) ∧ keeps t

/-- Re-revisability by those the standard acts on: a move is allowed when the current standard acts
on its mover. -/
abbrev ReRevisable (P : Process S A) (mover : A → Ag) (actsOn : R → Ag → Prop) (q : S → R)
    (Fails : R → Prop) (keeps : S → Prop) : Prop :=
  ReRevisableBy P (fun s a => actsOn (q s) (mover a)) q Fails keeps

/-- Every agent the failing standard acts on has an enabled move there. -/
def Voiced (P : Process S A) (mover : A → Ag) (actsOn : R → Ag → Prop) (q : S → R)
    (Fails : R → Prop) : Prop :=
  ∀ s g, Fails (q s) → actsOn (q s) g → ∃ a t, mover a = g ∧ P.step s a t

/-- Every change of a re-revisable standard splits at an allowed step on the course. -/
theorem ReRevisableBy.changeByAllowed {P : Process S A} {allowed : S → A → Prop}
    (decides : ∀ s a, allowed s a ∨ ¬ allowed s a) {q : S → R} {Fails : R → Prop}
    {keeps : S → Prop} (rr : ReRevisableBy P allowed q Fails keeps) {s t : S} {plan : List A}
    (path : Trace P s plan t) (changed : q t ≠ q s) :
    ∃ pre a post m m', plan = pre ++ a :: post ∧ Trace P s pre m ∧ q m = q s ∧ P.step m a m' ∧
      allowed m a ∧ Trace P m' post t :=
  rr.only.changePasses decides path changed

/-- Every change of a standard re-revisable by those it acts on splits at a step made by one the
standard then in force acts on. -/
theorem ReRevisable.changeByActedOn {P : Process S A} {mover : A → Ag}
    {actsOn : R → Ag → Prop} (decides : ∀ r g, actsOn r g ∨ ¬ actsOn r g) {q : S → R}
    {Fails : R → Prop} {keeps : S → Prop} (rr : ReRevisable P mover actsOn q Fails keeps)
    {s t : S} {plan : List A} (path : Trace P s plan t) (changed : q t ≠ q s) :
    ∃ pre a post m m', plan = pre ++ a :: post ∧ Trace P s pre m ∧ q m = q s ∧ P.step m a m' ∧
      actsOn (q m) (mover a) ∧ Trace P m' post t :=
  ReRevisableBy.changeByAllowed (fun x a => decides (q x) (mover a)) rr path changed

/-- A recoverable state in the failure kernel refutes re-revisability. -/
theorem ReRevisableBy.notOfFailureKernel {P : Process S A} {allowed : S → A → Prop}
    {q : S → R} {Fails : R → Prop} {keeps : S → Prop} {s : S}
    (kernel : Gfp (guardBoxOp (stepRel P) (fun x => Fails (q x))) s)
    (rec : RecoverableBy P keeps s) :
    ¬ ReRevisableBy P allowed q Fails keeps :=
  fun rr =>
    have always := (gfpStepViability P (fun x => Fails (q x)) s).mp kernel
    match rr.repairs s rec (always s ⟨[], .nil s⟩) with
    | ⟨plan, t, path, ok, _⟩ => ok (always t ⟨plan, path⟩)

/-- A step-closed region inside the failures containing a recoverable state refutes
re-revisability. -/
theorem ReRevisableBy.notOfLocked {P : Process S A} {allowed : S → A → Prop}
    {q : S → R} {Fails : R → Prop} {keeps : S → Prop} {L : S → Prop}
    (closed : Closed (stepRel P) L) (inside : ∀ x, L x → Fails (q x)) {s : S} (atS : L s)
    (rec : RecoverableBy P keeps s) :
    ¬ ReRevisableBy P allowed q Fails keeps :=
  ReRevisableBy.notOfFailureKernel
    (gfpGreatest ((postFixedGuardBoxOpIff _ _ L).mpr ⟨inside, closed⟩) s atS) rec

/-- At `x`, no enabled move is allowed. -/
def SilentBy (P : Process S A) (allowed : S → A → Prop) (x : S) : Prop :=
  ∀ a y, P.step x a y → ¬ allowed x a

/-- At `x`, no enabled move is made by an agent the current standard acts on. -/
abbrev Silent (P : Process S A) (mover : A → Ag) (actsOn : R → Ag → Prop) (q : S → R) (x : S) :
    Prop :=
  SilentBy P (fun s a => actsOn (q s) (mover a)) x

/-- Multi-mover re-revisability: a move is allowed when the current standard acts on at least one
agent participating in it. -/
abbrev ReRevisableAmong (P : Process S A) (movers : S → A → Ag → Prop) (actsOn : R → Ag → Prop)
    (q : S → R) (Fails : R → Prop) (keeps : S → Prop) : Prop :=
  ReRevisableBy P (fun s a => ∃ g, movers s a g ∧ actsOn (q s) g) q Fails keeps

/-- Single-mover re-revisability is the singleton case of `ReRevisableAmong`. -/
theorem reRevisableIffAmong {P : Process S A} {mover : A → Ag} {actsOn : R → Ag → Prop}
    {q : S → R} {Fails : R → Prop} {keeps : S → Prop} :
    ReRevisable P mover actsOn q Fails keeps ↔
      ReRevisableAmong P (fun _ a g => g = mover a) actsOn q Fails keeps :=
  ⟨fun rr => ⟨fun s a t step no => rr.only s a t step (fun acted => no ⟨mover a, rfl, acted⟩),
     rr.repairs⟩,
   fun rr => ⟨fun s a t step no => rr.only s a t step (fun ⟨_, same, acted⟩ => no (same ▸ acted)),
     rr.repairs⟩⟩

/-- Silenced, a standard cannot be restored: in a step-closed region where no allowed move can be
made, a recoverable failing state refutes re-revisability. -/
theorem ReRevisableBy.notOfSilenced {P : Process S A} {allowed : S → A → Prop}
    {q : S → R} {Fails : R → Prop} {keeps : S → Prop} {L : S → Prop}
    (stays : Closed (stepRel P) L) (quiet : ∀ x, L x → SilentBy P allowed x) {s : S}
    (atS : L s) (fails : Fails (q s)) (rec : RecoverableBy P keeps s) :
    ¬ ReRevisableBy P allowed q Fails keeps :=
  fun rr => ReRevisableBy.notOfLocked (L := fun x => L x ∧ Fails (q x))
    (fun x ⟨inL, failing⟩ y ⟨a, step⟩ =>
      ⟨stays x inL y ⟨a, step⟩, (rr.only x a y step (quiet x inL a y step)) ▸ failing⟩)
    (fun _ held => held.2) ⟨atS, fails⟩ rec rr

/-- Single-mover silenced obstruction. -/
theorem ReRevisable.notOfSilenced {P : Process S A} {mover : A → Ag} {actsOn : R → Ag → Prop}
    {q : S → R} {Fails : R → Prop} {keeps : S → Prop} {L : S → Prop}
    (stays : Closed (stepRel P) L) (quiet : ∀ x, L x → Silent P mover actsOn q x) {s : S}
    (atS : L s) (fails : Fails (q s)) (rec : RecoverableBy P keeps s) :
    ¬ ReRevisable P mover actsOn q Fails keeps :=
  ReRevisableBy.notOfSilenced stays quiet atS fails rec

/-- Witness process flipping a Boolean on each step. -/
def flip : Process Bool Unit := detProcess Bool.not

/-- The silenced obstruction needs `only`: without it, a move outside the allowed set can repair a
silent failing state immediately. -/
theorem silencedNeedsOnly :
    Closed (stepRel flip) (fun _ => True) ∧
      (∀ x, Silent flip (fun _ => ()) (fun (_ : Bool) (_ : Unit) => False) id x) ∧
      RecoverableBy flip (fun _ => True) false ∧
      (∀ s, RecoverableBy flip (fun _ => True) s → s = false →
        ∃ plan t, Trace flip s plan t ∧ ¬ t = false ∧ True) ∧
      ¬ KeptByAt flip (fun s a => (fun (_ : Bool) (_ : Unit) => False) (id s) a) id :=
  ⟨fun _ _ _ _ => trivial,
   fun _ _ _ _ no => no,
   ⟨[], false, .nil false, trivial⟩,
   fun s _ isFalse => ⟨[()], true, .cons (show (true : Bool) = !s from isFalse ▸ rfl) (.nil true),
     Bool.noConfusion, trivial⟩,
   fun kept => Bool.noConfusion (kept false () true rfl (fun no => no))⟩

/-- Parity by recursion, used in `reRevisableNeverSettles`. -/
def odd : Nat → Bool
  | 0 => false
  | n + 1 => !odd n

/-- Witness process that steps on `true` and stays on `false`. -/
def stepOrStay : Process Nat Bool := ⟨fun s a t => (a = true ∧ t = s + 1) ∨ (a = false ∧ t = s)⟩

/-- Repairable at every failure need not settle: every failure can be repaired by an allowed move,
and from every state a failure remains reachable (though not forced on every infinite execution,
since `false` may stutter). -/
theorem reRevisableNeverSettles :
    ReRevisable stepOrStay id (fun _ g => g = true) odd (fun r => r = true) (fun _ => True) ∧
      Voiced stepOrStay id (fun _ g => g = true) odd (fun r => r = true) ∧
      ∀ s, ∃ plan t, Trace stepOrStay s plan t ∧ odd t = true :=
  ⟨⟨fun _ _ _ step notActed => match step with
      | .inl ⟨moved, _⟩ => absurd moved notActed
      | .inr ⟨_, stays⟩ => stays ▸ rfl,
    fun s _ fails => ⟨[true], s + 1, .cons (.inl ⟨rfl, rfl⟩) (.nil _), fun again => by
      have step : odd (s + 1) = !odd s := rfl
      rw [step, show odd s = true from fails] at again
      exact Bool.noConfusion again, trivial⟩⟩,
   fun s g _ acted => ⟨g, s + 1, rfl, .inl ⟨acted, rfl⟩⟩,
   fun s => match h : odd s with
     | true => ⟨[], s, .nil s, h⟩
     | false => ⟨[true], s + 1, .cons (.inl ⟨rfl, rfl⟩) (.nil _), by
         show (!odd s) = true
         rw [h]; rfl⟩⟩

/-- The two-level turn loop of `Observation.turn` viewed as a process; move `true` reads the rule
and move `false` holds it fixed. -/
def turnProcess (f : S → R → S) (h : S → R → R) : Process (S × R) Bool :=
  ⟨fun p b p' => p' = turn f h b p⟩

/-- Under the three-premise lock of `Observation.turnLocked`, a recoverable locked configuration
refutes re-revisability for any failure satisfied by every favouring rule. Live
`Observation.ReadsShare` generalizes the archived stateless condition by comparing ordered prior
rules; `M` is required reflexive and transitive explicitly, while `P` needs no preorder laws. -/
theorem ReRevisableBy.notOfRuleCapture {P : S → S → Prop} {M : R → R → Prop}
    {favours : R → Prop} {f : S → R → S} {h : S → R → R}
    (hMRefl : ∀ g, M g g) (hMTrans : ∀ {a b c}, M a b → M b c → M a c)
    (raises : Raises P favours f) (monotone : ReadsShare P M h)
    (upper : ∀ {g g'}, M g g' → favours g → favours g')
    {Fails : R → Prop} (failsOf : ∀ g, favours g → Fails g)
    {allowed : S × R → Bool → Prop} {keeps : S × R → Prop} {p : S × R}
    (lock : Locked M favours h p) (rec : RecoverableBy (turnProcess f h) keeps p) :
    ¬ ReRevisableBy (turnProcess f h) allowed Prod.snd Fails keeps :=
  ReRevisableBy.notOfLocked (L := Locked M favours h)
    (fun x lx _ ⟨b, step⟩ =>
      step ▸ (turnLocked hMRefl hMTrans raises monotone upper b x lx).1)
    (fun x lx => failsOf x.2 lx.1) lock rec

end ReRevisable

/-! ## 4. Repair in time -/

section InTime

variable {C : Type u}

/-- The course process: revise the future, keep the past. A state pairs a course with the step up
to which it is fixed; each step moves to a feasible course agreeing through that step, one step
further on. -/
def courseProcess (feasible : (Nat → C → Nat) → Prop) : Process ((Nat → C → Nat) × Nat) Unit :=
  ⟨fun p _ p' => p'.2 = p.2 + 1 ∧ feasible p'.1 ∧ AgreeUpTo p'.1 p.1 p.2⟩

/-- Along the course process, what is reached agrees with the start through its fixed step, and the
step does not decrease. -/
theorem courseProcessKeepsPast {feasible : (Nat → C → Nat) → Prop} :
    ∀ {p p' : (Nat → C → Nat) × Nat} {plan : List Unit}, Trace (courseProcess feasible) p plan p' →
      AgreeUpTo p'.1 p.1 p.2 ∧ p.2 ≤ p'.2
  | _, _, [], .nil _ => ⟨fun _ _ _ => rfl, Nat.le_refl _⟩
  | p, _, _ :: _, .cons ⟨next, _, agree⟩ tail =>
    match courseProcessKeepsPast tail with
    | ⟨agree', later⟩ =>
      ⟨fun t le c => (agree' t (next ▸ Nat.le_succ_of_le le) c).trans (agree t le c),
       Nat.le_trans (next ▸ Nat.le_succ p.2) later⟩

/-- Recoverability on the course process coincides with `Deadlines.Recoverable`. -/
theorem recoverableByCoursesIff {feasible keeps : (Nat → C → Nat) → Prop}
    {l : Nat → C → Nat} {n : Nat} :
    RecoverableBy (courseProcess feasible) (fun p => feasible p.1 ∧ keeps p.1) (l, n) ↔
      Recoverable feasible keeps l n :=
  ⟨fun ⟨_, p', path, fe, keep⟩ => ⟨p'.1, fe, (courseProcessKeepsPast path).1, keep⟩,
   fun ⟨l', fe, agree, keep⟩ =>
     ⟨[()], (l', n + 1), .cons ⟨rfl, fe, agree⟩ (.nil _), fe, keep⟩⟩

/-- Recoverability on the course process holds exactly before the point of no return. -/
theorem recoverableByCoursesIffBefore {feasible keeps : (Nat → C → Nat) → Prop}
    {l : Nat → C → Nat} {N n : Nat} (point : NoReturnAt feasible keeps l N) :
    RecoverableBy (courseProcess feasible) (fun p => feasible p.1 ∧ keeps p.1) (l, n) ↔ n < N :=
  recoverableByCoursesIff.trans point.recoverableIff

/-- On the course process, given re-revisability, a failing state admits a repair keeping what it is
for exactly when the repair starts before the original course's point of no return. Completion may
occur later on a revised course agreeing through `n`. -/
theorem ReRevisableBy.repairsInTime {feasible keeps : (Nat → C → Nat) → Prop}
    {allowed : (Nat → C → Nat) × Nat → Unit → Prop} {R : Type w}
    {q : (Nat → C → Nat) × Nat → R} {Fails : R → Prop}
    (rr : ReRevisableBy (courseProcess feasible) allowed q Fails (fun p => feasible p.1 ∧ keeps p.1))
    {l : Nat → C → Nat} {N n : Nat} (point : NoReturnAt feasible keeps l N) (fails : Fails (q (l, n))) :
    (∃ plan t, Trace (courseProcess feasible) (l, n) plan t ∧ ¬ Fails (q t) ∧
        feasible t.1 ∧ keeps t.1) ↔ n < N :=
  ⟨fun ⟨plan, t, path, _, kept⟩ => (recoverableByCoursesIffBefore point).mp ⟨plan, t, path, kept⟩,
   fun lt => rr.repairs (l, n) ((recoverableByCoursesIffBefore point).mpr lt) fails⟩

end InTime

end Dao.Core.Structure.StandardSoundness
