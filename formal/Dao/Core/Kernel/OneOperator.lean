import Dao.Core.Kernel.Unit

set_option genInjectivity false

/-!
# One operator, starting from one unit

A unit is a process, a window through which it is read, and a guard it must keep. What can be
kept, what can be known, and when is a reading enough to choose by?

**Main theorem.** `oneOperator`: four regions are each the largest part of a guard closed under a
relation. They are where the guard lasts, where a reader can tell that it lasts, where it lasts
through any mix of steps and swaps between states that look the same, and the body of the unit.

**Main theorem.** `bodyIffNoChoice`: let someone who sees only the reading pick the action,
and the world pick the outcome. `CanKeep` is the largest region where the reading is always enough
to choose safely. Merge all actions into one, so that nothing is left to choose, and `CanKeep` is
the body of the unit.

**Assumes.** Nothing beyond the definitions. The chooser remembers nothing: at every step the
choice must work for every state with the present reading, including states that the past has ruled
out. `Dao.Core.Kernel.BeliefFilter` treats a reader who remembers.

**Does not show.** That a guard is lost outside `CanKeep`. A fixed rule may happen to keep it, though
the reading does not show that the rule is safe (`keptWithoutKnowing`). `CanKeep` says that a good
action exists at each reading; it does not compute one. Nor does this file show that units compose,
or that a vocabulary is final: neither is an instance of this operator. The process, the window, the
guard and the actions are all given, and nothing here says how any of them came to be. The
mathematics is the standard theory of greatest fixed points, and no novelty is claimed.
-/

namespace Dao.Core.Kernel.OneOperator

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.JointKernel
open Dao.Core.Kernel.Unit

universe u v w

variable {S : Type u} {A : Type v} {O : Type w}

/-! ## The operator without a chooser -/

/-- Four notions, one operator. `BestSound R G` is the largest part of `G` closed under `R`.

1. The guard lasts along every path: `R` is one step.
2. A reader knows that it lasts: `R` is "same reading", inside the first set.
3. It lasts through any mix of steps and swaps between look-alikes: `R` is one step or same reading.
   This asks more than being able to tell at every later step (`JointKernel.sixSeparates`).
4. The body of the unit: as 3, inside the states that can also still step. -/
theorem oneOperator (T : Triple S A O) (s : S) :
    (ViabilityKernel T.proc T.guard s ↔ BestSound (stepRel T.proc) T.guard s) ∧
    (KnowsAlways T.proc T.window T.guard s ↔
      BestSound (fun a b => T.window a = T.window b) (ViabilityKernel T.proc T.guard) s) ∧
    (JointKernel T.proc T.window T.guard s ↔
      BestSound (fun a b => stepRel T.proc a b ∨ T.window a = T.window b) T.guard s) ∧
    (T.body s ↔
      BestSound (fun a b => stepRel T.proc a b ∨ T.window a = T.window b) T.liveGuard s) :=
  ⟨kernelIffGfp, knowsAlwaysIffBestSound .., jointKernelIffBestSound .., jointKernelIffBestSound ..⟩

/-! ## The operator with a chooser -/

/-- One action that works for every state with the present reading: the guard holds there, the
action can be taken there, and every outcome lands in `K`. -/
def chooseOp (T : Triple S A O) (K : S → Prop) (s : S) : Prop :=
  ∃ a, ∀ r, T.window s = T.window r →
    T.guard r ∧ Enabled T.proc r a ∧ ∀ t, T.proc.step r a t → K t

theorem chooseOpMono (T : Triple S A O) : MonotoneOp (chooseOp T) :=
  fun _ _ sub _ ⟨a, ok⟩ => ⟨a, fun r e =>
    ⟨(ok r e).1, (ok r e).2.1, fun t st => sub t ((ok r e).2.2 t st)⟩⟩

/-- The largest region where the reading is always enough to choose safely: at every state with a
reading met there the guard holds, one and the same action can be taken, and each of its outcomes
stays in the region. So "always" covers whatever any look-alike might do next, not only the path
actually taken. A state that cannot step is outside. -/
def CanKeep (T : Triple S A O) : S → Prop :=
  Gfp (chooseOp T)

/-- `CanKeep` holds at `s` exactly when `s` lies in some set `K` such that, for each state in `K`,
the guard holds at every state with its reading, and one action can be taken at all of them and
always lands in `K`. -/
theorem canKeepIff (T : Triple S A O) (s : S) :
    CanKeep T s ↔ ∃ K : S → Prop, K s ∧ ∀ r, K r → chooseOp T K r :=
  ⟨fun h => ⟨CanKeep T, h, fun r hr => (gfpFixed (chooseOpMono T) r).mp hr⟩,
   fun ⟨_, h, post⟩ => gfpGreatest post s h⟩

/-- `CanKeep` depends only on the reading. -/
theorem canKeepReadable (T : Triple S A O) {s r : S} (e : T.window s = T.window r)
    (h : CanKeep T s) : CanKeep T r :=
  have ⟨a, ok⟩ := (gfpFixed (chooseOpMono T) s).mp h
  (gfpFixed (chooseOpMono T) r).mpr ⟨a, fun x ex => ok x (e.trans ex)⟩

/-- When equal readings mean equal states, choosing is the familiar "some action, every outcome". -/
theorem chooseOpSeeingAll (T : Triple S A O) (sees : ∀ s r, T.window s = T.window r → s = r)
    (K : S → Prop) (s : S) :
    chooseOp T K s ↔ T.guard s ∧ ∃ a, Enabled T.proc s a ∧ ∀ t, T.proc.step s a t → K t :=
  ⟨fun ⟨a, ok⟩ => ⟨(ok s rfl).1, a, (ok s rfl).2⟩,
   fun ⟨g, a, ok⟩ => ⟨a, fun r e => by cases sees s r e; exact ⟨g, ok⟩⟩⟩

/-- So when equal readings mean equal states, `CanKeep` is the largest region where the guard holds
and, at each state, some action can be taken all of whose outcomes stay in the region. -/
theorem canKeepSeeingAll (T : Triple S A O) (sees : ∀ s r, T.window s = T.window r → s = r) (s : S) :
    CanKeep T s ↔
      Gfp (fun K r => T.guard r ∧ ∃ a, Enabled T.proc r a ∧ ∀ t, T.proc.step r a t → K t) s :=
  ⟨gfpMono (fun K r => (chooseOpSeeingAll T sees K r).mp) s,
   gfpMono (fun K r => (chooseOpSeeingAll T sees K r).mpr) s⟩

/-! ## The body is the case without a choice -/

/-- The same unit with all actions merged into one, so that nothing is left to choose. -/
def noChoice (T : Triple S A O) : Triple S PUnit.{1} O where
  proc := ⟨fun s _ t => stepRel T.proc s t⟩
  window := T.window
  guard := T.guard

/-- The body of a unit is `CanKeep` of the same unit with all its actions merged into one. -/
theorem bodyIffNoChoice (T : Triple S A O) (s : S) :
    T.body s ↔ CanKeep (noChoice T) s := by
  constructor
  · refine fun h => (canKeepIff (noChoice T) s).mpr ⟨T.body, h, fun r hr => ⟨⟨⟩, fun x e => ?_⟩⟩
    have hx : T.body x := T.bodyCert.2 r hr x e
    have ⟨g, a, t, st⟩ := T.bodyCert.1.within x hx
    exact ⟨g, ⟨t, a, st⟩, fun y ⟨b, sty⟩ => T.bodyCert.1.closed x b y sty hx⟩
  · refine T.bodyLargest ⟨fun r hr => ?_, fun r a t st hr => ?_⟩
      (fun _ hr _ e => canKeepReadable (noChoice T) e hr) s
    · have ⟨_, ok⟩ := (gfpFixed (chooseOpMono (noChoice T)) r).mp hr
      have ⟨g, ⟨t, a, st⟩, _⟩ := ok r rfl
      exact ⟨g, a, t, st⟩
    · have ⟨_, ok⟩ := (gfpFixed (chooseOpMono (noChoice T)) r).mp hr
      exact (ok r rfl).2.2 t ⟨a, st⟩

/-- Inside the body every action is safe. A chooser can use this if, for each reading that occurs in
the body, one and the same action can be taken at every state with that reading. -/
theorem canKeepOfBody (T : Triple S A O)
    (shared : ∀ s, T.body s → ∃ a, ∀ r, T.window s = T.window r → Enabled T.proc r a)
    (s : S) (h : T.body s) : CanKeep T s := by
  refine (canKeepIff T s).mpr ⟨T.body, h, fun r hr => ?_⟩
  have ⟨a, on⟩ := shared r hr
  refine ⟨a, fun x e => ?_⟩
  have hx : T.body x := T.bodyCert.2 r hr x e
  exact ⟨(T.bodyCert.1.within x hx).1, on x e, fun t st => T.bodyCert.1.closed x a t st hx⟩

/-- That premise is exact: without it, some state of the body is outside `CanKeep`. -/
theorem bodyInCanKeepIff (T : Triple S A O) :
    (∀ s, T.body s → CanKeep T s) ↔
      ∀ s, T.body s → ∃ a, ∀ r, T.window s = T.window r → Enabled T.proc r a :=
  ⟨fun sub s h =>
     have ⟨a, ok⟩ := (gfpFixed (chooseOpMono T) s).mp (sub s h)
     ⟨a, fun r e => (ok r e).2.1⟩,
   canKeepOfBody T⟩

/-! ## Four ways the notions come apart -/

/-- Choosing matters: action `true` stays at `true`, action `false` falls to `false`, and the guard
asks for `true`. -/
def careful : Triple Bool Bool Bool where
  proc := ⟨fun s a t => t = (s && a)⟩
  window := id
  guard s := s = true

/-- A good choice keeps the guard, though not every action does. -/
theorem choiceMatters : CanKeep careful true ∧ ¬ careful.body true := by
  constructor
  · refine (canKeepIff careful true).mpr ⟨fun s => s = true, rfl, fun r hr => ⟨true, fun x e => ?_⟩⟩
    have hx : x = true := (show r = x from e).symm.trans hr
    exact ⟨hx, ⟨x && true, rfl⟩, fun t (st : t = (x && true)) => by rw [st, hx]; rfl⟩
  · intro h
    have := (careful.bodyCert.1.within false (careful.bodyCert.1.closed true false false rfl h)).1
    exact Bool.noConfusion this

/-- Two places that need opposite actions, and a place where the guard is lost. -/
inductive Place where
  | left
  | right
  | lost

/-- On the left only `true` is safe, on the right only `false`. -/
def Place.next : Place → Bool → Place
  | .left, true => .left
  | .left, false => .lost
  | .right, true => .lost
  | .right, false => .right
  | .lost, true => .lost
  | .lost, false => .lost

/-- Read a unit on `Place` through any window. -/
def fork (q : Place → O) : Triple Place Bool O where
  proc := ⟨fun s a t => t = s.next a⟩
  window := q
  guard s := s ≠ .lost

/-- A window that shows only whether the guard is lost. -/
def Place.onlyLost : Place → Bool
  | .left => false
  | .right => false
  | .lost => true

/-- Seeing matters: at each of the two places some action keeps the guard, yet nobody who sees
them as one can tell which. -/
theorem seeingMatters :
    (CanKeep (fork id) .left ∧ CanKeep (fork id) .right) ∧
      ¬ CanKeep (fork Place.onlyLost) .left ∧ ¬ CanKeep (fork Place.onlyLost) .right := by
  have ne : ∀ p : Place, p = .left ∨ p = .right → p ≠ .lost := fun _ h e => by
    subst e; exact h.elim (fun h => nomatch h) (fun h => nomatch h)
  have keep : ∀ s : Place, s = .left ∨ s = .right → CanKeep (fork id) s := fun s hs => by
    refine (canKeepIff (fork id) s).mpr ⟨fun p => p = .left ∨ p = .right, hs, fun r hr => ?_⟩
    cases hr with
    | inl h => exact ⟨true, fun x e => by
        have hx : x = .left := (show r = x from e).symm.trans h
        subst hx
        exact ⟨ne _ (.inl rfl), ⟨_, rfl⟩, fun t st => .inl st⟩⟩
    | inr h => exact ⟨false, fun x e => by
        have hx : x = .right := (show r = x from e).symm.trans h
        subst hx
        exact ⟨ne _ (.inr rfl), ⟨_, rfl⟩, fun t st => .inr st⟩⟩
  have lostFails : ¬ CanKeep (fork Place.onlyLost) .lost := fun h =>
    have ⟨_, ok⟩ := (gfpFixed (chooseOpMono _) _).mp h
    (ok .lost rfl).1 rfl
  have leftFails : ¬ CanKeep (fork Place.onlyLost) .left := fun h =>
    match (gfpFixed (chooseOpMono _) _).mp h with
    | ⟨true, ok⟩ => lostFails ((ok .right rfl).2.2 .lost rfl)
    | ⟨false, ok⟩ => lostFails ((ok .left rfl).2.2 .lost rfl)
  exact ⟨⟨keep _ (.inl rfl), keep _ (.inr rfl)⟩, leftFails, fun h => leftFails
    (canKeepReadable (fork Place.onlyLost) (s := Place.right) (r := Place.left) rfl h)⟩

/-- Keeping is not yet knowing: someone who always plays `true` stays on the left forever and keeps
the guard, though the reading does not show that `true` is safe there. -/
theorem keptWithoutKnowing :
    ((fork Place.onlyLost).guard .left ∧ Enabled (fork Place.onlyLost).proc .left true ∧
      ∀ t, (fork Place.onlyLost).proc.step .left true t → t = .left) ∧
      ¬ CanKeep (fork Place.onlyLost) .left :=
  ⟨⟨(fun e => nomatch e), ⟨_, rfl⟩, fun _ st => st⟩, seeingMatters.2.1⟩

/-- Two states that look alike. Each can only stay, and only by its own action. -/
def noSharedMove : Triple Bool Bool PUnit.{1} where
  proc := ⟨fun s a t => a = s ∧ t = s⟩
  window _ := ⟨⟩
  guard _ := True

/-- Being safe is not yet being able to choose: nothing can go wrong here, but no single action is
available at both states. So `canKeepOfBody` needs its premise. -/
theorem safeWithoutChoice : (∀ s, noSharedMove.body s) ∧ ∀ s, ¬ CanKeep noSharedMove s := by
  constructor
  · intro s
    exact noSharedMove.bodyLargest (K := fun _ => True)
      ⟨fun r _ => ⟨trivial, r, r, rfl, rfl⟩, fun _ _ _ _ _ => trivial⟩ (fun _ _ _ _ => trivial) s trivial
  · intro s h
    have ⟨a, ok⟩ := (gfpFixed (chooseOpMono _) s).mp h
    have ⟨_, onTrue, _⟩ := (ok true rfl).2.1
    have ⟨_, onFalse, _⟩ := (ok false rfl).2.1
    exact Bool.noConfusion (onTrue.symm.trans onFalse)

end Dao.Core.Kernel.OneOperator
