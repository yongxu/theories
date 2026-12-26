import Dao.Alignment.Theory.UnaskedResponse
import Dao.Core.Kernel.Continuation

set_option genInjectivity false
set_option autoImplicit false

/-!
# Predicting agreement, bringing it about, and recovering a position

**Main theorem.** `coordinateIffPath`: Given a consistent log, a single move guarantees agreement between two positions if and only if they are connected by a path in the log graph.

One encounter starts from two Boolean positions. We can ask whether they
agree. Both parties may respond, even simultaneously. A reply in the earlier
log compares two positions *before* this encounter. It is not a measurement
of any later state. No truthful world label or access to mental states is
assumed. A command to set a position is a stronger operation than a flip.
-/

namespace Dao.Alignment.Theory.Perspective

open Dao.Core.Kernel.Continuation Dao.Core.Kernel.Unfolding
open Dao.Alignment.Theory.UnaskedResponse

abbrev Pair := Bool × Bool

def gap (s : Pair) : Bool := s.1 ^^ s.2

def agree (_ : Unit) (s : Pair) : Prop := gap s = false

/-- The command specifies which sides change, with no access to either bit. -/
def move (s a : Pair) : Pair := (s.1 ^^ a.1, s.2 ^^ a.2)

theorem gapMove (s a : Pair) : gap (move s a) = (gap s ^^ gap a) := by
  obtain ⟨x, y⟩ := s
  obtain ⟨u, v⟩ := a
  cases x <;> cases y <;> cases u <;> cases v <;> rfl

private theorem readGap {A : Type} {step : Pair → A → Pair} {s t : Pair}
    (h : Same step agree s t) : gap s = gap t := by
  have e : gap s = false ↔ gap t = false := sameNow h ()
  cases l : gap s <;> cases r : gap t
  · rfl
  · cases (r.symm.trans (e.mp l))
  · cases (l.symm.trans (e.mpr r))
  · rfl

/-- A whole script of coupled responses may depend on the current disagreement.
No such script can read orientation. The response law is supplied, not learned. -/
def respond (s : Pair) (rule : Bool → Pair) : Pair := move s (rule (gap s))

theorem sameIffGap (s t : Pair) : Same respond agree s t ↔ gap s = gap t := by
  refine ⟨readGap, sameOfClosed (fun p q => gap p = gap q) ?_ ?_ s t⟩
  · intro p q eq _
    exact ⟨fun h => eq.symm.trans h, fun h => eq.trans h⟩
  · intro p q eq rule
    unfold respond
    rw [gapMove, gapMove, eq]

/-- Copying is computed from the comparison. Simultaneous attempts to match
the other exchange the two positions. An observer of agreement alone cannot
tell this apart from both parties ignoring one another. -/
theorem copyBoth (s : Pair) :
    respond s (fun d => (d, d)) = (s.2, s.1) ∧
    Same respond agree (respond s (fun d => (d, d))) s ∧
    agree () (respond s (fun d => (false, d))) := by
  refine ⟨?_, (sameIffGap _ _).mpr ?_, ?_⟩ <;>
    obtain ⟨x, y⟩ := s <;> cases x <;> cases y <;> rfl

/-- Setting the right position to a fixed value can expose the left position.
This action presupposes delivery and uptake. -/
def tell (s : Pair) (v : Bool) : Pair := (s.1, v)

theorem sameWithTell (s t : Pair) :
    Same (extendStep respond tell) agree s t ↔ s = t := by
  constructor
  · intro h
    have e := readGap h
    have d := readGap (sameStep h (.inr false))
    obtain ⟨x, y⟩ := s
    obtain ⟨u, v⟩ := t
    cases x <;> cases y <;> cases u <;> cases v <;>
      solve | rfl | cases d | cases e
  · intro h
    cases h
    exact fun _ => Iff.rfl

variable {X : Type} {log : List (Reply X)} {f : X → Bool}

/-- Even an unlimited supply of relative comparisons leaves an alternative. -/
theorem complementFits (fit : Fits log f) : Fits log (fun x => !(f x)) := by
  intro e mem
  have inv : (!(f e.left) ^^ !(f e.right)) = (f e.left ^^ f e.right) := by
    cases f e.left <;> cases f e.right <;> rfl
  exact inv.trans (fit e mem)

/-- Predicting agreement after *all* possible messages of specific content
is impossible from comparisons alone, even if every pair was compared. -/
theorem tellSeparates (fit : Fits log f) (x y : X) :
    ∃ g, Fits log g ∧ Same respond agree (f x, f y) (g x, g y) ∧
      ¬ Same (extendStep respond tell) agree (f x, f y) (g x, g y) := by
  refine ⟨_, complementFits fit, (sameIffGap _ _).mpr ?_, fun h => ?_⟩
  · unfold gap
    dsimp only
    cases f x <;> cases f y <;> rfl
  · have eq : f x = !(f x) := congrArg Prod.fst ((sameWithTell _ _).mp h)
    cases e : f x <;> rw [e] at eq <;> cases eq

private theorem moveSucceeds (s a : Pair) : agree () (move s a) ↔ gap s = gap a := by
  unfold agree
  rw [gapMove]
  cases gap s <;> cases gap a <;> decide

variable [DecidableEq X]

/-- One common command has to work across every compatible assignment.
The witness can be obtained from the receiver's computed answer. -/
theorem coordinateIffPath (possible : ∃ f, Fits log f) (x y : X) :
    (∃ a, ∀ g, Fits log g → agree () (move (g x, g y) a)) ↔ Reach (graph log) x y := by
  refine Iff.trans ?_ (answersIffPath log x y)
  constructor
  · rintro ⟨a, ok⟩
    exact ⟨gap a, (answerIffAgreement possible x y _).mpr
      fun g fit => (moveSucceeds _ _).mp (ok g fit)⟩
  · rintro ⟨b, got⟩
    refine ⟨(false, b), fun g fit => (moveSucceeds _ _).mpr ?_⟩
    exact ((answerIffAgreement possible x y b).mp got g fit).trans
      (show b = gap (false, b) by cases b <;> rfl)

/-- The same reachability condition settles ALL later relative tests. -/
theorem predictIffPath (fit : Fits log f) (x y : X) :
    (∀ g, Fits log g → Same respond agree (f x, f y) (g x, g y)) ↔
      Reach (graph log) x y := by
  refine Iff.trans ?_ (answersIffPath log x y)
  have possible : ∃ g, Fits log g := ⟨_, fit⟩
  constructor
  · intro ok
    exact ⟨_, (answerIffAgreement possible x y (f x ^^ f y)).mpr
      fun g hg => ((sameIffGap _ _).mp (ok g hg)).symm⟩
  · rintro ⟨b, got⟩ g hg
    have known := (answerIffAgreement possible x y b).mp got
    exact (sameIffGap _ _).mpr ((known f fit).trans (known g hg).symm)

private theorem complementOfNe (a b : Bool) (ne : ¬ a = b) : (!a) = b := by
  cases a <;> cases b <;> first | rfl | exact False.elim (ne rfl)

private theorem complementGap (a b : Bool) : gap (!a, !b) = gap (a, b) := by
  cases a <;> cases b <;> rfl

private theorem pairOfGap (a b c : Bool) (eq : gap (a, b) = gap (a, c)) :
    (a, b) = (a, c) := by
  cases a <;> cases b <;> cases c <;> first | rfl | cases eq

/-- Knowing one's own position is enough to impose agreement even with
no path. Predicting all possible outcomes of communication still costs a path. -/
theorem withOwn (fit : Fits log f) (x y : X) :
    (∀ g : X → Bool, g x = f x → agree () (tell (g x, g y) (f x))) ∧
    ((∀ g, Fits log g → g x = f x →
       Same (extendStep respond tell) agree (f x, f y) (g x, g y)) ↔ Reach (graph log) x y) := by
  constructor
  · intro g eq
    rw [eq]
    cases f x <;> rfl
  constructor
  · intro ok
    refine (predictIffPath fit x y).mp ?_
    intro g hg
    apply (sameIffGap _ _).mpr
    by_cases eq : g x = f x
    · exact congrArg gap ((sameWithTell _ _).mp (ok g hg eq))
    · have p := (sameWithTell _ _).mp (ok _ (complementFits hg)
        (complementOfNe _ _ eq))
      exact (congrArg gap p).trans (complementGap _ _)
  · intro path g hg eq
    have d := (sameIffGap _ _).mp ((predictIffPath fit x y).mpr path g hg)
    apply (sameWithTell _ _).mpr
    rw [eq] at d ⊢
    exact pairOfGap _ _ _ d

end Dao.Alignment.Theory.Perspective
