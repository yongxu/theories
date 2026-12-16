import TurnScript

/-!
# One extra bit in total attains the unrestricted optimum
-/
set_option autoImplicit false
namespace FeedbackBudget

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize MovingAssay
open ReadAssay (sign signs)
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j b : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}

open AssayScale ThinReply ShortScript TurnScript RemainingTests

variable {p : Menu R}

def reader (p : Menu R) (N lag : Nat) (o : S) (w j : Nat) (s : State S) :
    Trial R j 1 :=
  if (gap x y s.book).natAbs < w then .done (false,false)
  else if 0 ≤ gap x y s.book then build p N lag o w j s
  else turn (build (reverseMenu p) N lag o w j s)

theorem adequate (m : Valid o life p) (pos : 0 < w)
    (yes : within R N lag o life w s j) :
    solvesWith N lag o life w s (reader p N lag o w j s) := by
  intro f
  unfold reader
  split
  · rename_i small
    simp only [run,gives,(splitIff m.hi m.lo w f s.book).1,(splitIff m.hi m.lo w f s.book).2,
      Bool.false_eq_true,false_iff,CanExplain]
    unfold gap at small
    omega
  · rename_i large
    split
    · rename_i lead
      have n : (w : Int) ≤ gap x y s.book := by omega
      rw [RemainingTests.exact m.hi m.lo m.both p.i.property p.l.property p.c.property pos n] at yes
      exact correct m.hi m.lo pos n (buildCorrect m (physical N lag o life w s.book f) pos n yes)
    · have n : (w : Int) ≤ gap y x s.book := by
        rw [gap,flip_read]
        unfold gap at *
        omega
      have v := TurnScript.valid m
      have rev := FlipRecord.reverseTest m.hi m.lo yes
      rw [RemainingTests.exact v.hi v.lo v.both (reverseMenu p).i.property
        (reverseMenu p).l.property (reverseMenu p).c.property pos n] at rev
      rw [TurnScript.transfer]
      exact sameAnswer m (correct v.hi v.lo pos n
        (buildCorrect v (truthful R N lag o life w s.book f) pos n rev))

theorem exact (m : Valid o life p) (pos : 0 < w) :
    solvesWith N lag o life w s (reader p N lag o w j s) ↔ within R N lag o life w s j :=
  ⟨sound,adequate m pos⟩

theorem sufficient (m : Valid o life p) (pos : 0 < w) :
    EventualTest.eventually R N lag o life w s ↔
      solvesWith N lag o life w s (reader p N lag o w (lag+2) s) := by
  rw [exact m pos,EventualTest.uniform m.hi m.lo m.both p.i.property p.l.property p.c.property pos]

variable {qs : List (Round edge x y)}

theorem optimum {p : Menu (· ∈ qs)} (m : Valid o life p) (pos : 0 < w) :
    TrialBudget.compute N lag o life w s qs = some j ↔
      solvesWith N lag o life w s (reader p N lag o w j s) ∧
        ∀ i, i < j → ¬ within (· ∈ qs) N lag o life w s i := by
  rw [exact m pos]
  exact (TrialBudget.minimum m.hi m.lo m.both p.i.property p.l.property p.c.property pos).2 j

#print axioms adequate
#print axioms exact
#print axioms sufficient
#print axioms optimum

end FeedbackBudget
