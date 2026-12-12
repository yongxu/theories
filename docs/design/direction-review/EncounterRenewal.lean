import EncounterTrace
import Dao.Core.Continuation

/-!
# What the line remembers, and how to keep asking

Without writes: arbitrary finite words of waits and hits, asking only whether
the right half of the central window is dark. With maintenance: a hit, a
central reading, then one local addition before another step is taken.
The choice of what to keep, the controller and its supply are external.
-/

namespace EncounterRenewal

open Dao.Core.LocalRegeneration EncounterTrace

inductive Level where
  | new | marked | spent

def line : Level → Bool → State
  | .new => fresh
  | .marked => once
  | .spent => twice

def bump : Level → Level
  | .new => .marked
  | .marked => .spent
  | .spent => .spent

def move (s : State) (strike : Bool) := if strike then hit s else step s
def update (k : Level) (strike : Bool) := if strike then bump k else k
def ask (_ : Unit) (s : State) := register s = true

private theorem moves {k : Level} {p : Bool} {s : State} (h : Same s (line k p))
    (a : Bool) : Same (move s a) (line (update k a) (!p)) := by
  cases a
  · apply h.step.trans
    cases k
    · exact (cycles p).1
    · exact (cycles p).2.1
    · exact (cycles p).2.2
  · apply (h.remove [1,2]).step.trans
    cases k
    · exact (strikes p).1
    · exact (strikes p).2.1
    · exact (strikes p).2.2

def isSpent : Level → Bool
  | .spent => true
  | .new => false
  | .marked => false

private theorem reads {k : Level} {p : Bool} {s : State} (h : Same s (line k p)) :
    register s = isSpent k := by
  unfold register right
  rw [h 1, h 2]
  cases k <;> cases p <;> exact Eq.refl _

theorem count {s : State} {k : Level} {p : Bool} (h : Same s (line k p)) (w : List Bool) :
    register (w.foldl move s) = isSpent (w.foldl update k) := by
  induction w generalizing s k p with
  | nil => exact reads h
  | cons a w ih => exact ih (moves h a)

/-- No further distinction can improve any answer. Empty and one-hit words suffice. -/
theorem threeClasses {s t : State} {k j : Level} {p q : Bool}
    (hs : Same s (line k p)) (ht : Same t (line j q)) :
    Dao.Core.Continuation.Same move ask s t ↔ k = j := by
  constructor
  · intro h
    have check (w : List Bool) :
        isSpent (w.foldl update k) = true ↔ isSpent (w.foldl update j) = true := by
      rw [← count hs, ← count ht]
      exact h (w, ())
    have a := check []
    have b := check [true]
    cases k <;> cases j <;> first
      | rfl
      | exact False.elim (Bool.noConfusion (a.mp rfl))
      | exact False.elim (Bool.noConfusion (a.mpr rfl))
      | exact False.elim (Bool.noConfusion (b.mp rfl))
      | exact False.elim (Bool.noConfusion (b.mpr rfl))
  · rintro rfl ⟨w,_⟩
    change register (w.foldl move s) = true ↔ register (w.foldl move t) = true
    rw [count hs, count ht]

/-- The controller receives no phase, source name or encounter history.
Cell 0 supplies the phase. A dark right half calls for the missing central
light. Otherwise restore the outer light. -/
def address (s : State) : Int :=
  if register s then (if s 0 then 1 else 2) else (if s 0 then 4 else 3)

def addAt (s : State) (i : Int) : State := fun x => s x || decide (x = i)
def renew (s : State) : State := addAt s (address s)

def base (marked : Bool) := if marked then once else fresh
def used (marked : Bool) := if marked then twice else once

private theorem patch (m p : Bool) : Same (renew (used m p)) (base m p) := by
  intro i
  cases m <;> cases p <;> cases i with
  | negSucc n => match n with | 0 | 1 | 2 | _+3 => rfl
  | ofNat n => match n with | 0 | 1 | 2 | 3 | 4 | _+5 => rfl

/-- At this exact deadline even the *location* of a single write is forced. -/
theorem oneWrite {s : State} {m p : Bool} (h : Same s (used m p)) :
    register s = m ∧ s (address s) = false ∧
    ∀ i, Same (addAt s i) (base m p) ↔ i = address s := by
  have r : register s = m := by
    unfold register right
    rw [h 1,h 2]
    cases m <;> cases p <;> rfl
  have a : address s = address (used m p) := by
    unfold address register right
    rw [h 1,h 2,h 0]
  have off : s (address s) = false := by
    rw [a,h]
    cases m <;> cases p <;> rfl
  refine ⟨r,off,fun i => ⟨?_,?_⟩⟩
  · intro eq
    have lit : base m p (address s) = true := by
      rw [a]
      cases m <;> cases p <;> rfl
    have need := (eq (address s)).trans lit
    unfold addAt at need
    rw [off] at need
    exact (of_decide_eq_true (show decide (address s = i) = true from need)).symm
  · rintro rfl x
    apply Eq.trans _ (patch m p x)
    unfold renew addAt
    rw [h x,a]

/-- Only two central tests, with no demand on invisible sites: restore the
ordinary window now and the prescribed window after one more strike.
These tests force the same single write as exact whole-line renewal. -/
def Service (m p : Bool) (t : State) : Prop :=
  central t = central (fresh p) ∧ central (hit t) = central (used m (!p))

private theorem needed (m p : Bool) (t : State) (ok : Service m p t) :
    t (address (used m p)) = true := by
  cases m
  · have k := flank p t ok.1 (ok.2.trans (by cases p <;> rfl))
    cases p <;> exact k
  · have last := (Prod.mk.inj (Prod.mk.inj ok.1).2).2
    cases p
    · exact (Prod.mk.inj last).2
    · exact (Prod.mk.inj last).1

theorem serviceIff {s : State} {m p : Bool} (h : Same s (used m p)) :
    ¬ Service m p s ∧ ∀ i, Service m p (addAt s i) ↔ i = address s := by
  have a : address s = address (used m p) := by
    unfold address register right
    rw [h 1,h 2,h 0]
  have off := (oneWrite h).2.1
  rw [a] at off
  refine ⟨fun ok => Bool.noConfusion (off.symm.trans (needed m p s ok)),fun i => ⟨?_,?_⟩⟩
  · intro ok
    have lit := needed m p _ ok
    unfold addAt at lit
    rw [off] at lit
    rw [a]
    exact (of_decide_eq_true (show decide (address (used m p) = i) = true from lit)).symm
  · intro eq
    have exactLine := ((oneWrite h).2.2 i).mpr eq
    refine ⟨exactLine.central.trans (by cases m <;> cases p <;> rfl),?_⟩
    apply ((exactLine.remove [1,2]).step.central).trans
    cases m
    · exact (strikes p).1.central
    · exact (strikes p).2.1.central

/-- Starting with a marked source, doing nothing can preserve recognizability
on that source alone. It does not restore its original central service. -/
theorem stillMarked (p : Bool) (w : List Bool) :
    register (w.foldl move (twice p)) = true := by
  have endAt (v : List Bool) : v.foldl update .spent = .spent := by
    induction v with
    | nil => rfl
    | cons a v ih => cases a <;> exact ih
  rw [count (k := .spent) (p := p) (s := twice p) (fun _ => rfl), endAt]
  rfl

/-- The state immediately after the founding encounter is identical to
a later first hit on the other, still fresh line at the same phase.
Even the *whole* contacted line cannot tell the controller whether to
leave a mark or to restore the virgin state. -/
theorem founderNeedsContext (p : Bool) (localRule : State → State) :
    ¬ (Same (localRule (hit (fresh p))) (once (!p)) ∧
       Service false (!p) (localRule (hit (fresh p)))) := by
  rintro ⟨same,ok⟩
  exact (serviceIff (m := false) (p := !p) same).1 ok

private theorem usedAfter {x : State} {m p : Bool} (h : Same x (base m p)) :
    Same (hit x) (used m (!p)) := by
  apply (h.remove [1,2]).step.trans
  cases m
  · exact (strikes p).1
  · exact (strikes p).2.1

/-- The physical routing is given. A controller on the contacted line alone
reads, then writes there. Both lines advance even when neither is touched. -/
abbrev Bank := Bool → State
def start (phaseAt : Bool → Bool) (first : Bool) : Bank :=
  fun i => before (phaseAt i) (i == first) 0

def tick (x : Bank) (event : Option Bool) : Bank := fun i =>
  if event == some i then renew (hit (x i)) else step (x i)

def Ready (first : Bool) (x : Bank) : Prop :=
  ∀ i, ∃ p, Same (x i) (base (i == first) p)

theorem ready (phaseAt : Bool → Bool) (first : Bool) (w : List (Option Bool)) :
    Ready first (w.foldl tick (start phaseAt first)) := by
  have init : Ready first (start phaseAt first) :=
    fun i => ⟨_, beforeEq (phaseAt i) (i == first) 0⟩
  suffices ∀ x, Ready first x → Ready first (w.foldl tick x) from this _ init
  induction w with
  | nil => exact fun _ h => h
  | cons a w ih =>
    intro x ok
    apply ih
    intro i
    obtain ⟨p,h⟩ := ok i
    refine ⟨!p, ?_⟩
    change Same (if a == some i then renew (hit (x i)) else step (x i)) _
    split
    · exact ((oneWrite (usedAfter h)).2.2 _).mpr rfl
    · apply h.step.trans
      cases i == first
      · exact (cycles p).1
      · exact (cycles p).2.1

def signal (phaseAt : Bool → Bool) (first : Bool) (w : List (Option Bool)) (i : Bool) :=
  register (hit ((w.foldl tick (start phaseAt first)) i))

/-- Every later visitor, even after any finite history of other visits, can
calibrate one local port against the *first* contact. -/
theorem recurrent (phaseAt : Bool → Bool) (first : Bool) (w : List (Option Bool)) (i : Bool) :
    signal phaseAt first w i = (i == first) := by
  obtain ⟨p,h⟩ := ready phaseAt first w i
  exact (oneWrite (usedAfter h)).1

#print axioms founderNeedsContext
#print axioms serviceIff
#print axioms stillMarked
#print axioms count
#print axioms threeClasses
#print axioms oneWrite
#print axioms ready
#print axioms recurrent

end EncounterRenewal
