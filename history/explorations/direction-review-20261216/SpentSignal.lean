import TwoPassages

/-!
# A depleted signal still carries a phase

The old question is whether the right part of the window is dark
after a word of waits and contacts. Its exact quotient discards phase.
The physical dynamics has a stronger property. Even arbitrarily many
additions and arbitrary erasures strictly to the right of zero cannot
reset a depleted line to the *other* phase of any of the three orbits.
-/

namespace SpentSignal

open Dao.Core.LocalRegeneration EncounterTrace EncounterRenewal WorkReserve TwoPassages

/-- Arbitrary time-varying controls before the update. The support on
nonpositive sites may grow, and no light there may be removed. -/
def Preserves (a : State → State) :=
  ∀ s i, i ≤ 0 → s i = true → a s i = true

def Safe : List (State → State) → Prop
  | [] => True
  | a :: rest => Preserves a ∧ Safe rest

def drive (s : State) (as : List (State → State)) :=
  as.foldl (fun t a => step (a t)) s

theorem protectedPair {s : State} {p : Bool} (h : Below (twice p) s)
    (as : List (State → State)) (ok : Safe as) :
    Below (twice (advance p as.length)) (drive s as) := by
  induction as generalizing p s with
  | nil => exact h
  | cons a as ih =>
    have safe : Below (twice p) (a s) := by
      intro i lit
      apply ok.1 s i _ (h i lit)
      cases i with
      | negSucc n => exact of_decide_eq_true rfl
      | ofNat n =>
        cases n with
        | zero => exact of_decide_eq_true rfl
        | succ n => cases p <;> exact False.elim (Bool.noConfusion lit)
    have next : Below (twice (!p)) (step (a s)) := by
      intro i lit
      exact belowStep safe i (((cycles p).2.2 i).trans lit)
    have neg (n : Nat) : advance (!p) n = !(advance p n) := by
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg Bool.not ih
    change Below (twice (!(advance p as.length))) _
    rw [← neg]
    exact ih next ok.2

/-- Even just asking for the central window of an orbit fixes the phase. -/
theorem forced {s : State} {p : Bool} (h : Below (twice p) s)
    (as : List (State → State)) (ok : Safe as)
    {k : Level} {q : Bool} (made : central (drive s as) = central (line k q)) :
    q = advance p as.length := by
  have z := protectedPair h as ok
  have l : twice (advance p as.length) (-1) = true → line k q (-1) = true :=
    fun t => (Prod.mk.inj made).1.symm.trans (z _ t)
  have r : twice (advance p as.length) 0 = true → line k q 0 = true :=
    fun t => (Prod.mk.inj (Prod.mk.inj made).2).1.symm.trans (z _ t)
  revert l r
  cases k <;> cases q <;> cases advance p as.length <;> decide

/-- The new reader agrees with the original on the first two pulses.
Only an exhausted line calls the alternative decoder. -/
def read (f : Bool → Bool) (s : State) := if register s then f (s 0) else s 1
def cue (f : Bool → Bool) (p : Bool) : Cue := fun t => read f (struck p t)

theorem spent (p : Bool) (n : Nat) :
    Same (struck p (n+2)) (twice (advance p n)) := by
  induction n with
  | zero =>
    have h := ((strikes p).1.remove _).step.trans (strikes _).2.1
    cases p <;> exact h
  | succ n ih => exact (ih.remove _).step.trans (strikes _).2.2

theorem ordinary (f : Bool → Bool) (p : Bool) :
    cue f p 0 = p ∧ cue f p 1 = !p ∧ ∀ n, cue f p (n+2) = f (advance p n) := by
  refine ⟨by cases p <;> rfl,by cases p <;> rfl,?_⟩
  intro n
  unfold cue read register right
  rw [spent p n 0,spent p n 1,spent p n 2]
  cases advance p n <;> rfl

theorem indistinguishable (p q : Bool) (n m : Nat) :
    Dao.Core.Continuation.Same move ask (struck p (n+2)) (struck q (m+2)) :=
  (threeClasses (k := .spent) (j := .spent) (spent p n) (spent q m)).mpr rfl

#print axioms protectedPair
#print axioms forced
#print axioms spent
#print axioms ordinary
#print axioms indistinguishable

end SpentSignal
