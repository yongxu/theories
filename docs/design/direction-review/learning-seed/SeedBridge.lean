import SeedPractice
import TwoReadings

/-!
Relate the executable constructions to the two existing semantic tests.
Each answer is observed through the family of equality questions.
-/
namespace Seed

open Dao.Core.Continuation (after)
open Dao.Core.Observation (ExactSummary)

variable {A S O : Type} (step : S → A → S) (out : S → O) (s : S)

def answer (x : List A) := out (x.foldl step s)
def asks (o : O) (t : S) := out t = o

theorem recordIff (x y : List A) :
    Same (answer step out s) x y ↔ TwoReadings.asRecord step (asks out) s x y := by
  constructor
  · rintro e ⟨u,o⟩
    have q := e u
    unfold answer at q
    rw [fold, fold] at q
    change out (u.foldl step (x.foldl step s)) = o ↔ out (u.foldl step (y.foldl step s)) = o
    exact ⟨fun h => q.symm.trans h, fun h => q.trans h⟩
  · intro h u
    unfold answer
    rw [fold, fold]
    exact (h (u, out (u.foldl step (y.foldl step s)))).mpr rfl

theorem ruleIff (x y : List A) :
    Reusable (answer step out s) x y ↔ TwoReadings.asRule step (asks out) s x y :=
  ⟨fun h p => (recordIff step out s _ _).mp (h p),
   fun h p => (recordIff step out s _ _).mpr (h p)⟩

variable [DecidableEq A] [DecidableEq O] {k : Nat} {b : Book A O}
  (abc : Alphabet A) (cap : Cap (answer step out s) (k+1))
  (fit : Fits k (answer step out s) b)

include cap fit

/-- No equivalence oracle or quotient operation is required by either name. -/
theorem bothReadings (x y : List A) :
    (b.name abc k x = b.name abc k y ↔ TwoReadings.asRecord step (asks out) s x y) ∧
    (b.compile abc k x = b.compile abc k y ↔ TwoReadings.asRule step (asks out) s x y) ∧
    (b.objection abc k x y = none ↔ TwoReadings.asRule step (asks out) s x y) :=
  ⟨(names abc cap fit).trans (recordIff step out s x y),
   (compileExact abc cap fit).trans (ruleIff step out s x y),
   (objectionExact abc cap fit).trans (ruleIff step out s x y)⟩

/-- Every exact summary on the carrier must distinguish these learned
names whenever the states in question are reachable from s. -/
theorem necessary {Q : Type} {q : S → Q} (correct : ExactSummary (after step (asks out)) q)
    (x y : List A) (e : q (x.foldl step s) = q (y.foldl step s)) :
    b.name abc k x = b.name abc k y :=
  (bothReadings step out s abc cap fit x y).1.mpr
    ((Dao.Core.Continuation.exactSummaryIffSame step (asks out) q).mp correct _ _ e)

end Seed
