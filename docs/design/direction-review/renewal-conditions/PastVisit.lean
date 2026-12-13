import Pause
import EncounterTrace

/-!
# The old encounter on the very same supply line

Two ticks before handoff there is just one initial line. The first
contact may happen here or elsewhere. The second happens here in
both cases. Reuse the original two-site register, translated by nine.
-/
namespace ReturnFuel.Rebuild.Fault.Front

open Dao.Core.LocalRegeneration
open FixedContact (small)
open EncounterTrace (fresh once twice afterSecond)

def register (s : State) (i : Int) : Bool := !(s i || s (i+1))

def origin := sites [-11,-8,-7,-4,-3,0,7,8,11,12]

def firstVisit (here : Bool) := step (if here then remove [10,11] origin else origin)
def handLine (here : Bool) := step (remove [10,11] (firstVisit here))

def remains (here phase : Bool) : List Int :=
  if phase then (if here then [6,9] else [6,9,10])
  else (if here then [7,8] else [7,8,11])

def withVisit (left : List Int) (here phase : Bool) : State :=
  sites (left ++ remains here phase)

def paired (here phase : Bool) : State :=
  withVisit (if phase then [-10,-9,-6,-5,-2,-1] else [-11,-8,-7,-4,-3,0]) here phase

private def beforeSecond (here : Bool) :=
  sites ([-10,-9,-6,-5,-2,-1] ++ if here then [6,9,10] else [6,9,10,13])

theorem prepare (here : Bool) : handLine here = paired here false := by
  have f : firstVisit here = beforeSecond here := by
    apply funext
    cases here <;> refine checked rfl ?_ <;> intro n <;>
      match n with | 0 | 1 | 2 | 3 | _+4 => rfl
  unfold handLine
  rw [f]
  apply funext
  cases here <;> refine checked rfl ?_ <;> intro n <;>
    match n with | 0 | 1 | 2 | 3 | _+4 => rfl

/-- Before either contact the right subsystem is the fresh line.
After both, the right summand is exactly the old encounter result. -/
theorem fromEncounter (here : Bool) (i : Int) :
    origin i = (small false true i || fresh false (i-9)) ∧
    handLine here i = (small false true i || afterSecond false here 0 0 (i-9)) := by
  have old : Same (afterSecond false here 0 0) (if here then twice false else once false) := by
    have s := EncounterTrace.beforeEq false here 0
    apply ((s.remove [1,2]).step).trans
    cases here
    · exact (EncounterTrace.strikes true).1
    · exact (EncounterTrace.strikes true).2.1
  rw [prepare,old]
  cases here <;> constructor <;> apply Bool.eq_iff_iff.mpr <;>
    simp [origin,small,fresh,paired,withVisit,remains,once,twice,sites] <;>
    omega

theorem oldAnswer (here : Bool) : register (handLine here) 10 = here := by
  have h := EncounterTrace.response false here 0 0
  rw [register,(fromEncounter here 10).2,(fromEncounter here (10+1)).2]
  exact h

#print axioms prepare
#print axioms fromEncounter
#print axioms oldAnswer

end ReturnFuel.Rebuild.Fault.Front
