import EncounterRenewal

/-!
One main contact per visit. The first leaves its mark. Starting at visit
three, both the previous and the current reading refer to that same mark.
Only the last two columns of the handoff below are readings.
-/

namespace EncounterReference

open Dao.Core.LocalRegeneration EncounterTrace EncounterRenewal

/-- From a ready bank, one maintained visit leaves exactly the pointwise
state of one idle tick, on both lines. No assumption of equal phases. -/
theorem likeWaiting {first : Bool} {x : Bank} (ok : Ready first x)
    (visitor i : Bool) : Same (tick x (some visitor) i) (step (x i)) := by
  unfold tick
  split
  · obtain ⟨p,h⟩ := ok i
    have touched : Same (hit (x i)) (used (i == first) (!p)) := by
      apply (h.remove [1,2]).step.trans
      cases i == first
      · exact (strikes p).1
      · exact (strikes p).2.1
    have idle : Same (step (x i)) (base (i == first) (!p)) := by
      apply h.step.trans
      cases i == first
      · exact (cycles p).1
      · exact (cycles p).2.1
    exact (((oneWrite touched).2.2 _).mpr rfl).trans idle.symm
  · exact fun _ => rfl

variable (phaseAt : Bool → Bool) (past : List (Option Bool)) (wait : Nat)

/-- The previous visitor could have touched either source. Even an
inspection of both complete lines at handoff would give the same result. -/
theorem lostVisit (first i : Bool) :
    let x := past.foldl tick (start phaseAt first)
    Same (tick x (some false) i) (tick x (some true) i) :=
  (likeWaiting (ready phaseAt first past) false i).trans
    (likeWaiting (ready phaseAt first past) true i).symm

private def bit (b : Bool) := if b then '1' else '0'

/-- Source at foundation, previous visit, current visit, then the two
pre-write readings in time order. `past` excludes those last two visits. -/
private def row (first prev now : Bool) :=
  let untilNow := past ++ (some prev :: List.replicate wait none)
  [bit first, bit prev, bit now, bit (signal phaseAt first past prev),
    bit (signal phaseAt first untilNow now), '\n']

private def table (r : Bool → Bool → Bool → List Char) :=
  r false false false ++ r false false true ++ r false true false ++ r false true true ++
  r true false false ++ r true false true ++ r true true false ++ r true true true

/-- The exact bytes consumed by the Wen example, for arbitrary earlier
visits, phases and intervening waits. No observations of secret names. -/
theorem checkedRows : String.ofList (table (row phaseAt past wait)) =
    (include_str "encounter-reference/rows.txt") := by
  unfold table row
  simp only [recurrent]
  rfl

/-- The second visitor hits the other source and omits its outer write.
Both histories 010 and 011 now report light, then dark. -/
theorem skippedWrite :
    signal phaseAt false [] true = false ∧
    ∀ i : Bool, register (hit (move (start phaseAt false i) i)) = true := by
  refine ⟨recurrent phaseAt false [] true, ?_⟩
  intro i
  have both : Same (move (start phaseAt false i) i) (once (!(!phaseAt i))) := by
    cases i
    · exact (strikes (phaseAt false)).1.step.trans (cycles _).2.1
    · exact ((cycles (phaseAt true)).1.remove [1,2]).step.trans (strikes _).1
  have twiceHit := (both.remove [1,2]).step.trans (strikes _).2.1
  unfold hit register right
  rw [twiceHit 1, twiceHit 2]
  cases !(!(!phaseAt i)) <;> rfl

#print axioms likeWaiting
#print axioms lostVisit
#print axioms checkedRows
#print axioms skippedWrite

end EncounterReference
