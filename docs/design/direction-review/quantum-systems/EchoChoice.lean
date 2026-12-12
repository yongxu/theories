import Echo
import EncounterChoice

/-!
The two physical sources have stable settings separated by half a turn.
Only the local port names and the actual final reading enter the reply.
-/

namespace EchoChoice

open Echo Echo.Port EncounterChoice Dao.Core.Observation

def output (offset : Port) (h : Scene) :=
  turn (later offset h.last) (mirror (turn (later offset h.first) east))

def estimate (offset : Port) (h : Scene) := decide (output offset h = west)

def inferred (h : Scene) (different : Bool) : Bool :=
  summarize ⟨(logbook h).1, (logbook h).2.2.2, !different⟩

/-- For any guess, including mistakes, covering every single-source loss
is equivalent to getting this one bit right. -/
theorem coveredIff (h : Scene) (x different : Bool) :
    covered h x (reply (inferred h different) x) ↔ different = (h.first ^^ h.last) := by
  refine (choiceIff _ _ _).trans ?_
  cases h with
  | mk a _ _ c first last =>
    change reply (summarize ⟨port a first, port c last, !different⟩) x =
      reply (a ^^ c) x ↔ different = (first ^^ last)
    cases a <;> cases c <;> cases first <;> cases last <;>
      cases x <;> cases different <;> decide

theorem compares (offset : Port) (h : Scene) :
    estimate offset h = (h.first ^^ h.last) := by
  have eq : later offset h.last = later (later offset h.first) (h.first ^^ h.last) := by
    cases h with
    | mk _ _ _ _ first last => cases offset <;> cases first <;> cases last <;> rfl
  unfold estimate output
  rw [eq]
  change decide (finish (later offset h.first) (h.first ^^ h.last) mirror = west) = _
  rw [Echo.echo]
  cases h.first ^^ h.last <;> rfl

theorem supplies (offset : Port) (h : Scene) (x : Bool) :
    covered h x (reply (inferred h (estimate offset h)) x) :=
  (coveredIff h x _).mpr (compares offset h)

/-- Tie the new means of acquiring evidence to the old theorem about
the meaning of a summary, without identifying the two physical histories. -/
theorem sameMessage (offset : Port) (phaseAt : Bool → Bool) (past : List (Option Bool))
    (h : Scene) :
    inferred h (estimate offset h) = message phaseAt past h := by
  rw [compares, readRelation]
  cases h with
  | mk a _ _ c first last =>
    cases a <;> cases c <;> cases first <;> cases last <;> rfl

theorem exact (offset : Port) :
    ExactSummary question (fun h => inferred h (estimate offset h)) := by
  apply (summaryIff (fun _ => false) [] _).mpr
  intro h k e
  exact (sameMessage offset _ [] h).symm.trans (e.trans (sameMessage offset _ [] k))

#print axioms coveredIff
#print axioms compares
#print axioms supplies
#print axioms sameMessage
#print axioms exact

end EchoChoice
