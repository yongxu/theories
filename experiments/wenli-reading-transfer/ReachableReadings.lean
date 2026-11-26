import TwoRoundResponse

/-!
# Closing observation relations on reachable histories

AI-written. From one start a public action can lead to either endpoint. The
middle state is absent from its outcomes. The same two instruments are used
throughout: the first merges the left endpoint with the middle, the second
merges the middle with the right endpoint. A report must distinguish the two
possible outcomes. Allowing a path through the absent state changes the answer
even if report requirements are imposed only at actually reachable endpoints.
-/

namespace Becoming.ReachableReadings

inductive State where
  | left | middle | right

def firstRead : State → Bool
  | .left | .middle => false
  | .right => true

def secondRead : State → Bool
  | .left => false
  | .middle | .right => true

def process : Generative.Process State Unit where
  step _ _ t := t = .left ∨ t = .right

abbrev H := TwoRoundResponse.History process (fun _ : Unit => State.left)
  (fun _ _ : Unit => True)

def alike (read : State → Bool) (h k : H) : Prop := read h.next = read k.next

def correct (a : Bool) (h : H) : Prop := firstRead h.next = a

/-- The two reports agree on every possible history, and either observer can
use exactly the same response to answer which endpoint was reached. -/
theorem common_report_on_histories :
    ∃ K, «共应» (alike firstRead) correct K ∧ «共应» (alike secondRead) correct K := by
  have agree (h : H) : firstRead h.next = secondRead h.next := by
    rcases h.step with left | right
    · rw [left]; rfl
    · rw [right]; rfl
  have common := «依读而应则共应» (fun h : H => firstRead h.next) correct id (fun _ => rfl)
  exact ⟨_, common, «共应之细» (E' := alike secondRead)
    (fun h k same => (agree h).trans (same.trans (agree k).symm)) common⟩

/-- Apply the two-round criterion to the actual first step. At each history a
single report is correct at every end of a path formed among the histories. -/
theorem paths_after_restriction :
    ∀ h : H, ∃ a : Bool, ∀ n (k : H),
      «迭» (fun s t => alike firstRead s t ∨ alike secondRead s t) n h k → correct a k := by
  have first : «共应» (fun _ _ : Unit => True)
      (fun a (_ : Unit) => TwoRoundResponse.guarded process (fun _ => True) a .left)
      (fun _ _ => True) :=
    ⟨fun _ _ _ => ⟨trivial, ⟨.left, Or.inl rfl⟩, fun _ _ => trivial⟩,
     fun _ => ⟨(), trivial⟩, fun _ _ _ _ _ => trivial⟩
  have criterion := TwoRoundResponse.fixed_response_iff_paths process (fun _ => True)
    (fun _ : Unit => State.left) (fun _ _ : Unit => True) (fun _ _ => True) (fun _ _ => True)
    (alike firstRead) (alike secondRead) correct
  exact (criterion.mp ⟨⟨first, first⟩, common_report_on_histories⟩).2.2.2

/-- With the path formed in the ambient state space, the proposed criterion
fails. Both the start and every endpoint inspected by the criterion are
histories of the same allowed first action. Only its interior may be spurious. -/
theorem paths_before_restriction_fail :
    ¬ (∀ h : H, ∃ a : Bool, ∀ n (k : H),
      «迭» (fun s t => firstRead s = firstRead t ∨ secondRead s = secondRead t)
        n h.next k.next → correct a k) := by
  let left : H := ⟨(), (), .left, trivial, Or.inl rfl⟩
  let right : H := ⟨(), (), .right, trivial, Or.inr rfl⟩
  intro all
  obtain ⟨a, held⟩ := all left
  have atLeft : false = a := held 0 left rfl
  have atRight : true = a := held 2 right ⟨.middle, Or.inl rfl, .right, Or.inr rfl, rfl⟩
  exact Bool.noConfusion (atLeft.trans atRight.symm)

end Becoming.ReachableReadings
