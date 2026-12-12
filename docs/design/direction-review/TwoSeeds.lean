import Dao.Core.LocalRegeneration

/-! The same cut at tick two separates two seeds with the same central reading. -/

namespace TwoSeeds

open Dao.Core.LocalRegeneration

def seed : Bool → State
  | true => sites [-5,0,2,6,10]
  | false => sites [-5,-1,3,5,10]

private def cutSite (cut2 : Bool) : Int := if cut2 then 2 else 3

def afterCut (x cut2 : Bool) : State :=
  remove [cutSite cut2] (evolve (seed x) 2)

/-- At every time after the cut, some site on the integer line is lit. -/
def persists (x cut2 : Bool) : Prop :=
  ∀ n : Nat, ∃ i : Int, evolve (afterCut x cut2) n i = true

private def second (x : Bool) : State :=
  if x then sites [2,3,6] else sites [-1,2,3]

private theorem secondExact (x : Bool) : Same (evolve (seed x) 2) (second x) := by
  let first := if x then sites [1,4,8] else sites [-3,1,4]
  have h : Same (step (seed x)) first := by
    cases x <;> refine checked rfl ?_ <;> intro n <;>
      match n with | 0 | _+1 => rfl
  have j : Same (step first) (second x) := by
    cases x <;> exact checked rfl (fun _ => rfl)
  exact h.step.trans j

private def orbit (x : Bool) : Bool → State
  | false => remove [cutSite x] (second x)
  | true => if x then sites [4,5] else sites [0,1]

private theorem matched (x : Bool) : persists x x := by
  have flip (b : Bool) : Same (step (orbit x b)) (orbit x (!b)) := by
    cases x <;> cases b <;> exact checked rfl (fun _ => rfl)
  intro n
  have h : Same (evolve (afterCut x x) n) (orbit x (phase n)) := by
    induction n with
    | zero => exact (secondExact x).remove [cutSite x]
    | succ n ih => exact ih.step.trans (flip (phase n))
  have lit : ∃ i, orbit x (phase n) i = true := by
    cases x <;> cases phase n
    · exact ⟨-1,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
  obtain ⟨i,hi⟩ := lit
  exact ⟨i,(h i).trans hi⟩

private theorem mismatched (x : Bool) : ¬ persists x (!x) := by
  let last := if x then sites [4] else sites [1]
  have h : Same (step (remove [cutSite (!x)] (second x))) last := by
    cases x <;> exact checked rfl (fun _ => rfl)
  have j : Same (step last) (sites []) := by
    cases x <;> exact checked rfl (fun _ => rfl)
  have dark : Same (evolve (afterCut x (!x)) 2) (sites []) :=
    (((secondExact x).remove [cutSite (!x)]).step.trans h).step.trans j
  intro alive
  obtain ⟨i,hi⟩ := alive 2
  exact Bool.noConfusion (hi.symm.trans (dark i))

theorem survivesIff (x cut2 : Bool) : persists x cut2 ↔ x = cut2 := by
  constructor
  · intro h
    cases x <;> cases cut2
    · rfl
    · exact False.elim (mismatched false h)
    · exact False.elim (mismatched true h)
    · rfl
  · intro h
    cases h
    exact matched x

#print axioms survivesIff

end TwoSeeds
