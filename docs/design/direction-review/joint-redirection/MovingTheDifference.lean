import OnlyThree
import MakingRoom

/-! A lower bound with no preservation constraint and no limit
on the number of other differences at completion. A visible way
to make one item from B alone need not reduce the budget. -/
set_option autoImplicit false
namespace JointDecision.Hidden
open Composite Finset Attempts
universe u
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G}
    {P : Finset ℕ} {i j : ℕ} {L : Script G}

def coversBoth (d : Two G) (P : Finset ℕ) (i j : ℕ) (L : Script G) :=
  let target : State G := {partner d i,partner d j}
  target ⊆ run (leftWith d P i) L ∧ target ⊆ run (leftWith d P j) L

def enoughFixed (P : Finset ℕ) (i j n : ℕ) := 4 ≤ n ∨ (3 ≤ n ∧ gap P i j)

variable (fr : d.Free)
include fr

theorem selective (ne : i ≠ j)
    (useful : separates (leftWith d P i) (leftWith d P j) (partner d j)) : gap P i j := by
  obtain ⟨x,y,on,off,eq⟩ := useful
  apply exclusive fr ne on off (L := []) (by simp)
  rw [run,step,if_pos on,eq,Composite.flip,if_neg (missingPartner fr P ne)]
  rfl

theorem minimumFixed (ne : i ≠ j) (ok : coversBoth d P i j L) :
    enoughFixed P i j L.length := by
  by_cases more : 4 ≤ L.length
  · exact .inl more
  have left : partner d i ∈ leftWith d P i := mem_insert_self ..
  have right : partner d j ∈ leftWith d P j := mem_insert_self ..
  have agree (x : G) (a : x ≠ partner d i) (b : x ≠ partner d j) :
      x ∈ leftWith d P i ↔ x ∈ leftWith d P j := by simp [leftWith,a,b]
  have ab := (distinct fr).ne ne
  have one := missingPartner fr P ne.symm
  have two := missingPartner fr P ne
  refine .inr ⟨coveredPair _ _ ab left one two agree ok.1 ok.2,?_⟩
  rcases atThree ab one two right left agree ok.1 ok.2 (by omega) with h|h
  · exact selective fr ne h
  exact (selective fr ne.symm h).symm

end JointDecision.Hidden
