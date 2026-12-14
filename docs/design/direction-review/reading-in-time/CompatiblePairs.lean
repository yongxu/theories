import MissingEvidence
import LastCall

/-! When several actions can work, separating each conflicting pair
does not suffice. Use the original integer-history task, not a table
of synthetic preferences. -/
set_option autoImplicit false
namespace InTime.Missing
open JointDecision.Attempts Composite Finset
variable {G : Type*} [Group G] [DecidableEq G] {d : Two G}

theorem twoAtOnce (fr : d.Free) (i j : Fin 3) :
    ∃ plan, reacts d powers 2 (history i) plan ∧ reacts d powers 2 (history j) plan := by
  have small : ({i,j} : Finset (Fin 3)).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  obtain ⟨plan, ok⟩ := implement fr 2 _ small
  exact ⟨plan, (winIff ..).mp (by rw [ok]; simp), (winIff ..).mp (by rw [ok]; simp)⟩

/-- Even erasing just the single site where all three histories could
be distinguished leaves no action common to the whole class. -/
theorem allThree (fr : d.Free) :
    ¬ possible (fun i : Fin 3 => fun _ : Unit => i) (fun _ => True)
      (fun i plan => reacts d powers 2 (history i) plan) := by
  letI : Nonempty (Plan G) := ⟨fixed []⟩
  intro can
  obtain ⟨plan, all⟩ := (commonAction ..).mp can 0 (fun _ => True) trivial
  have eq : wins d 2 plan = univ := eq_univ_of_forall fun i =>
    (winIff ..).mpr (all i (fun _ no => (no trivial).elim))
  have bound := capacity fr 2 plan
  rw [eq, card_univ, Fintype.card_fin] at bound
  contradiction

end InTime.Missing
