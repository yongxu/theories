import HowLongCanItHelp
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! Only the positive goal z. In each example both candidate states
are generated from one pair. Three calls have the same answers on integers and modulo four.
What they allow next need not agree. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.FirstPair
open Composite Finset DihedralGroup
set_option maxRecDepth 4096

def start (m : ℕ) : State (DihedralGroup m) := {r 1,sr 1}
def four (m : ℕ) : State (DihedralGroup m) := {r 1,sr 1,r (-1),sr (-1)}
def threeCalls (m : ℕ) : Script (DihedralGroup m) :=
  [(r 1,sr 1),(r 1,sr 0),(sr 1,sr 0)]

theorem two : possibleWhile (start 0) (start 0) (sr 0) 2 := by
  have h := atAny (s := start 0) (z := sr 0) (n := 2) (by decide) (by decide) le_rfl
  exact Classical.byContradiction fun no => (by decide : ¬blockedBy (start 0) (start 0) (sr 0))
    (h.mp no).1

theorem sameEarlier :
    run (start 0) (threeCalls 0) = insert (sr 0) (four 0) ∧
    run (start 4) (threeCalls 4) = insert (sr 0) (four 4) ∧
    step (insert (sr 0) (four 0)) (r 1) (sr 1) = four 0 ∧
    step (insert (sr 0) (four 4)) (r 1) (sr 1) = four 4 ∧
    Live (start 0) (threeCalls 0) ∧ Live (start 4) (threeCalls 4) := by
  simp only [threeCalls,Live]
  decide

theorem three :
    ¬possibleWhile (four 0) (four 0) (sr 0) 2 ∧
      restores (four 0) (four 0) (sr 0) 3 := by
  have out : sr 0 ∉ four 0 := by decide
  have can : canMake (four 0) (sr 0) := by decide
  refine ⟨(atAny out can le_rfl).mpr ⟨by decide,atTwo⟩,?_⟩
  apply (mayRestore (Subset.refl _) out).mpr
  by_contra no
  have h := (atThree out).mp ((atAny out can (by decide : 2 ≤ 3)).mp no).2
  exact (by decide : ¬noOutside (four 0) (sr 0) (four 0)) h

theorem never {n : ℕ} (t : 2 ≤ n) :
    common (four 4) (sr 0) {sr 0} n ∧ ¬possibleWhile (four 4) (four 4) (sr 0) n := by
  have out : sr 0 ∉ four 4 := by decide
  have can : canMake (four 4) (sr 0) := by decide
  exact ⟨enoughForOne out can t,(atAny out can t).mpr
    ⟨by decide,neverNew (by decide) (by decide)⟩⟩

end JointDecision.Attempts.Futures.FirstPair
