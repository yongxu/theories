import IfTheSecondWaits
import ChangingTheRadius

/-! The same minimum radii survive arbitrary delays. The obstructed product cannot be changed by any of the earlier calls. -/
set_option autoImplicit false
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset Composite.Ties.Returns
set_option maxRecDepth 4096

namespace Second

def remote (u : Bool) := if u then W else X

theorem whetherTheyWait (u : Bool) (n : ℕ) :
    (canFinish (leftAfter u) n ↔ 3 ≤ n) ∧
    (canFinish (retained u) n ↔ 2 ≤ n) ∧
    (canFinish (selectiveAt u) n ↔ (if u then 2 else 3) ≤ n) := by
  obtain ⟨a,ax⟩ := can_be_delayed u
  obtain ⟨b,bx⟩ := kept u
  obtain ⟨c,cx⟩ := waiting u
  have live : Sound (leftAfter u) ∧ Sound (retained u) ∧ Sound (selectiveAt u) := by
    cases u <;> simp only [Sound,Has] <;> decide
  refine ⟨ifPostponed (n := 2) (x := remote u) a live.1 ?_ ?_ ?_,
    ifPostponed (n := 1) (x := remote u) b live.2.1 ?_ ?_ ?_,?_⟩
  · rw [ax]; exact (whyTheThirdLayer u).1
  · cases u <;> decide
  · rw [ax]; exact (earlierRadius u _).mpr le_rfl
  · rw [bx]; cases u <;> decide
  · cases u <;> decide
  · rw [bx]; exact (sharedRadius _).mpr le_rfl
  rw [show (if u then 2 else 3 : ℕ) = (if u then 1 else 2) + 1 by cases u <;> decide]
  refine ifPostponed (x := remote u) c live.2.2 ?_ ?_ ?_
  · rw [cx]; cases u <;> decide
  · cases u <;> decide
  · rw [cx]; exact (selectionRadius u _).mpr (by cases u <;> decide)

theorem canSeeThemTogether (u : Bool) :
    (Visible twoOpen (firstAction u) ∧ Visible (selectiveAt u) (secondAction u)) ∧
    Ties.Local (selected u) (onceMore u) ∧ VisiblePath (selected u) (onceMore u) ∧
    ({C,Y,V} : State G) ⊆ (sceneAfter (selected u) (onceMore u)).here := by
  have chk : Returns.checked (selected u) 1 (onceMore u) = true := by cases u <;> decide
  obtain ⟨h,v⟩ := checkedIff.mp chk
  exact ⟨by cases u <;> decide,h,(directOnly h).mp v,by cases u <;> decide⟩

end Second

end Composite.Possibility.Four.Echo.Linked.Crossing
