import WhenKLeaves

/-! A challenge from independent review. Two additional real contacts
are enough for the single bit to miss a loss. One more encounter makes
it indicate the wrong loss. Neither intervention writes a fake edge. -/
namespace Composite.Possibility.Four.Echo.Linked
open Composite.Ties

def crowded (d : Bool) : Site := {linked d with cuts := {(U,K),(T,K)}}
def shifted (d : Bool) : Site :=
  {linked d with here := insert X (linked d).here, cuts := {(T,K)}, parents := {(U,K)}}

theorem two_more (d : Bool) :
    Ties.Follows (linked d) [(T,K),(T,K)] (crowded d) ∧
    Ties.Follows (crowded d) [(U,K)] (shifted d) := by
  have a : Ties.Follows (linked d) [(T,K)] (Ties.act (linked d) (T,K)) := by
    cases d <;> simp only [Ties.Follows,VisiblePath,Cold] <;> decide
  have b : Ties.Follows (Ties.act (linked d) (T,K)) [(T,K)] (crowded d) := by
    cases d <;> simp only [Ties.Follows,VisiblePath,Cold,scene_eq] <;> decide
  exact ⟨a.more b,by cases d <;> simp only [Ties.Follows,VisiblePath,Cold,scene_eq] <;> decide⟩

theorem reachable_errors (d : Bool) :
    Ties.Follows root (past ++ (recordAt d :: withdrawal) ++ [(T,K),(T,K)]) (crowded d) ∧
    Ties.Follows root (past ++ reversedOrder d ++ [(T,K),(T,K)] ++ [(U,K)]) (shifted d) :=
  ⟨(same_links d).1.more (two_more d).1,((same_links d).2.more (two_more d).1).more (two_more d).2⟩

/-- Both worlds have the same matter, and deleting U in either leaves
a physical opportunity for its return. The two clearances differ. -/
theorem masked (d : Bool) :
    (linked d).here = (crowded d).here ∧
    released (linked d) U = {firstPair d} ∧ released (crowded d) U = ∅ ∧
    options (remove (crowded d) U) = {firstPair d} ∧
    U ∈ (Ties.act (remove (crowded d) U) (firstPair d)).here := by
  cases d <;> decide

theorem false_alarm (d : Bool) :
    notices (shifted d) T = {(J,true,K)} ∧
    released (shifted d) T = {firstPair d} ∧
    U ∈ (remove (shifted d) T).here ∧
    U ∉ (Ties.act (remove (shifted d) T) (firstPair d)).here := by
  cases d <;> decide

end Composite.Possibility.Four.Echo.Linked
