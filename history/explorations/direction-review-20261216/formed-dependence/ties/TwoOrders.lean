import PastIncidences
import WhoWasIntroduced

/-! Two different orders of the previous successful contacts now
agree even on the remaining live links. No name for a future U
appears on either of the waiting edges. -/
namespace Composite.Ties
open Invitation
variable {H : Type*} [Group H] [DecidableEq H]

theorem keep_hits (s : Scene H) (l : Script H) (t : Scene H) :
    Follows s l t ↔ Follows s (hits s.here l) t := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨x,y⟩ := a
    rw [hits]
    split
    · rw [follows_cons,follows_cons,← matter (e := (x,y)),ih]
    next off =>
      have m : Visible s (x,y) := fun g => (off g).elim
      have a : act s (x,y) = s := if_neg off
      have q : sources s (x,y) = ∅ := if_neg off
      rw [follows_cons,a,and_iff_right m,and_iff_right q,ih]

end Composite.Ties

namespace Composite.Possibility.Four.Echo.Linked
open Composite.Ties

def formed (d : Bool) : Site :=
  ⟨{U,X,K,T,V,traceItem d},{recordAt d,(V,K),(U,K)},{(T,V)},∅,∅⟩
def both (d : Bool) : Site :=
  ⟨{U,X,K,T,V,traceItem d,J},{recordAt d,(X,K),(V,K),(U,K)},{(T,V)},∅,∅⟩
def moved (d : Bool) : Site :=
  ⟨{U,X,K,T,traceItem d},{(U,K)},{useAt d},∅,{(traceItem d,false,T)}⟩
def waiting (d : Bool) : Site :=
  ⟨{U,X,K,T,traceItem d,J},{(U,K),(X,K)},{useAt d},∅,{(traceItem d,false,T)}⟩
def linked (d : Bool) : Site :=
  ⟨{U,K,T,traceItem d,J},∅,{(U,K)},{firstPair d},{(J,true,K),(traceItem d,false,T)}⟩
def absent (d : Bool) : Site :=
  ⟨{K,T,traceItem d,J},∅,∅,{firstPair d},{(J,true,K),(traceItem d,false,T)}⟩

local macro "small" : tactic => `(tactic|
  (simp only [Ties.Follows,VisiblePath,Cold,scene_eq] <;> decide))

theorem formation (d : Bool) : Ties.Follows prepared [recordAt d] (formed d) := by cases d <;> small

theorem both_orders (d : Bool) :
    Ties.Follows (formed d) [(X,K),useAt d] (waiting d) ∧
    Ties.Follows (formed d) [useAt d,(X,K)] (waiting d) := by
  have a : Ties.Follows (formed d) [(X,K)] (both d) := by cases d <;> small
  have b : Ties.Follows (both d) [useAt d] (waiting d) := by cases d <;> small
  have c : Ties.Follows (formed d) [useAt d] (moved d) := by cases d <;> small
  have f : Ties.Follows (moved d) [(X,K)] (waiting d) := by cases d <;> small
  exact ⟨a.more b,c.more f⟩

theorem where_they_meet (d : Bool) :
    joins (waiting d) (U,K) = {((X,K),useAt d)} ∧
    Ties.Follows (waiting d) [(U,K)] (linked d) := by
  constructor
  · cases d <;> decide
  · cases d <;> small

theorem first_chance (d : Bool) :
    Quiet prepared ∧ Quiet (formed d) ∧ Quiet (both d) ∧ Quiet (moved d) ∧
    Quiet (waiting d) ∧ options (linked d) = {firstPair d} ∧
    remove (linked d) U = absent d ∧ options (absent d) = {firstPair d} := by
  cases d <;> simp only [Quiet,scene_eq] <;> decide

theorem same_links (d : Bool) :
    Ties.Follows root (past ++ recordAt d :: withdrawal) (linked d) ∧
    Ties.Follows root (past ++ reversedOrder d) (linked d) := by
  obtain ⟨a,b⟩ := both_orders d
  have f := (where_they_meet d).2
  constructor
  · apply from_sensing.more
    rw [keep_hits]
    have h : Invitation.hits prepared.here (recordAt d :: withdrawal) = withTrace d := by
      cases d <;> decide
    rw [h]
    exact ((formation d).more a).more f
  · exact from_sensing.more (((formation d).more b).more f)

theorem still_local (d : Bool) :
    throughLinks root (past ++ recordAt d :: withdrawal) = linked d ∧
    throughLinks root (past ++ reversedOrder d) = linked d ∧
    Sound (linked d) ∧ Sound (absent d) := by
  obtain ⟨a,b⟩ := same_links d
  have k : Sound (linked d) := a.2 ▸ live_path (empty_links old) _
  have t : remove (linked d) U = absent d := (first_chance d).2.2.2.2.2.2.1
  exact ⟨a.implemented (empty_links _),b.implemented (empty_links _),k,t ▸ erase_live k U⟩

end Composite.Possibility.Four.Echo.Linked
