import TheWrongLoss
import ActOnTheReport

/-! The same behavior under either order of the old encounters,
and under extra simultaneous old cut records. The assertions about
the whole run require no further external changes during it. -/
namespace Composite.Ties
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
  {t : Later H} {p : H}

/-- If an action has one working delivery route, other old records
cannot mask this immediate signal or send it on a different loss. -/
theorem on_this_loss (c : s.calls = {e}) (a : t ∈ routes s p)
    (h : touches t.1 e) (m : ¬touches p e) (w : child e = p) (q : H) :
    selective s q = if q = p then {e} else ∅ := by
  ext f
  rw [pass_exact,arrival]
  simp only [remove,mem_filter,c,mem_singleton]
  split
  next eq =>
    subst q
    rw [mem_singleton]
    constructor
    · exact fun k => k.1.1.1
    · rintro rfl
      exact ⟨⟨⟨rfl,m⟩,t,a,h⟩,w⟩
  next n =>
    rw [iff_false_intro (notMem_empty _),iff_false]
    rintro ⟨⟨⟨rfl,_⟩,_⟩,u⟩
    exact n (u.symm.trans w)

end Composite.Ties

namespace Composite.Possibility.Four.Echo.Linked
open Composite.Ties Finset

theorem any_extra (d : Bool) (c : Marks G) (k : (U,K) ∈ c) (p : G) :
    selective (extra (linked d) c) p = if p = U then {firstPair d} else ∅ := by
  refine on_this_loss (t := (J,true,K)) rfl ?_ ?_ ?_ (new_pair d).1 _
  · apply mem_filter.mpr
    exact ⟨mem_insert_self ..,by decide,by decide,k,by decide⟩
  · cases d <;> decide
  · cases d <;> decide

def leftAfter (c : Marks G) := c.filter fun e => ¬touches U e

theorem ready_once (d : Bool) (c : Marks G) (k : (U,K) ∈ c) :
    let s := extra (linked d) c
    onLoss s ∅ U = (remove s U).calls ∧
    remove s U = extra (absent d) (leftAfter c) := by
  have g : remove (extra (linked d) c) U = extra (absent d) (leftAfter c) := by
    have e := (first_chance d).2.2.2.2.2.2.1
    rw [← e]
    rfl
  refine ⟨?_,g⟩
  dsimp only
  rw [onLoss,any_extra d c k,if_pos rfl,filter_empty,empty_union,g]
  rfl

theorem when_issued (d : Bool) (c : Marks G) (k : (U,K) ∈ c) :
    let s := extra (linked d) c
    let r := remove s U
    let b := onLoss s ∅ U
    (∃ l, Over r b l) ∧
    (∀ l, Fires r b l → l.length ≤ 3) ∧
    ∀ l, Over r b l → l.length = 3 ∧
      sceneAfter r l = extra (result d) (leftover d (leftAfter c)) ∧
      allBack (run r.here l) := by
  dsimp only
  obtain ⟨f,g⟩ := ready_once d c k
  rw [f,g]
  have a := many_cuts d (leftAfter c)
  refine ⟨?_,fun l u => (a.2 l ((internal_iff ..).mp u)).1,?_⟩
  · obtain ⟨l,h⟩ := a.1
    exact ⟨l,(over_iff rfl _).mpr h⟩
  intro l u
  obtain ⟨n,y⟩ := a.result ((over_iff rfl _).mp u)
  refine ⟨n,y,?_⟩
  rw [← Ties.same_matter,y]
  obtain ⟨_,_,_,_,_,_,r,t,_⟩ :=
    back_from_support (traceItem d) (by cases d <;> decide)
  rw [r] at t
  exact t

theorem worked_around (d : Bool) :
    selective (crowded d) U = {firstPair d} ∧
    selective (shifted d) T = ∅ ∧ selective (shifted d) U = ∅ ∧
    marksAfter root ∅ (past ++ recordAt d :: withdrawal) = ∅ ∧
    marksAfter root ∅ (past ++ reversedOrder d) = ∅ ∧
    marksAfter root ∅ (past ++ (recordAt d :: withdrawal) ++ [(T,K),(T,K)]) = ∅ ∧
    marksAfter root ∅ (past ++ reversedOrder d ++ [(T,K),(T,K)] ++ [(U,K)]) = ∅ := by
  obtain ⟨a,b⟩ := same_links d
  obtain ⟨f,g⟩ := reachable_errors d
  refine ⟨?_,?_,?_,dormant a.1.2,dormant b.1.2,dormant f.1.2,dormant g.1.2⟩
  · exact any_extra d {(U,K),(T,K)} (mem_insert_self ..) U
  · ext e
    simp only [pass_exact,arrival,remove,shifted,linked,mem_filter,mem_singleton,
      notMem_empty,iff_false]
    rintro ⟨⟨⟨rfl,_⟩,_⟩,y⟩
    exact (by decide : U ≠ T) ((new_pair d).1.symm.trans y)
  · have n : routes (shifted d) U = ∅ := by cases d <;> decide
    simp [selective,listen,n]

/-- Directly usable with either of the two checked histories. -/
theorem after_history (d : Bool) {pastEvents : Script G}
    (a : Ties.Follows root pastEvents (linked d)) :
    let r := throughLinks root pastEvents
    let b := onLoss r (marksAfter root ∅ pastEvents) U
    (∃ l, Over (remove r U) b l) ∧
    ∀ l, Over (remove r U) b l →
      l.length = 3 ∧ throughLinks (remove r U) l = result d ∧
      allBack (run (remove r U).here l) ∧ Quiet (result d) := by
  dsimp only
  rw [a.implemented (show Sound root from empty_links _),dormant a.1.2]
  have b : onLoss (linked d) ∅ U = (remove (linked d) U).calls :=
    (ready_once d {(U,K)} (mem_singleton_self _)).1
  rw [b,(first_chance d).2.2.2.2.2.2.1]
  obtain ⟨l,h⟩ := (recovered d).1
  exact ⟨⟨l,(over_iff rfl _).mpr h⟩,fun _ w => back d ((over_iff rfl _).mp w)⟩

end Composite.Possibility.Four.Echo.Linked
