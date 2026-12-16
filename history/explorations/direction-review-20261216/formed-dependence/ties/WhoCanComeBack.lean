import TwoWaysToAnswer
import OnlyTheFirstChoice

/-! Even when subsequent actions intervene, the *first* answer alone
determines which of two earlier participants can ever return. This
uses the original global toggle rule for later withdrawals. -/
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset

def firstAction (u : Bool) := if u then chooseU else chooseD
def secondAction (u : Bool) := if u then chooseD else chooseU
def leftAfter (u : Bool) := if u then spent U J else spent D L
def delayed (u : Bool) : Later G := (if u then L else J,true,K)

theorem actual_first (u : Bool) :
    Ready twoOpen (firstAction u) ∧ Ties.act twoOpen (firstAction u) = leftAfter u ∧
    respond twoOpen (respond expanded ∅ (T,X)) (firstAction u) = (leftAfter u).calls := by
  have m : respond expanded ∅ (T,X) = twoOpen.calls := by decide
  have a : Ready twoOpen (firstAction u) := by cases u <;> decide
  have b : Ties.act twoOpen (firstAction u) = leftAfter u := by
    cases u
    · exact different_first.2.1
    · exact different_first.1
  exact ⟨a,b,by rw [m,kin_all a,b]⟩

theorem sole_replies (e : Call G) :
    Lit twoOpen (respond expanded ∅ (T,X)) e ↔ ∃ u, e = firstAction u := by
  have a : respond expanded ∅ (T,X) = twoOpen.calls := by decide
  constructor
  · intro h
    have b := h.1.1
    rw [show twoOpen.calls = {chooseU,chooseD} by decide,mem_insert,mem_singleton] at b
    exact b.elim (fun k => ⟨true,k⟩) (fun k => ⟨false,k⟩)
  · rintro ⟨u,rfl⟩
    rw [a]
    exact ⟨(actual_first u).1,(actual_first u).1.1⟩

set_option maxRecDepth 2000 in
theorem can_be_delayed (u : Bool) :
    Pending (leftAfter u) (secondAction u) (delayed u) ∧
    born (leftAfter u) (secondAction u) = afterTwo u := by
  cases u <;> simp only [scene_eq] <;> decide

/-- Every entry of the live scene agrees except the calls. -/
theorem only_calls_differ :
    (afterTwo true).here = (afterTwo false).here ∧
    (afterTwo true).parents = (afterTwo false).parents ∧
    (afterTwo true).cuts = (afterTwo false).cuts ∧
    (afterTwo true).later = (afterTwo false).later ∧
    (afterTwo true).calls ≠ (afterTwo false).calls ∧
    (U,P) ∈ options (afterTwo true) ∧ (T,D) ∈ options (afterTwo false) ∧
    child (U,P) = C ∧ child (T,D) = Y := by decide

def finalSet (u : Bool) : State G :=
  let m := insert V (afterTwo u).here
  if u then insert C (insert (U*A) m) else insert Y m

def lengthAfter (u : Bool) := if u then 8 else 7

set_option maxRecDepth 2000 in
theorem final_calculation (u : Bool) :
    harvest (afterTwo u) = finalSet u ∧
    (lengthAfter u - 1) + (harvest (afterTwo u)).card = weight (afterTwo u) ∧
    U ∈ finalSet u ∧ D ∈ finalSet u ∧ V ∈ finalSet u ∧
    (C ∈ finalSet u ↔ u = true) ∧ (Y ∈ finalSet u ↔ u = false) := by
  cases u <;> decide

theorem already_decided (u : Bool) : Finishes (leftAfter u) (lengthAfter u) (finalSet u) := by
  obtain ⟨a,b⟩ := can_be_delayed u
  obtain ⟨c,w,_⟩ := final_calculation u
  have k := a.finishes (n := lengthAfter u - 1) (by rw [b]; exact w)
  rw [b,c,show lengthAfter u - 1 + 1 = lengthAfter u by cases u <;> decide] at k
  exact k

/-- Every later prefix under this trigger is an actual continuation,
and every continuation through the live calls remains marked. -/
theorem enabled_after (u : Bool) (l : Script G) :
    Responding twoOpen (respond expanded ∅ (T,X)) (firstAction u :: l) ↔
    Ties.Local (leftAfter u) l := by
  rw [Responding,(actual_first u).2.1,(actual_first u).2.2]
  exact ⟨fun h => ((every_response _ _).mp h.2).1,
    fun b => ⟨(sole_replies _).mpr ⟨u,rfl⟩,all_respond b⟩⟩

theorem no_other_order (u : Bool) :
    ((∃ l, Responding twoOpen (respond expanded ∅ (T,X)) (firstAction u :: l) ∧
       C ∈ (sceneAfter (leftAfter u) l).here) ↔ u = true) ∧
    ((∃ l, Responding twoOpen (respond expanded ∅ (T,X)) (firstAction u :: l) ∧
       Y ∈ (sceneAfter (leftAfter u) l).here) ↔ u = false) := by
  simp only [enabled_after]
  obtain ⟨_,_,_,_,_,c,y⟩ := final_calculation u
  exact ⟨((already_decided u).reachable C).trans c,((already_decided u).reachable Y).trans y⟩

theorem even_locally (u : Bool) :
    let nextCall := if u then (U,P) else (T,D)
    let target := if u then C else Y
    let l := replies u ++ [nextCall]
    Responding twoOpen (respond expanded ∅ (T,X)) l ∧ VisiblePath twoOpen l ∧
    target ∈ (sceneAfter twoOpen l).here := by
  dsimp only
  have h : Ready (afterTwo u) (if u then (U,P) else (T,D)) := by cases u <;> decide
  refine ⟨?_,?_,?_⟩
  · rw [show respond expanded ∅ (T,X) = twoOpen.calls by decide]
    apply all_respond
    have b : ∀ s : Site, ∀ l : Script G, Ties.Local s l →
        ∀ f, Ready (sceneAfter s l) f → Ties.Local s (l ++ [f]) := by
      intro s l
      induction l generalizing s with
      | nil => exact fun _ f k => ⟨k,trivial⟩
      | cons e l ih => exact fun g f k => ⟨g.1,ih (Ties.act s e) g.2 f k⟩
    exact b _ _ (order u).1 _ (by rw [(order u).2.2.1]; exact h)
  · rw [visible_append,(order u).2.2.1]
    exact ⟨(order u).2.1,by cases u <;> simp only [VisiblePath] <;> decide⟩
  · rw [after_append,(order u).2.2.1,sceneAfter,sceneAfter,matter]
    cases u <;> decide

end Composite.Possibility.Four.Echo.Linked.Crossing
