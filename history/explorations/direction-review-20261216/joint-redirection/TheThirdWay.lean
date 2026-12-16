import EvenIfTheReplyIsLate
import OnlyWhatWasNotOffered

/-! From the actual common origin through any later order, the two dormant opportunities are enough. The whole terminal inventory is preserved. -/
set_option autoImplicit false
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset Composite.Ties.Returns
set_option maxRecDepth 4096

namespace Second

theorem sameEnd (u : Bool) :
    harvest (selected u) = finalSet true ∪ finalSet false ∧
    8 + (harvest (selected u)).card = weight (selected u) ∧
    visits (selected u) V = 1 ∧ visits (selected u) C = 1 ∧ visits (selected u) Y = 1 := by
  cases u <;> decide

theorem withSelection (u : Bool) :
    Finishes (selectiveAt u) 9 (finalSet true ∪ finalSet false) := by
  obtain ⟨h,same⟩ := waiting u
  obtain ⟨eq,n,_⟩ := sameEnd u
  rw [← same] at eq n
  have done := h.finishes n
  rw [eq] at done
  exact done

theorem afterTwoSelected (u : Bool) :
    times (selected u) {C,Y,V} 3 3 8 ∧ times (selected u) {V} 1 1 8 := by
  have quiet : Settling (selected u) := by
    rw [← (waiting u).2]
    exact (waiting u).1.2.2.2.2.2
  exact ⟨readTimes quiet (by cases u <;> decide),readTimes quiet (by cases u <;> decide)⟩

theorem spentV (u : Bool) {l : Script G} (h : Complete (leftAfter u) l) :
    ¬Returns.interrupted (leftAfter u) V l := by
  obtain ⟨wait,eq⟩ := can_be_delayed u
  rw [noHelpFromDelay wait h (by cases u <;> decide),eq]
  cases u <;> decide

theorem sharedV (u : Bool) {l : Script G} (h : Complete (retained u) l) :
    Returns.interrupted (retained u) V l := by
  obtain ⟨wait,eq⟩ := kept u
  rw [noHelpFromDelay wait h (by cases u <;> decide),eq]
  cases u <;> decide

theorem selectedV (u : Bool) {l : Script G} (h : Complete (selectiveAt u) l) :
    ¬Returns.interrupted (selectiveAt u) V l := by
  obtain ⟨wait,eq⟩ := waiting u
  rw [noHelpFromDelay wait h (by cases u <;> decide),eq]
  cases u <;> decide

theorem otherEffects (u : Bool) {l : Script G} (h : Complete (selectiveAt u) l) :
    ¬ Returns.interrupted (selectiveAt u) C l ∧ ¬ Returns.interrupted (selectiveAt u) Y l ∧
    Returns.interrupted (selectiveAt u) X l ∧ Returns.interrupted (selectiveAt u) W l := by
  obtain ⟨wait,eq⟩ := waiting u
  rw [noHelpFromDelay wait h (by cases u <;> decide),
    noHelpFromDelay wait h (by cases u <;> decide),
    noHelpFromDelay wait h (by cases u <;> decide),
    noHelpFromDelay wait h (by cases u <;> decide),eq]
  cases u <;> decide

theorem fromEitherSide (u : Bool) {l : Script G}
    (h : running twoOpen twoOpen.calls (firstAction u :: l))
    (stop : Quiet (Returns.execute twoOpen twoOpen.calls (firstAction u :: l)).1) :
    let endAt := (Returns.execute twoOpen twoOpen.calls (firstAction u :: l)).1
    (firstAction u :: l).length = 10 ∧ secondAction u ∈ l ∧
    endAt.here = finalSet true ∪ finalSet false ∧
    C ∈ endAt.here ∧ Y ∈ endAt.here ∧ V ∈ endAt.here ∧
    ¬ Returns.interrupted (selectiveAt u) V l ∧
    ¬ Returns.interrupted (selectiveAt u) C l ∧ ¬ Returns.interrupted (selectiveAt u) Y l := by
  have go := (eitherFirst u _).1.mp h
  rw [(eitherFirst u _).2 go] at stop ⊢
  have done : Complete (selectiveAt u) l := ⟨go,stop⟩
  obtain ⟨n,both⟩ := (withSelection u).maximal done
  have a := usedBeforeEnd (waiting u).1 done
  obtain ⟨c,y,_⟩ := otherEffects u done
  refine ⟨congrArg Nat.succ n,a,both,?_,?_,?_,selectedV u done,c,y⟩ <;>
    dsimp only <;> rw [both] <;> decide

end Second

end Composite.Possibility.Four.Echo.Linked.Crossing
