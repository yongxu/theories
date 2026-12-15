import AnExtraWitness

/-! U can change what it will know by acting before the third
outside contact. The same extra product also enables a previously
impossible way for U to disappear. -/
namespace Composite.Ties.Return.Gap
open Finset Composite.Possibility.Four Interval

def attach : Call G := (T,U)
def P := child attach
def watching : Scene G := ⟨insert P middle.here,insert attach middle.parents,{extra},∅,∅⟩
def stillT : Scene G :=
  ⟨watching.here.erase L,{attach},{loseL,extra},∅,∅⟩
def stillL : Scene G :=
  ⟨watching.here.erase T,∅,{loseT,extra},∅,∅⟩
def undoU : Call G := (P,Q)

theorem came_from_inside :
    offeredHere middle U = {attach} ∧
    child (U,T) = L ∧ L ∈ near (asScene (net middle)) {U} ∧
    P ∉ middle.here ∧ record middle attach watching := by
  simp only [record,scene_eq]
  repeat' first | apply And.intro | decide

theorem witness_present :
    record watching loseL stillT ∧ record watching loseT stillL ∧
    T ∈ stillT.here ∧ T ∉ stillL.here ∧ P ∈ stillT.here ∧ P ∈ stillL.here := by
  simp only [record,scene_eq]
  repeat' first | apply And.intro | decide

theorem middle_made : Made middle :=
  unfolded.1.2.2 ▸ (show Made met from actual_break.2.1.2.2 ▸ separated_made.after other).after makeQ

theorem made_witness : Made watching :=
  came_from_inside.2.2.2.2.2.2 ▸ middle_made.after attach

/-- No restriction on the next attempt except that it does not
target U or P. T's presence is now read from the live birth. -/
theorem knows_which (e : Call G) (a : U ≠ child e) (b : P ≠ child e) :
    T ∈ (act watching e).here ↔
      attach ∈ (view (asScene (net (act watching e))) {U}).parents :=
  report_correct (g := attach) made_witness (by decide) (by decide) (by decide)
    (by decide) e a b

theorem new_risk :
    ¬enabled middle.here P Q ∧ enabled watching.here P Q ∧
    child undoU = U ∧ Visible (asScene (net watching)) undoU ∧
    U ∉ (act watching undoU).here ∧ extra ∉ (act watching undoU).cuts := by
  have e : enabled watching.here undoU.1 undoU.2 := by decide
  have c : child undoU = U := by decide
  have v : U ∈ watching.here := by decide
  refine ⟨by decide,e,c,by decide,?_,?_⟩ <;> rw [act,if_pos e,c,if_pos v]
  · exact notMem_erase U watching.here
  · exact fun t => (mem_filter.mp t).2 (show touches (child undoU) extra by decide)

theorem from_the_break :
    departing false middle loseL = ∅ ∧ departing false middle loseT = ∅ ∧
    departing false watching loseL = {(U,T)} ∧ departing false watching loseT = ∅ ∧
    child (U,T) = L ∧ L ∉ stillT.here ∧ L ∈ (act stillT (U,T)).here := by
  have e : enabled stillT.here U T := by decide
  have u : child (U,T) = L := by decide
  have v : L ∉ stillT.here := by decide
  refine ⟨by decide,by decide,by decide,by decide,u,v,?_⟩
  rw [act,if_pos e,u,if_neg v]
  exact u ▸ (show child (U,T) ∈ (born stillT (U,T)).here from mem_insert_self _ _)

end Composite.Ties.Return.Gap
