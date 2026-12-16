import WhoCanTellUs

/-! Three ordinary contacts with an equal count in both histories.
The last pair removes L or T. Even U has identical private records
and local views, including its surviving cuts, at all three times. -/
namespace Composite.Ties.Return.Gap
open Finset Equiv Composite.Possibility.Four Interval Composite.Invitation

def Q := child aside
def makeQ : Call G := (T,L)
def loseL : Call G := (T,Q)
def loseT : Call G := (L,Q)
def middle : Scene G :=
  ⟨insert Q met.here,{makeQ,other},{extra},∅,∅⟩
def lostL : Scene G :=
  ⟨middle.here.erase L,∅,{loseL,extra},∅,∅⟩
def lostT : Scene G :=
  ⟨middle.here.erase T,∅,{loseT,extra},∅,∅⟩
def three (g : Call G) : Script G := [other,makeQ,g]

theorem unfolded :
    record met makeQ middle ∧ record middle loseL lostL ∧ record middle loseT lostT := by
  simp only [record,scene_eq]
  repeat' first | apply And.intro | decide

theorem the_two_ends :
    sceneAfter separated (three loseL) = lostL ∧ sceneAfter separated (three loseT) = lostT := by
  obtain ⟨u,v,w⟩ := unfolded
  simp only [three,sceneAfter,actual_break.2.1.2.2,u.2.2,v.2.2,w.2.2,and_self]

theorem still_silent (n : Nat) :
    Unnoticed ask n separated (three loseL) ∧ Unnoticed ask n separated (three loseT) := by
  have d := (fills_now n).2.2.1
  have m := actual_break.2.1.2.2
  obtain ⟨u,v,w⟩ := unfolded
  have a : Made met := m ▸ separated_made.after other
  have z : atRange met ask n = atRange separated ask n := m ▸
    (show atRange (act separated other) ask n = atRange separated ask n from d.1)
  have k : reach met ask n = pair ask :=
    (same_range separated_made a at_the_break.2.2.2.2.1 z).trans (after_cut n)
  have b : atRange (act met makeQ) ask n = atRange met ask n := by
    apply (unseen_fresh a (same_actors separated_made a at_the_break.2.2.2.2.1 z)
      u.1 (by decide)).mpr
    rw [k];change ¬(T ∈ pair ask ∨ L ∈ pair ask);decide
  have t : atRange middle ask n = atRange separated ask n := u.2.2 ▸ b.trans z
  have off (s : Scene G) (p : s.parents = ∅) (x : X ∈ s.here) (j : J ∈ s.here) :
      atRange s ask n = atRange separated ask n := by
    have o : view (asScene (net s)) (pair ask) = view (asScene (net separated)) (pair ask) := by
      rw [scene_eq]
      refine ⟨?_,?_,rfl,rfl,rfl⟩
      · have z₁ : pair ask ⊆ s.here := insert_subset x (singleton_subset_iff.mpr j)
        have z₂ : pair ask ⊆ separated.here := by decide
        exact (inter_eq_left.mpr z₁).trans (inter_eq_left.mpr z₂).symm
      · simp [view,asScene,net,bare,p,separated]
    have e : reach s ask n = pair ask := by
      clear k t z b d
      induction n with
      | zero => rfl
      | succ n ih => rw [reach_more,atRange,ih,o];decide
    rw [atRange,atRange,e,after_cut];exact o
  have h := off lostL rfl (by decide) (by decide)
  have i := off lostT rfl (by decide) (by decide)
  simp only [three,Unnoticed,m,u.2.2,v.2.2,w.2.2,z,t,h,i,and_self]

theorem indistinguishable_to_U :
    logAt U separated (three loseL) = logAt U separated (three loseT) ∧
    (view lostL {X}).cuts = {extra} ∧ (view lostT {X}).cuts = {extra} := by
  obtain ⟨u,v,w⟩ := unfolded
  have b : view lostL {U} = view lostT {U} := by
    rw [scene_eq];repeat' first | apply And.intro | decide
  refine ⟨?_,by decide,by decide⟩
  simp only [logAt,three,views,actual_break.2.1.2.2,u.2.2,v.2.2,w.2.2,b,Prod.mk.injEq]
  repeat' first | apply And.intro | decide

end Composite.Ties.Return.Gap
