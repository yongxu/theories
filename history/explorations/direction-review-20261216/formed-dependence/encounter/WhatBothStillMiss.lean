import UnseenAtTheReceiver
import WhenToUseIt

/-! With the *same* two current bearers and the *same* valid past
opportunity, the sign of acting can still reverse. Both parties may
pool their complete direct histories and be unable to see it. -/
namespace Composite.Ties.Return.Gap
open Finset Equiv Composite.Possibility.Four Interval Composite.Invitation

def vacant : Scene G :=
  ⟨insert (child aside) alive.here,insert aside alive.parents,{other},∅,∅⟩

def withT : Script G := [other,other]
def withoutT : Script G := [other,aside]

theorem later_events :
    record alive aside vacant ∧
    sceneAfter s₄ withT = afterA ∧ sceneAfter s₄ withoutT = vacant := by
  have h : record alive aside vacant := by
    simp only [record,scene_eq]
    repeat' first | apply And.intro | decide
  obtain ⟨a,b,_⟩ := legal
  simp only [withT,withoutT,sceneAfter,a.2.2,b.2.2,h.2.2,h,and_self]

theorem valid_in_both :
    StillOurs X J (X,J) s₄ withT ∧ StillOurs X J (X,J) s₄ withoutT := by
  obtain ⟨a,b,_⟩ := legal
  refine ⟨.inl ⟨first_offer,?_⟩,.inl ⟨first_offer,?_⟩⟩ <;>
    simp only [togetherFrom,a.2.2,b.2.2,later_events.1.2.2] <;>
    exact ⟨by decide,by decide,trivial⟩

set_option maxRecDepth 3000 in
theorem same_two_histories :
    logAt X s₄ withT = logAt X s₄ withoutT ∧
    logAt J s₄ withT = logAt J s₄ withoutT ∧
    view afterA (pair (X,J)) = view vacant (pair (X,J)) := by
  obtain ⟨u,v,_⟩ := legal
  simp only [logAt,withT,withoutT,views,u.2.2,v.2.2,later_events.1.2.2,Prod.mk.injEq,
    List.cons.injEq,scene_eq]
  repeat' first | apply And.intro | decide

def restored (s : Scene G) := T ∈ (act s (X,J)).here

theorem opposite :
    enabled afterA.here X J ∧ enabled vacant.here X J ∧
    T ∈ afterA.here ∧ T ∉ vacant.here ∧ ¬restored afterA ∧ restored vacant := by
  have a : enabled afterA.here X J := by decide
  have b : enabled vacant.here X J := by decide
  have c : T ∈ afterA.here := by decide
  have d : T ∉ vacant.here := by decide
  have t : X*J = T := by decide
  refine ⟨a,b,c,d,?_,?_⟩ <;>
    simp only [restored,matter,step,a,b,if_true,t,target,c,d,not_false_eq_true,not_true_eq_false]

/-- The two people acting together may see the entire earlier world
and every intervening local observation, but no third participant. -/
theorem acting_together_cannot
    (judge : Scene G → (List (Scene G) × List Bool × Book G) →
      (List (Scene G) × List Bool × Book G) → Prop) :
    let check := fun l => judge s₄ (logAt X s₄ l) (logAt J s₄ l)
    ¬ ((check withT ↔ restored (sceneAfter s₄ withT)) ∧
      (check withoutT ↔ restored (sceneAfter s₄ withoutT))) := by
  dsimp only
  rw [later_events.2.1,later_events.2.2,same_two_histories.1,same_two_histories.2.1]
  rintro ⟨a,b⟩
  exact opposite.2.2.2.2.1 (a.mp (b.mpr opposite.2.2.2.2.2))

end Composite.Ties.Return.Gap
