import TheLastLinkWasOurs

/-! Both alternatives at the end are genuine contacts of the same
two sites. A complete series of observations from live births has
the same value at every depth, although acting changes sign. -/
namespace Composite.Ties.Return.Gap
open Finset Composite.Possibility.Four Interval

def since (g : Call G) : Script G := [other,extra,g]

theorem final_worlds :
    sceneAfter s₃ (since other) = met ∧ sceneAfter s₃ (since aside) = turned := by
  obtain ⟨u,v,w⟩ := actual_break
  simp only [since,sceneAfter,reversed_steps.2.1.2.2,u.2.2,v.2.2,w.2.2,and_self]

theorem ours_either_way :
    StillOurs X J ask s₃ (since other) ∧ StillOurs X J ask s₃ (since aside) := by
  obtain ⟨u,v,w⟩ := actual_break
  constructor <;> refine .inl ⟨at_the_break.1,?_⟩ <;>
    simp only [togetherFrom,reversed_steps.2.1.2.2,u.2.2,v.2.2,w.2.2] <;>
    repeat' first | apply And.intro | decide

theorem all_observations (n : Nat) :
    received ask n s₃ (since other) = received ask n s₃ (since aside) ∧
    roles X (since other) = roles X (since aside) ∧
    roles J (since other) = roles J (since aside) := by
  obtain ⟨_,_,a,b⟩ := fills_now n
  refine ⟨?_,by decide,by decide⟩
  simp only [since,received,reversed_steps.2.1.2.2,actual_break.1.2.2,a.1,b.1]

theorem effects :
    T ∈ met.here ∧ T ∉ turned.here ∧ ¬restored met ∧ restored turned := by
  have u := at_the_break.2.2.1
  have v : enabled met.here X J := by decide
  have w : enabled turned.here X J := by decide
  have p : T ∈ met.here := by decide
  have q : T ∉ turned.here := by decide
  refine ⟨p,q,?_,?_⟩
  · intro z
    have y := (switched (f := ask) v).mp (u.symm ▸ (show T ∈ (act met ask).here from z))
    exact y (u.symm ▸ p)
  · rw [restored,← u]; exact (switched (f := ask) w).mpr (by rw [u];exact q)

theorem no_amount_of_rereading (judge : (Nat → List (Scene G)) → Prop) :
    let choose := fun g => judge (fun n => received ask n s₃ (since g))
    ¬ ((choose other ↔ restored (sceneAfter s₃ (since other))) ∧
      (choose aside ↔ restored (sceneAfter s₃ (since aside)))) := by
  dsimp only
  rw [final_worlds.1,final_worlds.2,funext (fun n => (all_observations n).1)]
  rintro ⟨a,b⟩
  exact effects.2.2.1 (a.mp (b.mpr effects.2.2.2))

end Composite.Ties.Return.Gap
