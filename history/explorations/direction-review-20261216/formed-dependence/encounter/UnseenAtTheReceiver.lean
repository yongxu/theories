import UnseenAtTheSender

/-! The reciprocal ambiguity. Same actual contacts, same first and
last worlds, same view of J after each contact. X made a second
child just before the disappearance in one history, just after it
in the other. That difference is inaccessible to J. -/
namespace Composite.Ties.Return.Gap
open Finset Equiv Composite.Possibility.Four Interval Composite.Invitation

def extra : Call G := (X,U)
def aside : Call G := (L,U)
def shifted := bare (insert (child aside) s₂.here) (insert aside s₂.parents)
def losing : Scene G := ⟨s₃.here.erase T,{extra},{other},∅,∅⟩
def waiting : Scene G := ⟨shifted.here.erase T,{aside},{other},∅,∅⟩
def done : Scene G := ⟨insert (child aside) losing.here,{extra,aside},{other},∅,∅⟩
def early : Script G := [extra,other,aside]
def late : Script G := [aside,other,extra]
def planting : Script G := [(U,L),(X,T)]

theorem planted : Planted (Ties.start init) planting s₂ := by
  have a : Planted (Ties.start init) [(U,L)] s₁ :=
    add_one (e := (U,L)) (p := ∅) (by decide) (by decide) (by decide)
  have b : Planted s₁ [(X,T)] s₂ :=
    add_one (e := (X,T)) (p := s₁.parents) (by decide) rfl (by decide)
  exact a.more b

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1200000 in
theorem reversed_steps :
    record s₂ extra s₃ ∧ record s₃ other losing ∧ record losing aside done ∧
    record s₂ aside shifted ∧ record shifted other waiting ∧ record waiting extra done := by
  simp only [record,scene_eq]
  repeat' first | apply And.intro | decide

theorem reversed_end :
    sceneAfter s₂ early = done ∧ sceneAfter s₂ late = done := by
  obtain ⟨u,v,w,x,y,z⟩ := reversed_steps
  simp only [early,late,sceneAfter,u.2.2,v.2.2,w.2.2,x.2.2,y.2.2,z.2.2,and_self]

theorem order_matters :
    StillOurs X J (X,J) s₂ early ∧ ¬StillOurs X J (X,J) s₂ late := by
  obtain ⟨u,v,w,x,y,z⟩ := reversed_steps
  have a : (J,(X,J)) ∈ sends s₃ losing (participated other) X ∧ gets s₃ losing J := by decide
  have b : (J,(X,J)) ∉ sends s₂ shifted (participated aside) X := by decide
  have c : (J,(X,J)) ∉ sends shifted waiting (participated other) X := by decide
  have d : (J,(X,J)) ∉ sends waiting done (participated extra) X := by decide
  refine ⟨.inr (.inl ⟨?_,?_⟩),fun h => ?_⟩
  · rw [AtStep,u.2.2,v.2.2];exact a
  · simp only [togetherFrom,u.2.2,v.2.2,w.2.2]
    exact ⟨by decide,by decide,trivial⟩
  · have m := h.happened
    simp only [late,Occurred,AtStep,x.2.2,y.2.2,z.2.2,b,c,d] at m
    tauto

set_option maxRecDepth 3000 in
theorem receiver_same : logAt J s₂ early = logAt J s₂ late := by
  obtain ⟨u,v,w,x,y,z⟩ := reversed_steps
  have a : view s₃ {J} = view shifted {J} := by
    rw [scene_eq];repeat' first | apply And.intro | decide
  have b : view losing {J} = view waiting {J} := by
    rw [scene_eq];repeat' first | apply And.intro | decide
  have c : views J s₂ early = views J s₂ late := by
    simp only [views,early,late,u.2.2,v.2.2,w.2.2,x.2.2,y.2.2,z.2.2,a,b]
  unfold logAt
  rw [c]
  exact congrArg (Prod.mk _) (show
    (roles J early,readAt J [] (events s₂.here early)) =
    (roles J late,readAt J [] (events s₂.here late)) from
      Prod.ext (by decide) (by decide))

theorem receiver_cannot
    (judge : Scene G → Scene G → (List (Scene G) × List Bool × Book G) → Prop) :
    let check := fun l => judge s₂ (sceneAfter s₂ l) (logAt J s₂ l)
    ¬ ((check early ↔ StillOurs X J (X,J) s₂ early) ∧
      (check late ↔ StillOurs X J (X,J) s₂ late)) := by
  dsimp only
  rw [reversed_end.1,reversed_end.2,receiver_same]
  rintro ⟨a,b⟩
  exact order_matters.2 (b.mp (a.mpr order_matters.1))

theorem second_difference :
    byWhom X (origin J none (events init (planting ++ early))) = true ∧
    byWhom X (origin J none (events init (planting ++ late))) = true ∧
    senderAfter X J (X,J) s₂ false early = true ∧
    senderAfter X J (X,J) s₂ false late = false := by
  have a := one_pair_and_a_bit init planting early X J (X,J)
  have b := one_pair_and_a_bit init planting late X J (X,J)
  dsimp only at a b
  rw [planted.2] at a b
  obtain ⟨t,h⟩ := a.mpr order_matters.1
  have v : byWhom X (origin J none (events init (planting ++ late))) = true := by decide
  exact ⟨h,v,t,Bool.eq_false_iff.mpr (fun m => order_matters.2 (b.mp ⟨m,v⟩))⟩

end Composite.Ties.Return.Gap
