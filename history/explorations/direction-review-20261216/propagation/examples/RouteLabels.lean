import OrderRoutes

/-! Any change of event labels which carries the marked
sets along preserves the test, including arbitrary increasing
changes of numerical labels on the observer's events. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff

variable {X Y : Type*} {R : X → X → Prop} {S : Y → Y → Prop}
    {Q P B : Set X} {x y : X} {f : X → Y}

variable (h : ∀ a b, R a b ↔ S (f a) (f b))

include h

theorem via_change :
    Via R P x y ↔ Via S (f '' P) (f x) (f y) := by
  constructor
  · rintro ⟨z,i,a,b⟩
    exact ⟨_,⟨z,i,rfl⟩,(h _ _).mp a,(h _ _).mp b⟩
  rintro ⟨_,⟨z,i,rfl⟩,a,b⟩
  exact ⟨z,i,(h _ _).mpr a,(h _ _).mpr b⟩

theorem route_change (L : List (Set X)) :
    Route R Q L x y ↔ Route S (f '' Q) (L.map (Set.image f)) (f x) (f y) := by
  induction L generalizing x with
  | nil => exact h _ _
  | cons M L ih =>
    rw [List.map_cons]
    constructor
    · rintro ⟨z,i,a,b⟩
      exact ⟨_,⟨z,i,rfl⟩,(via_change h).mp a,(ih (x := z)).mp b⟩
    rintro ⟨_,⟨z,i,rfl⟩,a,b⟩
    exact ⟨z,i,(via_change h).mpr a,(ih (x := z)).mpr b⟩

theorem earlier_change (L U : List (Set X)) :
    Earlier R Q L x U y ↔ Earlier S (f '' Q) (L.map (Set.image f)) (f x)
      (U.map (Set.image f)) (f y) := by
  constructor
  · rintro ⟨z,i,a,b⟩
    exact ⟨_,⟨z,i,rfl⟩,(route_change h L).mp a,mt (route_change h U).mpr b⟩
  rintro ⟨_,⟨z,i,rfl⟩,a,b⟩
  exact ⟨z,i,(route_change h L).mpr a,mt (route_change h U).mp b⟩

theorem relabel :
    OftenFirst R Q (Tilted R Q P B) ↔
      OftenFirst S (f '' Q) (Tilted S (f '' Q) (f '' P) (f '' B)) := by
  have e (u v : X) : Tilted R Q P B u v ↔
      Tilted S (f '' Q) (f '' P) (f '' B) (f u) (f v) :=
    and_congr (earlier_change h [B,P] [B]) (earlier_change h [P,B] [P,B,P])
  constructor
  · rintro ⟨z,i,a⟩
    refine ⟨_,⟨z,i,rfl⟩,?_⟩
    rintro _ ⟨x,j,rfl⟩ b
    obtain ⟨y,k,c⟩ := a x j ((h _ _).mpr b)
    exact ⟨_,⟨y,k,rfl⟩,(e _ _).mp c⟩
  rintro ⟨_,⟨z,i,rfl⟩,a⟩
  refine ⟨z,i,fun x j b => ?_⟩
  obtain ⟨_,⟨y,k,rfl⟩,c⟩ := a _ ⟨x,j,rfl⟩ ((h _ _).mp b)
  exact ⟨y,k,(e _ _).mpr c⟩

end
end Radar.Radiation.Signal
