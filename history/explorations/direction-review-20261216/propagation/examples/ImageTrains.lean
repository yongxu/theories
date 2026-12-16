import CountLabels

/-! Lift consecutive physical reflections step by step.
The order in the larger laboratory, including all detours,
still gives the earliest arrivals. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff

namespace Counting
variable {X Y : Type*} {R D : X → X → Prop} {S H : Y → Y → Prop} {f : X → Y}
    {Q P B : Set X} {x y : X} {i n j p q r : ℕ} {s : ℝ}
variable (h : ∀ u v, R u v ↔ S (f u) (f v))
  (d : ∀ u v, D u v → H (f u) (f v))

include d

theorem lift_rays {L : List (Set X)} (a : Rays D Q L x y) :
    Rays H (f '' Q) (L.map (Set.image f)) (f x) (f y) := by
  induction L generalizing x with
  | nil => exact congrArg f a
  | cons M L ih =>
    obtain ⟨v,i,⟨u,k,l,m⟩,g⟩ := a
    exact ⟨_,⟨_,i,rfl⟩,⟨_,⟨_,k,rfl⟩,d _ _ l,d _ _ m⟩,ih g⟩

include h

theorem lift_first (a : First R D Q (List.replicate n P) x y) :
    First S H (f '' Q) (List.replicate n (f '' P)) (f x) (f y) := by
  have b := (end_change h a.1).mpr (first_seen a)
  have g := lift_rays d a.2.1
  rw [List.map_replicate] at g
  exact ⟨b.1,g,b.2⟩

theorem Train.image {u : ℕ → X} (a : Train R D Q P x u n) :
    Train S H (f '' Q) (f '' P) (f x) (f ∘ u) n := by
  refine ⟨congrArg f a.1,fun i l => ?_,fun j k => lift_first h d (a.2.2 j k)⟩
  obtain ⟨⟨z,i,g,k⟩,w,y⟩ := a.2.1 i l
  exact ⟨⟨_,⟨_,i,rfl⟩,d _ _ g,d _ _ k⟩,(h _ _).mp w,mt (h _ _).mpr y⟩

theorem Pair.image (a : Pair R D Q P B x n p) :
    Pair S H (f '' Q) (f '' P) (f '' B) (f x) n p := by
  obtain ⟨u,v,g,b,l,o,j⟩ := a
  refine ⟨_,_,g.image h d,b.image h d,(h _ _).mp l,mt (h _ _).mpr o,?_⟩
  intro i k t
  rw [count_change h,j i k t]
  simp only [Tally,Function.comp_apply,← h]

end Counting
end
end Radar.Radiation.Signal
