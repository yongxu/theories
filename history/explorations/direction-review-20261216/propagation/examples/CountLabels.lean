import CountLocal
import LargerRecord

/-! Carry all counts and the stopping decision through any
map preserving reachability both ways. Off-track shortcuts are
allowed in computing either ambient relation. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff

namespace Counting
variable {X Y : Type*} {R : X → X → Prop} {S : Y → Y → Prop} {f : X → Y}
    {Q P B : Set X} {x y : X} {i n : ℕ} {s : ℝ}
variable (h : ∀ u v, R u v ↔ S (f u) (f v))
include h

theorem round_change :
    Route S (f '' Q) (List.replicate n (f '' P)) (f x) (f y) ↔
      Route R Q (List.replicate n P) x y := by
  simpa only [List.map_replicate] using (route_change (Q := Q) (x := x) (y := y) h
    (List.replicate n P)).symm

theorem end_change (j : y ∈ Q) :
    EarliestAt S (f '' Q) (List.replicate n (f '' P)) (f x) (f y) ↔
      EarliestAt R Q (List.replicate n P) x y := by
  constructor
  · intro g
    exact ⟨j,(round_change h).mp g.2.1,fun a b k =>
        (h _ _).mpr (g.2.2 _ ⟨a,b,rfl⟩ ((round_change h).mpr k))⟩
  · intro g
    refine ⟨⟨_,g.1,rfl⟩,(round_change h).mpr g.2.1,?_⟩
    rintro _ ⟨v,j,rfl⟩ k
    exact (h _ _).mp (g.2.2 v j ((round_change h).mp k))

theorem count_change :
    CountAt S (f '' Q) (f '' P) (f '' B) (f x) i n ↔ CountAt R Q P B x i n := by
  constructor
  · rintro ⟨v,a,b,c⟩
    obtain ⟨y,j,rfl⟩ := a.1
    exact ⟨y,(end_change h j).mp a,
      (round_change h).mp b,mt (round_change h).mpr c⟩
  rintro ⟨y,a,b,c⟩
  exact ⟨_,(end_change h a.1).mpr a,(round_change h).mpr b,mt (round_change h).mp c⟩

theorem answer_change :
    Answer S (f '' Q) (f '' P) (f '' B) (f x) s ↔ Answer R Q P B x s := by
  simp only [Answer,Finish,Accept,Record,count_change h]

theorem test_change :
    ByCount S (f '' Q) (f '' P) (f '' B) s ↔ ByCount R Q P B s := by
  constructor
  · rintro ⟨_,⟨v,i,rfl⟩,t⟩
    exact ⟨v,i,fun u j k => (answer_change h).mp (t _ ⟨u,j,rfl⟩ ((h _ _).mp k))⟩
  rintro ⟨v,i,t⟩
  refine ⟨_,⟨v,i,rfl⟩,?_⟩
  rintro _ ⟨u,j,rfl⟩ k
  exact (answer_change h).mpr (t u j ((h _ _).mpr k))

end Counting
end
end Radar.Radiation.Signal
