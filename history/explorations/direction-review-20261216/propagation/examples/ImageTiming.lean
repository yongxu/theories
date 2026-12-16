import ImageTrains

/-! Transfer the two actual stopping decisions, not only
the eventual answer. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff

namespace Counting
variable {X Y : Type*} {R D : X → X → Prop} {S H : Y → Y → Prop} {f : X → Y}
    {Q P B : Set X} {x y : X} {i n j p q r : ℕ} {s : ℝ}
variable (h : ∀ u v, R u v ↔ S (f u) (f v))
  (d : ∀ u v, D u v → H (f u) (f v))

include h

theorem accept_change :
    Accept S (f '' Q) (f '' P) (f '' B) (f x) j ↔ Accept R Q P B x j := by
  simp only [Accept,count_change h]

theorem finish_change :
    Finish S (f '' Q) (f '' P) (f '' B) (f x) j p q r ↔ Finish R Q P B x j p q r := by
  simp only [Finish,accept_change h,Record,count_change h]

include d

theorem move_pulses (a : TwoPulses R D Q P B x s) :
    TwoPulses S H (f '' Q) (f '' P) (f '' B) (f x) s := by
  obtain ⟨j,k,l,m,u,v,w,g,b⟩ := a
  refine ⟨j,k,l,m,(finish_change h).mpr u,v,w.image h d,?_,?_⟩
  · intro z t
    obtain ⟨y,i,rfl⟩ := t.1
    have o := g y ((end_change h i).mp t)
    dsimp only
    rw [← image_cut _ h,← image_cut _ h,← image_cut _ h]
    simpa only [accept_change h] using o
  intro z t
  obtain ⟨y,i,rfl⟩ := t.1
  have o := b y ((end_change h i).mp t)
  dsimp only
  rw [← image_cut _ h,← image_cut _ h,← image_cut _ h]
  exact ⟨(finish_change h).mpr o.1,(answer_change h).mpr o.2⟩

theorem move_experiment (a : ByTrains R D Q P B s) :
    ByTrains S H (f '' Q) (f '' P) (f '' B) s := by
  obtain ⟨z,i,b⟩ := a
  refine ⟨_,⟨z,i,rfl⟩,?_⟩
  rintro _ ⟨u,j,rfl⟩ k
  exact move_pulses h d (b u j ((h _ _).mpr k))

end Counting
end
end Radar.Radiation.Signal
