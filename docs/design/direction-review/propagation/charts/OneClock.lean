import MatchedTracks
import InvariantLaw

/-! Recover the full calibration without an external field of clocks.
The two projective trajectories may vary arbitrarily with the point. -/
namespace Radar.Overlap
noncomputable section
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  (C : Overlap F H) {g : Metric V} {x : U} {e a b l m n : V}
  (p : g.Basis3 e a b) (q : g.Basis3 l m n)

def TwoTracks :=
  ∀ x ∈ F.region, ∃ u v : W, Future u ∧ Future v ∧
    0 < g.tensor u u ∧ 0 < g.tensor v v ∧ (¬∃ t : ℝ, v = t • u) ∧
    C.SamePath p q x u ∧ C.SamePath p q x v

variable {C}

theorem TwoTracks.courses {p : g.Basis3 e a b} {q : g.Basis3 l m n} (s : C.TwoTracks p q) :
    C.TwoCourses p q := by
  intro y h
  obtain ⟨u,v,f,j,t,r,w,a,b⟩ := s y h
  exact ⟨u,v,f,j,t,r,w,a.course h,b.course h⟩

theorem Calibrated.tracks (c : C.Calibrated g) : C.TwoTracks p q := by
  intro y h
  refine ⟨(1,0),(2,e),by simp [Future],?_,?_,?_,?_,c.track p q h _,c.track p q h _⟩
  · change ‖e‖ ≤ (2:ℝ)
    have t := p.ee
    rw [g.square] at t
    nlinarith
  · simp [g.clock_unit]
  · norm_num [Metric.tensor_apply,p.ee]
  · rintro ⟨r,k⟩
    have zero : e = 0 := by simpa using congrArg Prod.snd k
    have z := p.ee
    simp [zero] at z

theorem one_clock (h : x ∈ F.region) :
    C.Calibrated g ↔ C.SameCones g ∧ C.factor g x = 1 ∧ C.TwoTracks p q := by
  refine ⟨fun c => ⟨c.future,c.tick _ h,c.tracks p q⟩,?_⟩
  rintro ⟨s,t,m⟩
  exact s.calibrate p q m.courses h t

theorem law_from_tracks (h : x ∈ F.region) (d : C.SameCones g) (tick : C.factor g x = 1)
    (tracks : C.TwoTracks p q) {R : Field U V} {T : Field Z V} {κ Λ : ℝ}
    (source : ∀ y ∈ F.region, ∀ u v,
      T (C.atPoint y) (C.matrix y u) (C.matrix y v) = R y u v)
    (law : (H.patch q).Einstein l m n (H.ricci q) T κ Λ) :
    (F.patch p).Einstein e a b (F.ricci p) R κ Λ :=
  (d.calibrate p q tracks.courses h tick).pullback p q source law

end
end Radar.Overlap
