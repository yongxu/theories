import FlatCover

/-! Changing the lift of an entire clock preserves its display and
free fall. A selected path to the image, together with silence on
all earlier paths in the quotient, gives a first hit in the cover. -/
namespace Radar.Gradiometer
noncomputable section
open Real Set Filter Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}
variable {p} {D : Type*} [Group D] {A : Ruler (ℝ × V)}
variable (Q : Cover A g D) {x y z : ℝ × V}
  {C R : Clock A.flat.frame p} {s u j k r v : ℝ}

namespace Cover

theorem unit (n : D) : Relabel (Q.step n) g 1 :=
  relabel (Q.metric n).future one_pos
    (fun _ h => by rw [(Q.metric n).tick _ h,one_pow]) (Q.metric n⁻¹).future
    (fun _ h => by rw [← Q.mul _ _ _ h,inv_mul_cancel,Q.id _ h])

def lift (n : D) (C : Clock A.flat.frame p) : Clock A.flat.frame p :=
  (Q.unit n).moved p C 0

theorem lift_time (n : D) (C : Clock A.flat.frame p) :
    (Q.lift n C).duration = C.duration := by
  ext t
  change old 1 0 t ∈ C.duration ↔ _
  simp [old]

theorem lift_point (n : D) (C : Clock A.flat.frame p) (t : ℝ) :
    (Q.lift n C).pos t = (Q.step n).atPoint (C.pos t) := by
  simpa only [one_mul,add_zero,lift] using (Q.unit n).position p C 0 t

theorem lift_free (n : D) (f : C.Free) : (Q.lift n C).Free :=
  (Q.unit n).free p C 0 f

variable {Q} {n : D}

theorem Hit.at_image (a : Q.Hit x R r)
    (path : LocalFrame.Joined A.flat.region (A.flat.frame.causal g)
      x ((Q.step n).atPoint (R.pos r))) :
    First x (Q.lift n R) r := by
  refine ⟨by rw [Q.lift_time]; exact a.1,?_,?_⟩
  · rwa [Q.lift_point]
  · intro t h lt m
    rw [Q.lift_time] at h
    rw [Q.lift_point] at m
    exact a.2.2 _ h lt ⟨n,m⟩

theorem Hit.from_image (a : Q.Hit (R.pos r) C j) (i : r ∈ R.duration)
    (path : LocalFrame.Joined A.flat.region (A.flat.frame.causal g)
      (R.pos r) ((Q.step n).atPoint (C.pos j))) :
    First ((Q.lift n⁻¹ R).pos r) C j := by
  rw [Q.lift_point]
  refine ⟨a.1,?_,?_⟩
  · have w := carries_path (Q.metric n⁻¹).future path
    rw [← Q.mul _ _ _ (C.inside _ a.1),inv_mul_cancel,Q.id _ (C.inside _ a.1)] at w
    exact w
  · intro t h lt m
    have w := carries_path (Q.metric n).future m
    rw [← Q.mul _ _ _ (R.inside _ i),mul_inv_cancel,Q.id _ (R.inside _ i)] at w
    exact a.2.2 _ h lt ⟨n,w⟩

end Cover
end
end Radar.Gradiometer
