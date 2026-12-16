import CountLabels

/-! The same finite count histories are compatible with
arbitrarily many extra flat pairs of spatial axes. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff

open Optics Relay.Lattice LocalFrame CausalCuts

variable {s c : ℝ} {e a b : E 3} (p : (euclidean 3).Basis3 e a b) (d : s^2 = 1)
    (hc : 1 < c)
local notation "O" => ((1,0) : ℝ × E 3)

include hc

theorem same_local_counts {N : World} (r : Slice (panel p d).model (panel p d).geom
    N.model N.geom 0) (Q : (scene p d).Probe 0 O 0) (P : (scene p d).Probe 0 O 1)
    (B : (scene p d).Probe 0 (launch e c) 0) :
    ∀ᶠ t in 𝓝[>] 0, t ∈ (r.copy Q).domain ∧
      let R := N.model.frame.Reaches N.geom
      let C := pastOf R ((r.copy Q).path t)
      let L := C (observed (N := N) (r.copy Q))
      let U := C (observed (N := N) (r.copy P))
      let T := C (observed (N := N) (r.copy B))
      ByCount R L U T s := by
  let S := signalOrder (euclidean 3) e d
  let D := N.model.frame.Reaches N.geom
  have h : ∀ x y, S x y ↔ D (r.point x) (r.point y) := fun x y => (r.paths x y).symm
  filter_upwards [count_launch p d hc Q P B] with t j
  let C := pastOf S (Q.path t)
  have l := Counting.test_change (s := s) (Q := C (since p d Q)) (P := C (since p d P))
    (B := C (since p d B)) h
  unfold C at l
  rw [image_cut _ h,image_cut _ h,image_cut _ h] at l
  have m := l.mpr j.2
  simp only [since,image_image] at m
  exact ⟨j.1,m⟩

end
end Radar.Radiation.Signal
