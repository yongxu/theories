import ImageTiming
import WiderLight

/-! Map the full two-pulse experiment into a larger
solution, including both decisions at their actual deadlines. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff

open Optics Relay.Lattice LocalFrame CausalCuts

variable {s c : ℝ} {e a b : E 3} (p : (euclidean 3).Basis3 e a b) (d : s^2 = 1)
    (hc : 1 < c)
local notation "O" => ((1,0) : ℝ × E 3)

include hc

theorem image_trains {N : World} (r : Slice (panel p d).model (panel p d).geom
    N.model N.geom 0) (Q : (scene p d).Probe 0 O 0) (P : (scene p d).Probe 0 O 1)
    (B : (scene p d).Probe 0 (launch e c) 0) :
    ∀ᶠ t in 𝓝[>] 0, t ∈ (r.copy Q).domain ∧
      let R := N.model.frame.Reaches N.geom
      let C := pastOf R ((r.copy Q).path t)
      let L := C (observed (N := N) (r.copy Q))
      let U := C (observed (N := N) (r.copy P))
      let T := C (observed (N := N) (r.copy B))
      ByTrains R (NullLink N) L U T s := by
  let S := signalOrder (euclidean 3) e d
  let D := N.model.frame.Reaches N.geom
  have h : ∀ x y, S x y ↔ D (r.point x) (r.point y) := fun x y => (r.paths x y).symm
  filter_upwards [launch_trains p d hc Q P B] with t j
  have l := Counting.move_experiment h (fun x y => carry_direct p d r (x := x) (y := y)) j.2
  rw [image_cut _ h,image_cut _ h,image_cut _ h] at l
  simp only [since,image_image] at l
  exact ⟨j.1,l⟩

end
end Radar.Radiation.Signal
