import UnseenAxes
import ActualTest

/-! A bounded record of actual probe launches can belong
to larger solutions. Extra-dimensional causal paths are allowed
on the right-hand side of the comparison. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff

open Optics Relay.Lattice LocalFrame CausalCuts

theorem image_cut {X Y : Type*} {R : X → X → Prop} {D : Y → Y → Prop}
    (f : X → Y) (h : ∀ a b, R a b ↔ D (f a) (f b)) (x : X) (M : Set X) :
    f '' pastOf R x M = pastOf D (f x) (f '' M) := by
  ext y
  constructor
  · rintro ⟨w,⟨i,j⟩,rfl⟩
    exact ⟨⟨w,i,rfl⟩,(h _ _).mp j⟩
  rintro ⟨⟨w,i,rfl⟩,j⟩
  exact ⟨w,⟨i,(h _ _).mpr j⟩,rfl⟩

def observed {N : World} {x : N.Site} {u : ℝ × N.Space} {a : ℝ}
    (P : N.model.Probe x u a) := P.path '' (P.domain ∩ Ioi 0)

variable {s c : ℝ} {e a b : E 3} (p : (euclidean 3).Basis3 e a b) (d : s^2 = 1)
    (hc : 1 < c)
local notation "O" => ((1,0) : ℝ × E 3)

include hc

theorem same_local_test {N : World} (r : Slice (panel p d).model (panel p d).geom
    N.model N.geom 0) (Q : (scene p d).Probe 0 O 0) (P : (scene p d).Probe 0 O 1)
    (B : (scene p d).Probe 0 (launch e c) 0) :
    ∀ᶠ t in 𝓝[>] 0, t ∈ (r.copy Q).domain ∧
      let R := N.model.frame.Reaches N.geom
      let C := pastOf R ((r.copy Q).path t)
      let L := C (observed (N := N) (r.copy Q))
      let U := C (observed (N := N) (r.copy P))
      let T := C (observed (N := N) (r.copy B))
      (OftenFirst R L (Tilted R L U T) ↔ s = 1) := by
  let S := signalOrder (euclidean 3) e d
  let D := N.model.frame.Reaches N.geom
  have h : ∀ x y, S x y ↔ D (r.point x) (r.point y) := fun x y => (r.paths x y).symm
  filter_upwards [launch_test p d hc Q P B] with t j
  let C := pastOf S (Q.path t)
  have l := relabel (Q := C (since p d Q)) (P := C (since p d P))
    (B := C (since p d B)) h
  unfold C at l
  rw [image_cut _ h,image_cut _ h,image_cut _ h] at l
  have m := l.symm.trans j.2.1
  simp only [since,image_image] at m
  exact ⟨j.1,m⟩

end
end Radar.Radiation.Signal
