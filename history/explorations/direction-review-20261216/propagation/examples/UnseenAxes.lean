import SlabLaw
import CovarianceRead
import MarkedOrder

/-! These order differences do not select four dimensions.
Here the scalar shift vanishes exactly. Extra flat directions
cost neither a change of cosmological term nor hidden energy. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff

open Optics Relay.Lattice LocalFrame CausalCuts
variable {s c : ℝ} {e a b : E 3} (p : (euclidean 3).Basis3 e a b) (d : s^2 = 1)
    (hc : 1 < c)

def panel : World where
  Site := ℝ × E 3
  Space := E 3
  model := scene p d

theorem actual_slab : (panel p d).model.Solution (panel p d).geom 4 0 :=
  ⟨by norm_num,fun _ i => slab_geometry p d i,fun _ i => slab_free p d i,
    fun _ _ => slab_gravity p d _⟩

theorem panels (n : ℕ) :
    let A := panel p d
    let N := A.pairs 0 0 n
    N.size = 4+2*n ∧ N.model.Solution N.geom 4 0 ∧ N.model.Pure N.geom ∧
      ∃ r : Slice A.model A.geom N.model N.geom 0, r.Trapped := by
  have l := ((panel p d).laws (actual_slab p d) (zero_shift p d) 0 n).1
  have h := (panel p d).trapped 0 0 n
  rw [show (0:ℝ)-4*0^2 = 0 by norm_num,
    show (0:ℝ)-4*0^2/2 = 0 by norm_num,mul_zero,add_zero] at l
  rw [show (0:ℝ)^2/2 = 0 by norm_num,mul_zero] at h
  have q : (panel p d).size = 4 :=
    (show (euclidean 3).Three from ⟨e,a,b,p⟩).spacetime
  exact ⟨by rw [World.size_pairs,q],l,(panel p d).pure_pairs (slab_pure p d) _ _,h⟩

include hc

theorem same_test {N : World} (r : Slice (panel p d).model (panel p d).geom N.model N.geom 0) :
    let R := N.model.frame.Reaches N.geom
    let Q := r.point '' marked p d 0
    let P := r.point '' marked p d 1
    let B := r.point '' (guide e c s '' Ioo 0 1)
    OftenFirst R Q (Tilted R Q P B) ↔ s = 1 := by
  exact (relabel (Q := marked p d 0) (P := marked p d 1)
    (B := guide e c s '' Ioo 0 1) (f := r.point)
    (R := signalOrder (euclidean 3) e d) (S := N.model.frame.Reaches N.geom)
    (fun x y => (r.paths x y).symm)).symm.trans (meterless p d hc).1

end
end Radar.Radiation.Signal
