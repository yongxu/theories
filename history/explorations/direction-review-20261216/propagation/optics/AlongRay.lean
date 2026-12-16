import TensorProductRule
import FreeFall
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-! Metric compatibility along the central geodesic. In particular
the Jacobi deviations really stay in the null orthogonal plane. -/
namespace Radar.LocalFrame
noncomputable section
open Filter Topology
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {g : Metric V} {e a b : V} {p : g.Basis3 e a b}
  {x : U} {k : ℝ × V}

theorem constant_near {f : ℝ → ℝ} (h : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt f 0 s) :
    ∀ᶠ s in 𝓝 (0:ℝ), f s = f 0 := by
  obtain ⟨a,b,⟨t,u⟩,w⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  have d (x) (hx : x ∈ Set.Ioo a b) : HasDerivAt f 0 x := w hx
  filter_upwards [Ioo_mem_nhds t u] with s hs
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun y hy => (d y hy).differentiableAt.differentiableWithinAt)
    (fun {y} hy => (d y hy).deriv) hs ⟨t,u⟩

namespace FreeFall
variable {r : F.FreeFall p x k} {Y B Z D : ℝ → ℝ × V}

theorem Along.pair (a : r.Along Y B) (b : r.Along Z D) :
    ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt (fun t => g.tensor (Y t) (Z t))
      (g.tensor (B s) (Z s) + g.tensor (Y s) (D s)) s := by
  let Q := p.continuousTensor
  filter_upwards [a,b] with s u v
  have eq : g.tensor (B s) (Z s) + g.tensor (Y s) (D s) =
      g.tensor (B s - r.rot s (Y s)) (Z s) + g.tensor (Y s) (D s - r.rot s (Z s)) := by
    rw [map_sub,LinearMap.sub_apply,map_sub,rot]
    linarith [F.metric p (r.pos s) (r.vel s) (Y s) (Z s)]
  rw [eq]
  exact (Q.hasFDerivAt.comp_hasDerivAt s u).clm_apply v

variable (r)

theorem null (zero : g.tensor k k = 0) :
    ∀ᶠ s in 𝓝 (0:ℝ), g.tensor (r.vel s) (r.vel s) = 0 := by
  have d := r.parallel.pair r.parallel
  simp only [Pi.zero_apply,map_zero,LinearMap.zero_apply,add_zero] at d
  simpa only [r.initial,zero] using constant_near d

theorem future (one : k.1 = 1) : ∀ᶠ s in 𝓝 (0:ℝ), 0 < (r.vel s).1 :=
  r.geodesic.self_of_nhds.continuousAt.fst.eventually
    (eventually_gt_nhds (show 0 < (r.vel 0).1 by rw [r.initial,one];exact zero_lt_one))

namespace Variation
variable {r} {u : V} (A : r.Variation u)

theorem transverse_rate (h : x ∈ F.region) :
    ∀ᶠ s in 𝓝 (0:ℝ), g.tensor (A.rel s) (r.vel s) = 0 := by
  have d : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt (fun t => g.tensor (A.rel t) (r.vel t)) 0 s := by
    filter_upwards [A.force.pair r.parallel,r.inside h] with s t v
    simpa [F.end_zero p v] using t
  simpa [A.atRest] using constant_near d

theorem transverse (h : x ∈ F.region) (perp : g.dot k.2 u = 0) :
    ∀ᶠ s in 𝓝 (0:ℝ), g.tensor (A.sep s) (r.vel s) = 0 := by
  have d : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt (fun t => g.tensor (A.sep t) (r.vel t)) 0 s := by
    filter_upwards [A.speed.pair r.parallel,A.transverse_rate h] with s t v
    simpa [v] using t
  simpa [A.atOrigin,r.initial,Metric.tensor_apply,g.sym u k.2,perp] using constant_near d

end Variation
end FreeFall

end
end Radar.LocalFrame
