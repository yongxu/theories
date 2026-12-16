import PushSignal

/-! In an open patch the first reception on a clock already
running is necessarily null separated. All relayed paths count. -/
namespace Radar.Gradiometer
noncomputable section
open Real Set Filter Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}
variable {A : Ruler (ℝ × V)} {x y : ℝ × V}

include p in
theorem needed (path : LocalFrame.Joined A.region (A.frame.causal g) x y) :
    Future (y-x) := by
  have a {v : V} (m : g.dot v v = 1) : g.dot v (y-x).2 ≤ (y-x).1 := by
    have h : 0 ≤ reading g v (y-x) := by
      rw [map_sub]
      exact sub_nonneg.mpr (increases p m path)
    simpa [reading,Metric.tensor_apply,sub_nonneg] using h
  unfold Future
  by_cases z : (y-x).2 = 0
  · simpa [z] using a p.ee
  have j := a (g.dot_unit z)
  have eq : g.dot (Metric.unit (y-x).2) (y-x).2 = ‖(y-x).2‖ := by
    conv_lhs => rhs; rw [← Metric.recover (y-x).2]
    rw [map_smul,g.dot_unit z,smul_eq_mul,mul_one]
  rwa [eq] at j

variable {p} {s : ℝ} {C : Clock A.frame p}

theorem First.boundary (f : First x C t)
    (on : s ∈ C.duration) (st : s < t) :
    g.tensor (C.pos t-x) (C.pos t-x) = 0 := by
  have u := needed p (A := A) f.2.1
  change ‖(C.pos t-x).2‖ ≤ (C.pos t-x).1 at u
  have eq : ‖(C.pos t-x).2‖ = (C.pos t-x).1 := by
    by_contra a
    have ne := (C.time t f.1).continuousAt.eventually
      (interior_path (A := A) f.2.1 (C.inside _ f.1) (lt_of_le_of_ne u a))
    obtain ⟨r,⟨m,n⟩,k⟩ := ((show ∀ᶠ r in 𝓝[<] t, r ∈ Ioo s t from Ioo_mem_nhdsLT st).and
      (ne.filter_mono nhdsWithin_le_nhds)).exists
    have j := (convex_iff_ordConnected.mp C.interval).out on f.1
      (show r ∈ Icc s t from ⟨m.le,n.le⟩)
    exact f.2.2 _ j n k
  rw [Metric.tensor_apply,g.square,eq,sq,sub_self]

end
end Radar.Gradiometer
