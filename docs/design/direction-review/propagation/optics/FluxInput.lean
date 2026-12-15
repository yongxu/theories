import FreeFall

/-! A moving source evaluated on a moving direction. Componentwise
differentiability of the source implies the local continuity needed
by the heat integral. -/
namespace Radar.LocalFrame
noncomputable section
open Filter Topology
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {g : Metric V} {e a b : V} {p : g.Basis3 e a b}
  {x : U} {k : ℝ × V}

theorem _root_.Radar.Metric.Basis3.eval_continuous (p : g.Basis3 e a b)
    {A : ℝ → (ℝ × V) →ₗ[ℝ] ℝ} {y : ℝ → ℝ × V} {s : ℝ}
    (d : ∀ w, ContinuousAt (fun t => A t w) s) (c : ContinuousAt y s) :
    ContinuousAt (fun t => A t (y t)) s := by
  haveI := p.finite
  have coord (v : V) : ContinuousAt (fun t => g.dot v (y t).2) s :=
    (g.dot v).toContinuousLinearMap.continuous.continuousAt.comp c.snd
  have eq (t : ℝ) : A t (y t) = (y t).1 * A t (1,0) + g.dot e (y t).2 * A t (0,e) +
      g.dot a (y t).2 * A t (0,a) + g.dot b (y t).2 * A t (0,b) := by
    conv_lhs => rw [p.expand_four (y t)]
    simp only [map_add,map_smul,smul_eq_mul]
  simp_rw [eq]
  exact (((c.fst.mul (d _)).add ((coord e).mul (d _))).add
    ((coord a).mul (d _))).add ((coord b).mul (d _))

namespace FreeFall
variable (r : F.FreeFall p x k) (T : Field U V)

def stress (s : ℝ) := T (r.pos s) (r.vel s) (r.vel s)

theorem source : r.stress T 0 = T x k k := by rw [stress,r.start,r.initial]

variable {T}

theorem regular (h : x ∈ F.region) (smooth : (F.patch p).Smooth T) :
    ∀ᶠ s in 𝓝 (0:ℝ), ContinuousAt (r.stress T) s := by
  filter_upwards [r.inside h,r.moves,r.geodesic] with s m u v
  apply p.eval_continuous (A := fun t => T (r.pos t) (r.vel t)) _ v.continuousAt
  intro w
  apply p.eval_continuous (A := fun t => (T (r.pos t)).flip w) _ v.continuousAt
  intro z
  exact (smooth (r.pos s) m z w).continuousAt.comp u.continuousAt

end FreeFall

end
end Radar.LocalFrame
