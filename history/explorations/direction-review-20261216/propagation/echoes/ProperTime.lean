import FlatClock

/-! The elapsed proper time on any future timelike trajectory is
bounded by that of the straight chord, with no acceleration bound. -/
namespace Radar.Gradiometer
noncomputable section
open Real Set Filter Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}
variable {p} {A : Ruler (ℝ × V)} (C : Clock A.flat.frame p) {s : ℝ}

theorem Clock.strict (i : s ∈ C.duration) (j : t ∈ C.duration) (h : s < t) :
    ‖(C.pos t - C.pos s).2‖ < (C.pos t - C.pos s).1 := by
  let z := C.pos t - C.pos s
  have m {v : V} (d : g.dot v v = 1) : g.dot v z.2 < z.1 := by
    have n : 0 < reading g v z := by
      rw [show z = C.pos t - C.pos s from rfl,map_sub]
      exact sub_pos.mpr (clock_strict C d i j h)
    simpa [reading,Metric.tensor_apply,sub_pos] using n
  change ‖z.2‖ < z.1
  by_cases k : z.2 = 0
  · simpa [k] using m p.ee
  have eq : g.dot (Metric.unit z.2) z.2 = ‖z.2‖ := by
    conv_lhs => rhs; rw [← Metric.recover z.2]
    rw [map_smul,g.dot_unit k,smul_eq_mul,mul_one]
  exact eq ▸ m (g.dot_unit k)

theorem Clock.chord (i : s ∈ C.duration) (j : t ∈ C.duration) (h : s < t) :
    (t-s)^2 ≤ g.tensor (C.pos t-C.pos s) (C.pos t-C.pos s) := by
  haveI := p.finite
  let z := C.pos t - C.pos s
  have hz : ‖z.2‖ < z.1 := C.strict i j h
  have q : 0 < g.tensor z z := by
    rw [Metric.tensor_apply,g.square]
    nlinarith [norm_nonneg z.2]
  let r := √(g.tensor z z)
  have pos : 0 < r := Real.sqrt_pos.mpr q
  have sqr : r^2 = g.tensor z z := Real.sq_sqrt q.le
  let u := r⁻¹ • z
  have f : Future u := by
    rw [Future,show u = r⁻¹ • z from rfl,Prod.smul_snd,Prod.smul_fst,norm_smul,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hz.le (by positivity)
  have d : g.tensor u u = 1 := by
    simp only [u,map_smul,LinearMap.smul_apply,smul_eq_mul,← sqr]
    field_simp
  let L := (g.tensor u).toContinuousLinearMap
  have m (v) (hv : v ∈ C.duration) :
      HasDerivAt (fun w => L (C.pos w) - w) (g.tensor u (C.vel v) - 1) v := by
    have w := C.time v hv
    rw [A.flat.vec (C.inside _ hv)] at w
    change HasDerivAt C.pos ((1:ℝ) • C.vel v) v at w
    rw [one_smul] at w
    exact (L.hasFDerivAt.comp_hasDerivAt v w).sub (hasDerivAt_id' v)
  have inc : MonotoneOn (fun w => L (C.pos w)-w) C.duration := by
    apply monotoneOn_of_deriv_nonneg C.interval
      (fun y hy => (m y hy).continuousAt.continuousWithinAt)
      (fun y hy => (m y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    intro y hy
    have a := interior_subset hy
    rw [(m y a).deriv]
    exact sub_nonneg.mpr (time_comparison f (C.future _ a) d (C.normalized _ a))
  have eq : L (C.pos t) - L (C.pos s) = r := by
    rw [← map_sub]
    change g.tensor (r⁻¹ • z) z = r
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul,← sqr]
    field_simp
  have cmp : t - s ≤ r := by linarith only [eq,inc i j h.le]
  exact (pow_le_pow_left₀ (sub_nonneg.mpr h.le) cmp 2).trans sqr.le

end
end Radar.Gradiometer
