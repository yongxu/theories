import MatchedVacua
import FirstReturn

/-! In a flat patch an arbitrary free clock has constant velocity.
No alignment or relative rest with another clock is required. -/
namespace Radar.Gradiometer
noncomputable section
open Real Set Filter Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}
variable {p} {A : Ruler (ℝ × V)} (C : Clock A.flat.frame p)

private theorem fixed {I : Set ℝ} (cv : Convex ℝ I) {c : ℝ → W}
    (d : ∀ s ∈ I, HasDerivAt c 0 s) {r s : ℝ} (a : r ∈ I) (b : s ∈ I) :
    c s = c r := by
  have m := cv.norm_image_sub_le_of_norm_deriv_le (f := c) (C := 0)
    (fun y hy => (d y hy).differentiableAt) (fun y hy => by rw [(d y hy).deriv,norm_zero]) a b
  simpa [sub_eq_zero] using m

theorem Clock.displacement (f : C.Free) {r s : ℝ}
    (i : r ∈ C.duration) (a : s ∈ C.duration) (h : t ∈ C.duration) :
    C.pos t - C.pos s = (t-s) • C.vel r := by
  have rest (y) (hy : y ∈ C.duration) : HasDerivAt C.vel 0 y := by
    have a := f _ hy
    rwa [A.flat_zero p (C.inside _ hy),neg_zero] at a
  have d (y) (hy : y ∈ C.duration) : HasDerivAt C.pos (C.vel r) y := by
    have j := C.time _ hy
    rw [A.flat.vec (C.inside _ hy),fixed C.interval rest i hy] at j
    simpa only [Ruler.flat,one_smul] using j
  have z (y) (hy : y ∈ C.duration) :
      HasDerivAt (fun v => C.pos v - v • C.vel r) 0 y := by
    simpa using (d y hy).sub ((hasDerivAt_id' y).smul_const (C.vel r))
  have step : C.pos t - t • C.vel r = C.pos s - s • C.vel r := fixed C.interval z a h
  rw [sub_smul,sub_eq_iff_eq_add.mp step]
  abel

theorem bound (g : Metric V) (u v : V) : g.dot u v ≤ ‖u‖ * ‖v‖ := by
  by_cases n : u = 0
  · simp [n]
  have j := mul_le_mul_of_nonneg_left (g.cauchy_unit (g.dot_unit n) v) (norm_nonneg u)
  conv_lhs => rw [← Metric.recover u]
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
  exact j

theorem time_comparison {u v : W} (fu : Future u) (fv : Future v)
    (a : g.tensor u u = 1) (b : g.tensor v v = 1) : 1 ≤ g.tensor u v := by
  have h : 0 ≤ u.1 := (norm_nonneg _).trans fu
  have k : 0 ≤ v.1 := (norm_nonneg _).trans fv
  have d : (u.1*v.1)^2 - (1 + ‖u.2‖*‖v.2‖)^2 = (‖u.2‖ - ‖v.2‖)^2 := by
    rw [Metric.tensor_apply,g.square] at a b
    rw [mul_pow,show u.1^2 = 1 + ‖u.2‖^2 by nlinarith,show v.1^2 = 1 + ‖v.2‖^2 by nlinarith]
    ring
  have m : 1 + ‖u.2‖*‖v.2‖ ≤ u.1*v.1 := by
    nlinarith only [d,sq_nonneg (‖u.2‖ - ‖v.2‖),mul_nonneg h k]
  rw [Metric.tensor_apply]
  linarith only [m,bound g u.2 v.2]

end
end Radar.Gradiometer
