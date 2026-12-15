import Orbit

/-! Differentiate both the proper-time and the transverse
coordinate. No geodesic or focusing equation is assumed. -/
namespace Radar.Gradiometer
noncomputable section
open Real Set Filter Topology
variable {t : ℝ} (h : t ∈ window) (r : ℝ)

theorem den_time : HasDerivAt (fun s => den s r) (-sin t * cosh r) t :=
  ((hasDerivAt_cos t).mul_const (cosh r)).const_add _

theorem den_radius : HasDerivAt (den t) (cos t * sinh r) r :=
  ((hasDerivAt_cosh r).const_mul (cos t)).const_add _

include h

theorem X_time : HasDerivAt (fun s => X s r) (f t r * M t r) t := by
  have d := (live h r).ne'
  convert ((hasDerivAt_sin t).const_mul 2).fun_div (den_time r) d using 1
  unfold f M
  field_simp
  unfold den
  ring_nf
  rw [sin_sq]
  ring

theorem Y_time : HasDerivAt (fun s => Y s r) (f t r * N t r) t := by
  have d := (live h r).ne'
  convert (((hasDerivAt_cos t).const_mul 2).mul_const (sinh r)).fun_div (den_time r) d using 1
  unfold f N
  field_simp
  unfold den
  ring

theorem X_radius : HasDerivAt (X t) (f t r * (cos t * N t r)) r := by
  have d := (live h r).ne'
  convert (hasDerivAt_const r (2*sin t)).fun_div (den_radius r) d using 1
  unfold f N
  field_simp
  ring

theorem Y_radius : HasDerivAt (Y t) (f t r * (cos t * M t r)) r := by
  have d := (live h r).ne'
  convert ((hasDerivAt_sinh r).const_mul (2*cos t)).fun_div (den_radius r) d using 1
  unfold f M
  field_simp
  unfold den
  ring_nf
  rw [sinh_sq]
  ring

theorem M_time : HasDerivAt (fun s => M s r)
    (-(X t r/2 - (X t r*M t r - Y t r*N t r)/2 * M t r)) t := by
  have d := (live h r).ne'
  rw [coupling h r]
  convert ((hasDerivAt_cos t).add_const (cosh r)).fun_div (den_time r) d using 1
  unfold X M
  field_simp
  ring

theorem N_time : HasDerivAt (fun s => N s r)
    (-(Y t r/2 - (X t r*M t r - Y t r*N t r)/2 * N t r)) t := by
  have d := (live h r).ne'
  rw [coupling h r]
  convert ((hasDerivAt_sin t).neg.mul_const (sinh r)).fun_div (den_time r) d using 1
  unfold Y N
  rw [Pi.neg_apply]
  field_simp
  ring

end
end Radar.Gradiometer
