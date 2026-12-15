import OrbitRates
import RadialSheet

/-! The parameter t is proper time for every particle. The
coordinate curves solve the geodesic equation on the full
experiment window. Constant-time cuts are orthogonal to the
particle velocities. -/
namespace Radar.Gradiometer
noncomputable section
open Real Set Filter Topology
open Ruler
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}
variable (h : t ∈ window) (r : ℝ)
include h

theorem time_rate : HasDerivAt (fun s => event e s r)
    ((curved p).frame.vec (event e t r) (velocity e t r)) t := by
  rw [(curved p).vec (inside p h r),rate p h r]
  convert (X_time h r).prodMk ((Y_time h r).smul_const e) using 1
  apply Prod.ext
  · rfl
  · exact (mul_smul _ _ _).symm

theorem cross_rate : HasDerivAt (event e t)
    ((curved p).frame.vec (event e t r) (cos t • radial e t r)) r := by
  rw [(curved p).vec (inside p h r),rate p h r]
  convert (X_radius h r).prodMk ((Y_radius h r).smul_const e) using 1
  apply Prod.ext
  · rfl
  · change f t r • cos t • M t r • e = (f t r * (cos t * M t r)) • e
    rw [mul_smul,mul_smul]

theorem free_fall : HasDerivAt (fun s => velocity e s r)
    (-(curved p).frame.omega p (event e t r) (velocity e t r) (velocity e t r)) t := by
  rw [curved_omega p (inside p h r),normal p h r]
  have a : g.tensor (event e t r) (velocity e t r) =
      X t r * M t r - Y t r * N t r := pair p _ _ _ _
  rw [a]
  convert (M_time h r).prodMk ((N_time h r).smul_const e) using 1
  apply Prod.ext
  · simp only [event,velocity,Prod.fst_neg,Prod.fst_sub,Prod.smul_fst,smul_eq_mul]
    ring
  · simp only [event,velocity,Prod.snd_neg,Prod.snd_sub,Prod.smul_snd]
    module

theorem space_like :
    (curved p).frame.metricAt g (event e t r) (deriv (event e t) r) (deriv (event e t) r) =
      -(cos t)^2 := by
  rw [(cross_rate p h r).deriv,LocalFrame.metric_read,LocalFrame.retract]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,across p h r]
  ring

theorem synchronous :
    (curved p).frame.metricAt g (event e t r)
      (deriv (fun s => event e s r) t) (deriv (event e t) r) = 0 := by
  rw [(cross_rate p h r).deriv,(time_rate p h r).deriv,LocalFrame.metric_read,
    LocalFrame.retract,LocalFrame.retract,map_smul,orthogonal p r,smul_zero]

end
end Radar.Gradiometer
