import DroppingClocks
import SignalLeg
import EchoTimes

/-! Two families of free clocks. Their parameters are measured
proper times and their velocities are future directed on the
entire duration used below. -/
namespace Radar.Gradiometer
noncomputable section
open Real Set Filter Topology
open Ruler
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}

def falling (r : ℝ) : Clock (curved p).frame p where
  duration := window
  interval := convex_Ioo _ _
  pos s := event e s r
  vel s := velocity e s r
  inside _ h := inside p h r
  future _ h := oriented p h r
  normalized _ h := normal p h r
  time _ h := time_rate p h r

theorem falling_free (r : ℝ) : (falling p r).Free := fun _ h => free_fall p h r

def spanTime := Ioo (-2:ℝ) 2

theorem in_ball {v : V} (hv : ‖v‖ < 2) (m : t ∈ spanTime) :
    (t,v) ∈ (curved p).region := by
  change (t,v) ∈ _root_.Metric.ball (0:W) 2
  rw [_root_.Metric.mem_ball,dist_zero_right,Prod.norm_mk,max_lt_iff,Real.norm_eq_abs]
  exact ⟨abs_lt.mpr m,hv⟩

def inertial (v : V) (hv : ‖v‖ < 2) : Clock (curved p).flat.frame p where
  duration := spanTime
  interval := convex_Ioo _ _
  pos s := (s,v)
  vel _ := (1,0)
  inside _ h := in_ball p hv h
  future _ _ := by simp [Future]
  normalized _ _ := g.clock_unit
  time s h := by
    rw [(curved p).flat.vec (in_ball p hv h)]
    change HasDerivAt (fun t => (t,v)) ((1:ℝ) • ((1,0):W)) s
    rw [one_smul]
    exact (hasDerivAt_id' s).prodMk (hasDerivAt_const _ _)

theorem inertial_free (v : V) (hv : ‖v‖ < 2) : (inertial p v hv).Free := by
  intro s h
  rw [(curved p).flat_zero p ((inertial p v hv).inside _ h),neg_zero]
  exact hasDerivAt_const _ _

theorem convex_region : Convex ℝ (curved p).region := convex_ball _ _

theorem opposite (g : Metric V) {u : V} (h : g.dot u u = 1) : g.dot (-u) (-u) = 1 := by
  simp [h]

omit [NormedSpace ℝ V] in
theorem rest_norm : ‖(0:V)‖ < 2 := by simp

include p in
theorem target_norm {d : ℝ} (h : d ∈ Ioo (0:ℝ) 1) : ‖d • e‖ < 2 := by
  rw [norm_smul,size p,Real.norm_eq_abs,abs_of_pos h.1,mul_one]
  linarith [h.2]

def waiting := inertial p 0 rest_norm

def still {d : ℝ} (h : d ∈ Ioo (0:ℝ) 1) := inertial p (d • e) (target_norm p h)

theorem same_clock : (falling p 0).pos 0 = (waiting p).pos 0 ∧
    (falling p 0).vel 0 = (waiting p).vel 0 := by
  norm_num [falling,waiting,inertial,event,velocity,X,Y,M,N,den]

end
end Radar.Gradiometer
