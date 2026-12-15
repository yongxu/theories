import Orbit
import MatchedVacua

/-! A synchronous radial sheet in the curved example. Clock and
spatial unit vectors are expressed in the same moving frame as
the curvature calculation. -/
namespace Radar.Gradiometer
noncomputable section
open Real Set Filter Topology
open Ruler
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}

def event (e : V) (t r : ℝ) : W := (X t r,Y t r • e)
def velocity (e : V) (t r : ℝ) : W := (M t r,N t r • e)
def radial (e : V) (t r : ℝ) : W := (N t r,M t r • e)

variable (h : t ∈ window) (r : ℝ)

include p in
theorem size : ‖e‖ = 1 := by
  have a := p.ee
  rw [g.square] at a
  nlinarith [norm_nonneg e]

include h in
theorem inside : event e t r ∈ (curved p).region := by
  change event e t r ∈ _root_.Metric.ball (0:W) 2
  rw [_root_.Metric.mem_ball,dist_zero_right,event,Prod.norm_mk,norm_smul,
    size p,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff]
  exact bounds h r

include p in
theorem pair (x y z w : ℝ) :
    g.tensor (x,y • e) (z,w • e) = x*z-y*w := by
  simp [Metric.tensor_apply,map_smul,LinearMap.smul_apply,p.ee,mul_comm]

include h

theorem rate : (curved p).rate (event e t r) = f t r := by
  rw [curved_rate,event,pair p,ruler h]

include p in
theorem normal : g.tensor (velocity e t r) (velocity e t r) = 1 := by
  rw [velocity,pair p,← sq,← sq,unit h]

include p in
theorem oriented : Future (velocity e t r) := by
  rw [g.future_iff]
  have a := cos_pos_of_mem_Ioo h
  have b := cosh_pos r
  have c := live h r
  exact ⟨(div_pos (add_pos a b) c).le,zero_le_one.trans (normal p h r).ge⟩

include p in
theorem across : g.tensor (radial e t r) (radial e t r) = -1 := by
  rw [radial,pair p,← sq,← sq]
  linarith [unit h r]

omit h in
include p in
theorem orthogonal : g.tensor (velocity e t r) (radial e t r) = 0 := by
  rw [velocity,radial,pair p]
  ring

include p in
theorem identifies {s u : ℝ} (hs : s ∈ window)
    (eq : event e t r = event e s u) : t = s ∧ r = u := by
  have z := congrArg (curved p).rate eq
  rw [rate p h,rate p hs] at z
  have k : 0 < f t r := div_pos zero_lt_two (live h r)
  have ft : X t r = X s u := congrArg Prod.fst eq
  have fr : Y t r = Y s u := by
    simpa [event,p.ee] using congrArg (fun v => g.dot e v.2) eq
  have uX (x y : ℝ) : X x y = f x y * sin x := by unfold X f; ring
  rw [uX,uX,← z] at ft
  have same := strictMonoOn_sin.injOn (Ioo_subset_Icc_self h) (Ioo_subset_Icc_self hs)
    (mul_left_cancel₀ k.ne' ft)
  subst s
  have uY (x y : ℝ) : Y x y = f x y * cos x * sinh y := by unfold Y f; ring
  rw [uY,uY,← z] at fr
  exact ⟨rfl,sinh_injective (mul_left_cancel₀ (mul_pos k (cos_pos_of_mem_Ioo h)).ne' fr)⟩

end
end Radar.Gradiometer
