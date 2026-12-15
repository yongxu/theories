import SlabTime

/-! Solve for a freely falling clock or a charged reflector
in the same fixed electromagnetic two-form. The null phase is
a parameter used to prove the prediction, never a clock input. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {s r z t w : ℝ}
  (p : g.Basis3 e a b) (d : s^2 = 1)
local notation "K" => ((1,e) : ℝ × V)
local notation "A" => ((0,a) : ℝ × V)

def shift (s z r : ℝ) := (elapsed s r-r)/2 + z^2*r^3/6
def lift (s z r : ℝ) := (length s r ^ 2 - 1 + z^2*r^2)/2

def point (e a : V) (s z r : ℝ) : W :=
  r • O + shift s z r • (1,e) + (z*r^2/2) • ((0,a) : W)

def tangent (e a : V) (s z r : ℝ) : W :=
  O + lift s z r • (1,e) + (z*r) • ((0,a) : W)

def speed (e a : V) (s z r : ℝ) : W :=
  (length s r)⁻¹ • tangent e a s z r

theorem starts (e a : V) (s z : ℝ) : point e a s z 0 = 0 := by
  simp [point,shift,elapsed]

theorem rests (e a : V) (s z : ℝ) : speed e a s z 0 = O := by
  simp [speed,tangent,lift,length]

include p

theorem phase (s z r : ℝ) : g.tensor K (point e a s z r) = r := by
  have k := beam_axes p.ee p.ea p.aa
  simp only [point,map_add,map_smul,smul_eq_mul,k.1,k.2.1,mul_zero,add_zero]
  simp [Metric.tensor_apply]

theorem inside (s z : ℝ) (i : r ∈ slab) : point e a s z r ∈ interval g K := by
  simp only [interval,mem_inter_iff,mem_setOf_eq,phase p]
  exact i

theorem axis (s z r : ℝ) : g.tensor K (tangent e a s z r) = 1 := by
  have k := beam_axes p.ee p.ea p.aa
  simp only [tangent,map_add,map_smul,smul_eq_mul,k.1,k.2.1,mul_zero,add_zero]
  simp [Metric.tensor_apply]

theorem sideways (s z r : ℝ) : g.tensor A (tangent e a s z r) = -(z*r) := by
  have k := beam_axes p.ee p.ea p.aa
  have h : g.tensor A K = 0 := (g.tensor_symm _ _).trans k.2.1
  simp only [tangent,map_add,map_smul,smul_eq_mul,h,k.2.2]
  simp [Metric.tensor_apply]

theorem norm (s z r : ℝ) :
    g.tensor (tangent e a s z r) (tangent e a s z r) = length s r ^ 2 := by
  have o : g.tensor O (tangent e a s z r) = 1 + lift s z r := by
    simp [tangent,Metric.tensor_apply]
  set v := tangent e a s z r
  change g.tensor (O + lift s z r • K + (z*r) • A) v = _
  rw [map_add g.tensor,map_add g.tensor,map_smul g.tensor,map_smul g.tensor]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [show g.tensor O v = _ from o,show g.tensor K v = _ from axis p _ _ _,
    show g.tensor A v = _ from sideways p _ _ _]
  unfold lift
  ring

include d
variable [FiniteDimensional ℝ V]

theorem rate (z r : ℝ) : (model g K d).rate (point e a s z r) = (length s r)⁻¹ := by
  simp only [model,factor,phase p,length]

omit [FiniteDimensional ℝ V] in
theorem unit (z : ℝ) (i : r ∈ slab) :
    g.tensor (speed e a s z r) (speed e a s z r) = 1 := by
  simp only [speed,map_smul,LinearMap.smul_apply,smul_eq_mul,norm p]
  have j := (positive d i).ne'
  field_simp

end
end Radar.Radiation.Signal
