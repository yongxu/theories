import Boosts
import Mathlib.Tactic.FieldSimp

/-! Single-axis experiments. Two transverse reflections are an allowed
change of frame. There is no assumption of a preferred transverse axis
or a predetermined number of coordinates. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Metric V)

def unit (x : V) := (‖x‖)⁻¹ • x

theorem dot_unit {x : V} (n : x ≠ 0) : g.dot (unit x) (unit x) = 1 := by
  have p := norm_ne_zero_iff.mpr n
  simp only [unit,map_smul,LinearMap.smul_apply,smul_eq_mul,g.square]
  field_simp

theorem recover (x : V) : ‖x‖ • unit x = x := by
  by_cases eq : x = 0
  · simp [eq,unit]
  · rw [unit,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr eq),one_smul]

theorem unit_normal {u v : V} (p : g.dot u v = 0) : g.dot (unit u) v = 0 := by
  rw [unit,map_smul,LinearMap.smul_apply,p,smul_zero]

theorem unit_right {u v : V} (p : g.dot u v = 0) : g.dot u (unit v) = 0 := by
  rw [unit,map_smul,p,smul_zero]

def residual (u v : V) := v - g.dot u v • u

theorem ortho {u : V} (p : g.dot u u = 1) (v : V) : g.dot u (g.residual u v) = 0 := by
  rw [residual,map_sub,map_smul,smul_eq_mul,p,mul_one,sub_self]

/-- Mirror with normal u. Actual uses have dot u u = 1. -/
def mirror (u : V) : V →ₗ[ℝ] V where
  toFun x := x - (2*g.dot u x) • u
  map_add' x y := by rw [map_add]; module
  map_smul' c x := by rw [map_smul,smul_eq_mul,RingHom.id_apply]; module

theorem mirror_apply (u x : V) : g.mirror u x = x - (2*g.dot u x) • u := rfl

theorem fixed {u x : V} (a : g.dot u x = 0) : g.mirror u x = x := by
  rw [mirror_apply,a,mul_zero,zero_smul,sub_zero]

theorem reversed {u : V} (a : g.dot u u = 1) : g.mirror u u = -u := by
  rw [mirror_apply,a]; module

theorem twice {u : V} (a : g.dot u u = 1) (x : V) : g.mirror u (g.mirror u x) = x := by
  rw [mirror_apply,mirror_apply,map_sub,map_smul,smul_eq_mul,a]
  module

theorem isometry {u : V} (a : g.dot u u = 1) (x y : V) :
    g.dot (g.mirror u x) (g.mirror u y) = g.dot x y := by
  simp only [mirror_apply,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul,g.sym x u,a]
  ring

/-- Any finite product of pairs of transverse mirrors, including the
empty one. A single reflection is not included as a generator. -/
inductive Turn (g : Metric V) (e : V) : (V →ₗ[ℝ] V) → Prop
  | still : Turn g e LinearMap.id
  | pair {R : V →ₗ[ℝ] V} (r : Turn g e R) (u v : V)
      (un : g.dot u u = 1) (vn : g.dot v v = 1)
      (ue : g.dot u e = 0) (ve : g.dot v e = 0) :
      Turn g e ((g.mirror v).comp ((g.mirror u).comp R))

variable {g} {e : V} {R : V →ₗ[ℝ] V}

theorem Turn.preserves (r : g.Turn e R) (x y : V) : g.dot (R x) (R y) = g.dot x y := by
  induction r with
  | still => rfl
  | pair _ _ _ un vn _ _ ih =>
    simp only [LinearMap.comp_apply,g.isometry vn,g.isometry un,ih]

theorem Turn.axis (r : g.Turn e R) : R e = e := by
  induction r with
  | still => rfl
  | pair _ _ _ _ _ ue ve ih => simp only [LinearMap.comp_apply,ih,g.fixed ue,g.fixed ve]

theorem Turn.length (r : g.Turn e R) (x : V) : ‖R x‖ = ‖x‖ := by
  have b := r.preserves x x
  rw [g.square,g.square] at b
  nlinarith [norm_nonneg x,norm_nonneg (R x)]

end
end Radar.Metric
