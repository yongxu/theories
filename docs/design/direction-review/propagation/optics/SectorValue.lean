import TurningField

/-! Evaluate the outgoing field on the selected line of
stations. On this line it never vanishes, at any retarded time. -/
namespace Radar.Maxwell
noncomputable section
open Filter Topology LinearMap
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x k a b : ℝ × V} {A : (ℝ × V) →ₗ[ℝ] (ℝ × V)}

variable {r : (ℝ × V) → ℝ} {F : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {C : (ℝ × V) → (ℝ × V) → (ℝ × V)}
  {P Q : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

namespace Cone
open Metric Set
local notation "O" => ((1,0) : ℝ × V)
variable {e p q : V} {t T : ℝ}

theorem plane_size (ee : g.dot e e = 1) (s t : ℝ) :
    coord g e (event e s t) = t := by simp [coord,event,ee]

theorem plane_unit (ee : g.dot e e = 1) : ‖e‖ = 1 := by
  rw [g.square] at ee
  nlinarith [norm_nonneg e]

theorem phase_value (ee : g.dot e e = 1) (s : ℝ) (h : 0 < t) :
    stamp (event e s t) = s := by
  rw [stamp,event_radius e (plane_unit ee) h]
  simp [event]

theorem arm_value (ee : g.dot e e = 1) (ep : g.dot e p = 0) (s : ℝ) (h : 0 < t) :
    tangent g e p (event e s t) = t⁻¹ • ((0,p):W) := by
  have z : coord g p (event e s t) = 0 := by simp [coord,event,g.sym p e,ep]
  rw [tangent,lengthSq,swirl,z,plane_size ee]
  simp only [zero_pow (by decide : 2 ≠ 0),add_zero,zero_smul,sub_zero,smul_smul]
  congr 1
  have n := h.ne'
  field_simp

theorem electric (ee : g.dot e e = 1) (ep : g.dot e p = 0) (s : ℝ) (h : 0 < t) :
    wave g e p (event e s t) O = t⁻¹ • ((0,p):W) := by
  rw [wave,arm_value ee ep s h,polar_apply,event_ray e (plane_unit ee) h,paired]
  simp [Metric.tensor_apply]

def sweep (p q : V) (s : ℝ) := (1-s) • p + s • q

variable (tri : g.Triad e p q)
include tri

theorem around (s : ℝ) (h : 0 < t) :
    field g e p q (event e s t) O = t⁻¹ • ((0,sweep p q s):W) := by
  rw [field,Pi.add_apply,LinearMap.add_apply,weight,weight,LinearMap.smul_apply,
    LinearMap.smul_apply,electric tri.ee tri.ea s h,electric tri.ee tri.eb s h,
    phase_value tri.ee s h]
  apply Prod.ext
  · simp
  simp only [Prod.snd_add,Prod.smul_snd,sweep]
  module

theorem distinct (s : ℝ) : sweep p q s ≠ 0 := by
  intro z
  have v := congrArg (g.dot p) z
  have w := congrArg (g.dot q) z
  simp [sweep,tri.aa,tri.bb,tri.ab,g.sym q p] at v w
  linarith

theorem present (s : ℝ) (h : 0 < t) : field g e p q (event e s t) ≠ 0 := by
  intro z
  have m := around tri s h
  rw [z,LinearMap.zero_apply] at m
  apply distinct tri s
  exact congrArg Prod.snd ((smul_eq_zero.mp m.symm).resolve_left (inv_ne_zero h.ne'))

variable [FiniteDimensional ℝ V] (m : Admissible g r)
include m

theorem clear (s : ℝ) (h : 0 < t) : Clear g r (field g e p q) (event e s t) := by
  have k := event_radius e (plane_unit tri.ee) h s
  obtain ⟨b,d,_⟩ := m _ (norm_ne_zero_iff.mp (k.trans_ne h.ne'))
  exact ⟨sector tri m ((plane_size tri.ee s t).trans_ne h.ne'),present tri s h,b,d⟩

theorem run (S : ℝ) (h : 0 < t) (T : ℝ) : band g r (field g e p q) e t T S :=
  fun s _ _ i => clear tri m s (h.trans_le i.1)

end Cone
end
end Radar.Maxwell
