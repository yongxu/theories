import TwoStations

/-! Closure transports the entire electric vector, including
the sign of its polarization. No separate transport equation
for direction, amplitude or phase labels is assumed. -/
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

variable [FiniteDimensional ℝ V]

theorem vector_rate (h : x.2 ≠ 0) (w : Outward g r F x) (z : F x ≠ 0)
    (d : Gradient g r x b) :
    HasDerivAt (fun s : ℝ => F (x+s • ray x) O) (-‖x.2‖⁻¹ • F x O) 0 := by
  obtain ⟨P,p,c,_⟩ := rules w.here.1 d
  have m := lit_front w z (rate g h)
  have e : P O (ray x) = -‖x.2‖⁻¹ • F x O := by
    apply g.nondegenerate
    intro v
    have zero : g.tensor (P O (ray x)) O = 0 := by linarith [m.skew p (ray x) O O]
    have r : g.tensor (ray x) (v - g.tensor (ray x) v • O) = 0 := by
      rw [map_sub,map_smul,m.here.1,smul_eq_mul,mul_one,sub_self]
    have a := m.closed_rate p c r
    rw [← symmetric,right_angle m] at a
    simp only [map_sub,map_smul,LinearMap.smul_apply,smul_eq_mul,zero,
      m.here.2.2.1.diagonal,mul_zero,sub_zero] at a
    rw [a,map_smul,LinearMap.smul_apply,smul_eq_mul,neg_mul]
  rw [← e]
  exact p _ _

def event (e : V) (s t : ℝ) : W := t • ((1,e):W) + s • O

omit [FiniteDimensional ℝ V] in
theorem event_radius (e : V) (one : ‖e‖ = 1) (h : 0 < t) (s : ℝ) :
    ‖(event e s t).2‖ = t := by simp [event,norm_smul,one,abs_of_pos h]

omit [FiniteDimensional ℝ V] in
theorem event_ray (e : V) (one : ‖e‖ = 1) (h : 0 < t) (s : ℝ) :
    ray (event e s t) = (1,e) := by
  simp [event,ray,unit,norm_smul,one,abs_of_pos h,inv_smul_smul₀ h.ne']

def Clear (g : Metric V) (r : W → ℝ) (F : W → (Op)) (x : W) :=
  Outward g r F x ∧ F x ≠ 0 ∧ ∃ b, Gradient g r x b

def emitted (F : W → (Op)) (e : V) (s u : ℝ) := u • F (event e s u) O

theorem Clear.deriv {s : ℝ} (w : Clear g r F (event e s t)) (one : ‖e‖ = 1) (h : 0 < t) :
    HasDerivAt (emitted F e s) 0 t := by
  obtain ⟨m,z,b,d⟩ := w
  have u := event_radius e one h s
  have j := vector_rate (norm_ne_zero_iff.mp (u.trans_ne h.ne')) m z d
  rw [u,event_ray e one h s] at j
  let v := F (event e s t) O
  have l : HasDerivAt (fun a : ℝ => F (event e s t + a • ((1,e):W)) O) (-t⁻¹ • v)
      (t-t) := by simpa using j
  have l' := l.scomp (h := fun a : ℝ => a-t) t ((hasDerivAt_id' t).sub_const t)
  have eq (a : ℝ) : event e s t + (a-t) • ((1,e):W) = event e s a := by
    unfold event
    rw [sub_smul]
    abel
  simp only [Function.comp_def,eq,one_smul] at l'
  convert (hasDerivAt_id' t).smul l' using 1
  rw [one_smul,neg_smul,smul_neg,smul_inv_smul₀ h.ne']
  exact (neg_add_cancel v).symm

theorem transfer {s : ℝ} (one : ‖e‖ = 1) (h : 0 < t) (le : t ≤ T)
    (w : ∀ u ∈ Icc t T, Clear g r F (event e s u)) :
    emitted F e s T = emitted F e s t := by
  apply g.nondegenerate
  intro z
  rw [g.tensor_symm _ z,g.tensor_symm _ z]
  apply flat_on le (A := fun u => g.tensor z (emitted F e s u))
  intro u i
  have q := (g.tensor z).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u
    ((w u i).deriv one (h.trans_le i.1))
  simpa using q

end Cone
end
end Radar.Maxwell
