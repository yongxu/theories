import EndDerivative

/-! Raise the first index of the measured derivative.
Metric compatibility makes each infinitesimal rotation
linear. The connection contributes a commutator to the rate. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Source
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {F : LocalFrame U (ℝ × V)} {z : U}
  {Ω : (ℝ × V) → (ℝ × V) → (ℝ × V)}
  {A B : (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {H : U → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {P : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

variable [FiniteDimensional ℝ V]
local notation "COp" => (ℝ × V) →L[ℝ] (ℝ × V)

def rotation (h : Levi F g z Ω) (u : W) : Op where
  toFun := Ω u
  map_add' := by
    intro v w
    apply g.nondegenerate
    intro i
    have m := h.metric u (v+w) i
    simp only [map_add,LinearMap.add_apply] at m ⊢
    linarith only [m,h.metric u v i,h.metric u w i]
  map_smul' := by
    intro a v
    apply g.nondegenerate
    intro i
    have m := h.metric u (a • v) i
    simp only [map_smul,LinearMap.smul_apply,RingHom.id_apply,smul_eq_mul] at m ⊢
    linear_combination m - a * h.metric u v i

def Change (F : LocalFrame U (ℝ × V)) (Ω : W → W → W) (z : U)
    (H : U → (Op)) (P : W → (Op)) :=
  ∀ u v, P v u = F.D u (fun y => H y v) z + Ω u (H z v) - H z (Ω u v)

theorem raise (l : Levi F g z Ω) (h : Columns H z) :
    Read F Ω g z H P ↔ Change F Ω z H P := by
  have e (u v w : W) : F.D u (fun y => g.tensor (H y v) w) z =
      g.tensor (F.D u (fun y => H y v) z) w := by
    rw [LocalFrame.D,(slot g (h v) w).fderiv,g.tensor_symm _ w]
    rfl
  constructor
  · intro m u v
    apply g.nondegenerate
    intro w
    rw [m,e,map_sub,LinearMap.sub_apply,map_add,LinearMap.add_apply]
    linarith only [l.metric u (H z v) w]
  intro m u v w
  rw [m,e,map_sub,LinearMap.sub_apply,map_add,LinearMap.add_apply]
  linarith only [l.metric u (H z v) w]

theorem through_trace (l : Levi F g z Ω) (h : Columns H z)
    (m : Change F Ω z H P) (b : ∀ v, B v = P v u) :
    F.D u (fun y => trace ℝ (W) (H y)) z = trace ℝ (W) B := by
  have e : B = (F.D u (onFrame H) z).toLinearMap +
      (rotation l u).comp (H z) - (H z).comp (rotation l u) := by
    apply LinearMap.ext
    intro v
    rw [b,m,column F h]
    rfl
  rw [e,scalar_rate F h,map_sub,map_add,trace_comp_comm' (rotation l u) (H z)]
  ring

end Source
end
end Radar.Optics
