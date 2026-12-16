import FrontRates

/-! Two independent readings of the derivative of the electric
vector along the ray. One comes from closure and one from the
source. Keep every transverse test direction, not only the
current direction of polarization. -/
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

variable [FiniteDimensional ℝ V] {K : (ℝ × V) → ℝ × V} {L : (ℝ × V) →ₗ[ℝ] (ℝ × V)}
local notation "O" => ((1,0) : ℝ × V)

namespace Front
variable (t : Front g F x K L) (p : Partial F x P)
include t

theorem at_side {v : W} (h : g.tensor (K x) v = 0) :
    F x v = -g.tensor (F x O) v • K x := by
  rw [t.here.value v,h,zero_smul,zero_sub,neg_smul]

include p

theorem cross_rate (u : W) {v : W} (h : g.tensor (K x) v = 0) :
    g.tensor (P v u) (K x) = 0 := by
  rw [t.orthogonal p,t.at_side h,map_smul,LinearMap.smul_apply,
    g.tensor_symm (K x),t.transverse_rate,smul_zero,neg_zero]

theorem closed_rate (c : Closed g P) {v : W} (h : g.tensor (K x) v = 0) :
    g.tensor (P O (K x)) v = -g.tensor (F x O) (L v) := by
  have m := c (K x) O v
  rw [t.cross_rate p O h,t.skew p v (K x) O,t.orthogonal p,neg_neg,add_zero] at m
  exact eq_neg_of_add_eq_zero_left m

theorem side_trace {v : W} (h : g.tensor (K x) v = 0) :
    trace ℝ (W) (P v) = g.tensor (L (F x O)) v - g.tensor (P O (K x)) v
      - g.tensor (F x O) v * trace ℝ (W) L := by
  have f : P v = ((g.tensor v).comp L).smulRight (F x O) -
      (((g.tensor v).comp (P O)).smulRight (K x) + g.tensor (F x O) v • L) := by
    apply LinearMap.ext
    intro u
    rw [t.polarization p,h,zero_smul,add_zero]
    simp only [LinearMap.sub_apply,LinearMap.add_apply,smulRight_apply,comp_apply,
      LinearMap.smul_apply,g.tensor_symm v]
  rw [f,map_sub,map_add,trace_smulRight,trace_smulRight,map_smul,
    comp_apply,comp_apply,smul_eq_mul,g.tensor_symm v,g.tensor_symm v (P O _)]
  ring

omit p in
theorem optical (m : FreeAt g r F x) (d : Gradient g r x b)
    {v : W} (h : g.tensor (K x) v = 0) :
    g.tensor (L (F x O)) v + g.tensor (F x O) (L v) =
      (trace ℝ (W) L + ((Module.finrank ℝ (W) : ℝ)-4) * g.tensor b (K x)) *
        g.tensor (F x O) v := by
  obtain ⟨Q,a,c,w⟩ := rules m d
  have i := w v
  rw [t.side_trace a h,t.closed_rate a c h,t.at_side h,map_smul,smul_eq_mul] at i
  linear_combination i

end Front

end
end Radar.Maxwell
