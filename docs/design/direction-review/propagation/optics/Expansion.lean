import StraightRay

/-! Physical transverse expansion includes the change of clock
scale. Adding any multiple of the light vector to its derivative
has no effect on these perpendicular readings. -/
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

open Metric
def drift (L : (Op)) : End V := (LinearMap.snd ℝ ℝ V).comp (L.comp (LinearMap.inr ℝ ℝ V))

def expansion (g : Metric V) (b k : W) (L : (Op)) : End V :=
  drift L + g.tensor b k • LinearMap.id

omit [FiniteDimensional ℝ V] in
theorem expansion_apply (g : Metric V) (b k : W) (L : (Op)) (v : V) :
    expansion g b k L v = (L (0,v)).2 + g.tensor b k • v := rfl

omit [FiniteDimensional ℝ V] in
theorem measured (g : Metric V) (b k : W) (L : (Op)) (v w : V)
    (vside : g.dot k.2 v = 0) (wside : g.dot k.2 w = 0) (c : ℝ) :
    g.dot w (expansion g b k L v) =
      -g.tensor (L (0,v) + correction g b (0,v) k + c • k) (0,w) := by
  simp only [expansion_apply,correction,map_add,map_sub,map_smul,
    LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  simp [Metric.tensor_apply,g.sym v k.2,g.sym v w,g.sym w (L (0,v)).2,vside,wside]
  exact add_comm _ _

namespace Front
variable (t : Front g F x K L)
include t

theorem drift_trace : trace ℝ V (drift L) = trace ℝ (W) L := by
  let H := (LinearMap.snd ℝ ℝ V).comp L
  have eq : (LinearMap.inr ℝ ℝ V).comp H = L := by
    exact LinearMap.ext fun v => Prod.ext (t.zero v).symm rfl
  change trace ℝ V (H.comp (LinearMap.inr ℝ ℝ V)) = _
  rw [trace_comp_comm',eq]

omit t in
theorem mean_trace (g : Metric V) (b k : W) (L : (Op)) :
    trace ℝ V (expansion g b k L) =
      trace ℝ V (drift L) + g.tensor b k * Module.finrank ℝ V := by
  rw [expansion,map_add,map_smul,trace_id,smul_eq_mul]

theorem remove_axis (b : W) :
    let e := (K x).2
    let U := expansion g b (K x) L
    trace ℝ V U - g.dot e (U e) =
      trace ℝ (W) L + ((Module.finrank ℝ (W) : ℝ)-2)*g.tensor b (K x) := by
  dsimp only
  rw [mean_trace,t.drift_trace,expansion_apply,map_add,t.sideways,map_smul,
    t.speed,smul_eq_mul,Module.finrank_prod,Module.finrank_self,Nat.cast_add,Nat.cast_one]
  ring

theorem axes :
    (F x O).1 = 0 ∧ (F x O).2 ≠ 0 ∧ g.dot (K x).2 (F x O).2 = 0 := by
  have q : (F x O).1 = 0 := (clock_form g _).symm.trans (t.here.2.2.1.diagonal _)
  have z := t.here.negative t.live
  rw [Metric.tensor_apply,q,zero_mul] at z
  refine ⟨q,fun h => ?_,?_⟩
  · simp [h] at z
  simpa [Metric.tensor_apply,q,g.sym (F x O).2] using t.here.cross O

theorem half (m : FreeAt g r F x) (d : Gradient g r x b) :
    let e := (K x).2
    let v := (F x O).2
    let U := expansion g b (K x) L
    2*g.dot v (U v) = (trace ℝ V U - g.dot e (U e))*g.dot v v := by
  dsimp only
  rw [t.remove_axis b,expansion_apply,map_add,map_smul,smul_eq_mul]
  have z := t.optical m d (v := F x O) ((g.tensor_symm _ _).trans (t.here.cross O))
  have e : F x O = (0,(F x O).2) := Prod.ext t.axes.1 rfl
  rw [g.tensor_symm (L _),e] at z
  simp only [Metric.tensor_apply,zero_mul,zero_sub] at z ⊢
  linear_combination -z

end Front

end
end Radar.Maxwell
