import OpticalLaw

/-! The local ray direction cannot be turning along itself.
The conformal connection can still change its parametrization. -/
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
variable (t : Front g F x K L)
include t

theorem straight (m : FreeAt g r F x) (d : Gradient g r x b) : L (K x) = 0 := by
  let a := F x O
  let k := K x
  have h : g.tensor k a = 0 := (g.tensor_symm _ _).trans (t.here.cross _)
  have ax : g.tensor a (L k) = 0 := by
    have j := t.optical m d t.here.2.1
    rw [t.transverse_rate,t.here.cross,mul_zero,zero_add] at j
    exact j
  obtain ⟨P,p,c,_⟩ := rules m d
  have aa : g.tensor a a < 0 := t.here.negative t.live
  have w (v : W) (s : g.tensor k v = 0) : g.tensor (L k) v = 0 := by
    have i := c k a v
    rw [t.cross_rate p a s,t.skew p v k a,t.cross_rate p v h,
      t.polarization p k a,h,show g.tensor (L k) a = 0 from (g.tensor_symm _ _).trans ax] at i
    simp only [zero_smul,zero_add,neg_zero,sub_eq_neg_add,map_add,map_neg,
      LinearMap.add_apply,LinearMap.neg_apply,map_smul,LinearMap.smul_apply,
      smul_eq_mul,show g.tensor (K x) v = 0 from s,mul_zero,add_zero] at i
    exact (mul_eq_zero.mp (neg_eq_zero.mp i)).resolve_left aa.ne
  apply g.nondegenerate
  intro v
  have j := w (v-g.tensor k v • O) (by
    rw [map_sub,map_smul,smul_eq_mul,show g.tensor k O = 1 from t.here.1,mul_one,sub_self])
  rw [map_sub,map_smul,smul_eq_mul,show g.tensor (L k) O = 0 from t.normal_rate k,
    mul_zero,sub_zero] at j
  exact j.trans (by simp)

omit t [FiniteDimensional ℝ V] in
theorem clock_form (g : Metric V) (v : W) : g.tensor v O = v.1 := by simp [Metric.tensor_apply]

theorem one : (K x).1 = 1 := by rw [← clock_form g]; exact t.here.1

theorem zero (v : W) : (L v).1 = 0 := by rw [← clock_form g]; exact t.normal_rate v

theorem speed : g.dot (K x).2 (K x).2 = 1 := by
  have m := t.here.2.1
  rw [Metric.tensor_apply,t.one,one_mul] at m
  exact (sub_eq_zero.mp m).symm

theorem sideways (v : W) : g.dot (K x).2 (L v).2 = 0 := by
  have m := t.transverse_rate v
  simpa [Metric.tensor_apply,t.zero,g.sym (L v).2] using m

end Front

end
end Radar.Maxwell
