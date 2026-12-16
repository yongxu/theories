import WedgeChange
import Derivations

/-! Equal fractional changes in every transverse separation.
No coordinates, preferred transverse basis or transverse dimension
are used in the hypothesis. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {k l a u v : ℝ × V} {L M : (ℝ × V) →ₗ[ℝ] (ℝ × V)} {θ : ℝ}

def Round (g : Metric V) (k : W) (L : Op) (θ : ℝ) :=
  ∀ v, g.tensor k v = 0 → g.tensor (L v) v = θ * g.tensor v v

variable (unit : g.tensor k l = 1) (s : ∀ v w, g.tensor (L v) w = g.tensor v (L w))
  (n : g.tensor k k = 0) (m : L k = 0) (h : Round g k L θ)
include unit h s

theorem direction (d : g.tensor k v = 0) :
    ∃ c : ℝ, L v = θ • v + c • k := by
  have e (w) (q : g.tensor k w = 0) : g.tensor (L v) w = θ*g.tensor v w := by
    have r := h (v+w) (by rw [map_add,d,q,add_zero])
    simp only [map_add,LinearMap.add_apply] at r
    rw [s w v,g.tensor_symm w (L v),g.tensor_symm w v,h v d,h w q] at r
    linarith
  refine ⟨g.tensor (L v) l - θ*g.tensor v l, ?_⟩
  apply g.nondegenerate
  intro w
  have i := e (w - g.tensor k w • l) (by rw [map_sub,map_smul,smul_eq_mul,unit,mul_one,sub_self])
  simp only [map_sub,map_smul,smul_eq_mul] at i
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  linear_combination i

theorem decompose :
    let B := L - θ • (LinearMap.id : Op)
    B = ((g.tensor l).comp B).smulRight k +
      (g.tensor k).smulRight (B l - g.tensor l (B l) • k) := by
  dsimp only
  apply LinearMap.ext
  intro v
  obtain ⟨c,q⟩ := direction unit s h
    (v := v - g.tensor k v • l) (by rw [map_sub,map_smul,smul_eq_mul,unit,mul_one,sub_self])
  have r := congrArg (g.tensor l) q
  simp only [map_sub,map_smul,map_add,smul_eq_mul,g.tensor_symm l k,unit] at r
  simp only [map_sub,map_smul] at q
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
    smulRight_apply,comp_apply,map_sub,map_smul,smul_eq_mul]
  have eq : g.tensor l (L v) = c + g.tensor k v * g.tensor l (L l) +
      θ * (g.tensor l v - g.tensor k v*g.tensor l l) := by linarith
  rw [eq]
  linear_combination (norm := module) q

include n m in
theorem transverse_trace [FiniteDimensional ℝ V] :
    trace ℝ (W) L = ((Module.finrank ℝ (W) : ℝ) - 2)*θ := by
  have eq := congrArg (trace ℝ (W)) (decompose unit s h)
  have t : g.tensor k (L l) = 0 := by rw [← s,m,map_zero,LinearMap.zero_apply]
  simp only [map_add,map_sub,map_smul,trace_smulRight,comp_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,LinearMap.id_apply,smul_eq_mul,trace_id,m,map_zero,n,t,
    g.tensor_symm l k,unit] at eq
  linarith

end
end Radar.Optics
