import PencilField
import FromEnergy

/-! Normalize the changing ray by the clock. At the launch
event the derivative of its normalization vanishes. The wave is
pure radiation throughout a neighbourhood, not just at launch. -/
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
variable {l : ℝ × V}

def aim (g : Metric V) (k l a x : W) :=
  (g.tensor (sheet g k l a x) O)⁻¹ • sheet g k l a x

def bend (g : Metric V) (a : W) := -(g.tensor a).smulRight a

omit [FiniteDimensional ℝ V] in
theorem origin_sheet (g : Metric V) (k l a : W) :
    sheet g k l a 0 = k ∧ tangent g l a 0 = a ∧ depth g l 0 = 1 := by
  simp [sheet,tangent,depth,widening,sliding,slope]

omit [FiniteDimensional ℝ V] in
theorem sheet_rate (g : Metric V) (k l a u : W) :
    HasDerivAt (fun t : ℝ => sheet g k l a (0+t • u)) (bend g a u) 0 := by
  have p : 0 < depth g l 0 := by simp [depth]
  have j := slope_rate p a u
  have z := ((hasDerivAt_const 0 k).add (j.smul_const a)).add
    (((j.pow 2).div_const 2).smul_const l)
  convert z using 1
  simp [slope,depth,tangent,sliding,bend]

theorem aim_rate (v : g.tensor k O = 1) (w : g.tensor a O = 0) (l u : W) :
    HasDerivAt (fun t : ℝ => aim g k l a (0+t • u)) (bend g a u) 0 := by
  have h := sheet_rate g k l a u
  have j := ((inner_rate g h (hasDerivAt_const 0 O)).inv
    (by simp [(origin_sheet g k l a).1,v])).smul h
  convert j using 1
  simp [bend,(origin_sheet g k l a).1,w,v]

namespace Pencil
variable (p : Pencil g k l a) (v : g.tensor k (1,0) = 1) (w : g.tensor a (1,0) = 0)
include v w

omit [FiniteDimensional ℝ V] in
theorem start : fan g k l a 0 O = a := by
  have j := origin_sheet g k l a
  rw [fan,j.1,j.2.1,j.2.2,inv_one,one_smul,polar_apply,v,w,one_smul,zero_smul,sub_zero]

include p
omit [FiniteDimensional ℝ V] in
theorem present : fan g k l a 0 ≠ 0 := by
  intro z
  have b := start (l := l) v w
  rw [z,LinearMap.zero_apply] at b
  have m := p.beam.2.2
  simp [← b] at m

theorem pure (x : W) (u : g.tensor l O = 1/2) :
    Along g (aim g k l a x) (fan g k l a x) := by
  have d : g.tensor (sheet g k l a x) O ≠ 0 := by
    simp only [sheet,widening,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
      smul_eq_mul,v,w,u]
    nlinarith [sq_nonneg (slope g l a x)]
  have z := (p.move x).beam
  rw [aim,fan]
  refine ⟨by rw [map_smul,LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ d],
    by simp [z.1],?_⟩
  have f : Mode g ((g.tensor (sheet g k l a x) O)⁻¹ • sheet g k l a x)
      (polar g (sheet g k l a x) (tangent g l a x)) := by
    have t := polar_mode (g := g) (k := (g.tensor (sheet g k l a x) O)⁻¹ • sheet g k l a x)
      (a := tangent g l a x) (by simp [z.1]) (by simp [g.tensor_symm _ (sheet _ _ _ _ _),z.2.1])
    rw [polar_ray] at t
    simpa only [smul_inv_smul₀ d] using t.scale (g.tensor (sheet g k l a x) O)
  exact f.scale _

end Pencil
end
end Radar.Maxwell
