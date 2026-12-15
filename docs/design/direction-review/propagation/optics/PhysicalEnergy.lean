import FromEnergy

/-! Use coordinate displacements or unit-frame components for
the same stress measurement. Renormalizing the null generator
scales all transverse rates together. -/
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

open Metric

def coordinateStress (g : Metric V) (r : (ℝ × V) → ℝ) (F : (ℝ × V) → (Op)) (x : W)
    (v w : W) :=
  let B := raised r F x
  (-(r x)^2) * g.tensor (B v) (B w) -
    trace ℝ (W) (B.comp B) / 4 * ((r x)^2 * g.tensor v w)

theorem physical (h : 0 < r x) (a : Skew g (F x)) (v w : W) :
    coordinateStress g r F x ((r x)⁻¹ • v) ((r x)⁻¹ • w) =
      stress g (raised r F x) v w := by
  have z : Skew g (raised r F x) := a.scale _
  rw [coordinateStress,stress_apply z]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  have p := h.ne'
  field_simp

theorem flux_iff [FiniteDimensional ℝ V] (h : 0 < r x) (a : Skew g (F x))
    (u : g.tensor k (1,0) = 1) (n : g.tensor k k = 0) :
    coordinateStress g r F x ((r x)⁻¹ • ((1,0) : W)) ((r x)⁻¹ • k) = 0 ↔ Along g k (F x) := by
  rw [physical h a,actual_flux h a u n]

theorem generator_scale (g : Metric V) (b k : W) (L : (Op)) (z : (ℝ × V) →ₗ[ℝ] ℝ)
    (c : ℝ) (v w : V) (perp : g.dot k.2 w = 0) :
    g.dot w (expansion g b (c • k) (c • L + z.smulRight k) v) =
      c * g.dot w (expansion g b k L v) := by
  simp only [expansion_apply,Prod.smul_snd,Prod.snd_add,LinearMap.add_apply,
    LinearMap.smul_apply,smulRight_apply,map_add,map_smul,smul_eq_mul,g.sym w k.2,perp]
  ring

theorem unchanged (g : Metric V) (e u : V) (U : End V) {c : ℝ} (h : c ≠ 0) :
    g.HalfBound e u (c • U) ↔ g.HalfBound e u U := by
  simp only [HalfBound,LinearMap.smul_apply,map_smul,smul_eq_mul,mul_div_mul_left _ _ h]

end
end Radar.Maxwell
