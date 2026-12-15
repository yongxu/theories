import FreeField

/-! Calculate the change in the measured derivatives, without
assuming a formula for the transformed source. The five terms
come from differentiating the raised index and changing the
connection on each of the two slots. -/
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

def extra (g : Metric V) (b : W) (A : (Op)) (v : W) : (Op) :=
  (-2:ℝ) • (g.tensor b).smulRight (A v)
  + g.tensor b (A v) • LinearMap.id - (g.tensor (A v)).smulRight b
  - g.tensor b v • A + (g.tensor v).smulRight (A b)

theorem extra_apply (g : Metric V) (b : W) (A : (Op)) (v u : W) :
    extra g b A v u = (-2*g.tensor b u) • (A v)
       + correction g b u (A v) - A (correction g b u v) := by
  simp only [extra,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.smulRight_apply,LinearMap.id_apply,correction,map_add,map_sub,map_smul,
    g.tensor_symm (A v) u,g.tensor_symm v u]
  module

def revised (g : Metric V) (b : W) (s : ℝ) (A : (Op)) (P : (ℝ × V) → (Op))
    (v : W) : (Op) :=
  (s^2)⁻¹ • (P v + extra g b A v)

theorem Partial.revise (p : Partial F x P) (h : Gradient g r x b) :
    Data g r F x (revised g b (r x) (F x) P) := by
  refine ⟨_,h.compatible,fun u v => ?_⟩
  have q := (h.inverse_rate u).smul (p u v)
  simp only [zero_smul,add_zero] at q
  change HasDerivAt (fun t : ℝ => (r (x+t • u)^2)⁻¹ • F (x+t • u) v) _ 0
  convert q using 1
  rw [revised,LinearMap.smul_apply,LinearMap.add_apply,extra_apply]
  simp only [raised,LinearMap.smul_apply,correction,map_smul,smul_eq_mul]
  module

theorem extra_pairing (g : Metric V) (b : W) (A : (Op)) (u v w : W) :
    g.tensor (extra g b A v u) w =
      -g.tensor (A (correction g b u v)) w - g.tensor (A v) (correction g b u w) := by
  rw [extra_apply,map_sub,LinearMap.sub_apply,map_add,LinearMap.add_apply,map_smul,
    LinearMap.smul_apply,smul_eq_mul]
  linarith [measure g b u (A v) w]

theorem extra_closed (b : W) (h : Skew g A) :
    Closed g (extra g b A) := by
  intro u v w
  rw [extra_pairing,extra_pairing,extra_pairing,
    symmetry g b v u,symmetry g b w v,symmetry g b w u,
    h.swap v,h.swap w,h.swap u]
  ring

theorem revised_closed (b : W) (h : Skew g A) (s : ℝ) (p : Closed g P) :
    Closed g (revised g b s A P) := by
  intro u v w
  simp only [revised,LinearMap.smul_apply,LinearMap.add_apply,map_smul,map_add,smul_eq_mul]
  have t := extra_closed b h u v w
  linear_combination (s^2)⁻¹ * p u v w + (s^2)⁻¹ * t

end
end Radar.Maxwell
