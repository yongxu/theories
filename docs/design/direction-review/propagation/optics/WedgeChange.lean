import RadialFront

/-! Differentiate the wedge of the two normals. The trace
tests the source. Symmetry in each of the two differentiated
normals makes the alternating sum vanish. -/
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

variable {L M : (ℝ × V) →ₗ[ℝ] (ℝ × V)}
def change (g : Metric V) (k a : W) (L M : (Op)) (v : W) :=
  ((g.tensor v).comp L).smulRight a + g.tensor k v • M -
    (((g.tensor v).comp M).smulRight k + g.tensor a v • L)

theorem variation (g : Metric V) (k a : W) (L M : (Op)) (v u : W) :
    change g k a L M v u = g.tensor (L u) v • a + g.tensor k v • M u -
      (g.tensor (M u) v • k + g.tensor a v • L u) := by
  simp only [change,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    smulRight_apply,comp_apply,g.tensor_symm v]

theorem derivative [FiniteDimensional ℝ V] {A K : (ℝ × V) → ℝ × V}
    (d : ∀ u, HasDerivAt (fun z : ℝ => K (x+z • u)) (L u) 0)
    (m : ∀ u, HasDerivAt (fun z : ℝ => A (x+z • u)) (M u) 0) :
    Partial (fun y => Maxwell.polar g (K y) (A y)) x (change g (K x) (A x) L M) := by
  intro u v
  have p := (inner_rate g (d u) (hasDerivAt_const 0 v)).smul (m u)
  have q := (inner_rate g (m u) (hasDerivAt_const 0 v)).smul (d u)
  rw [variation,add_comm (g.tensor (L u) v • _),add_comm (g.tensor (M u) v • _)]
  simpa only [zero_smul,add_zero,map_zero] using p.sub q

theorem closed (k a : W) (s : ∀ u v, g.tensor (L u) v = g.tensor u (L v))
    (z : ∀ u v, g.tensor (M u) v = g.tensor u (M v)) :
    Closed g (change g k a L M) := by
  intro u v w
  have m (x y : W) : g.tensor (M x) y = g.tensor (M y) x := (z _ _).trans (g.tensor_symm _ _)
  have l (x y : W) : g.tensor (L x) y = g.tensor (L y) x := (s _ _).trans (g.tensor_symm _ _)
  simp only [variation,map_sub,map_add,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,m v u,m w u,m w v,l v u,l w u,l w v]
  ring

variable [FiniteDimensional ℝ V]

theorem divergence (g : Metric V) (k a : W) (L M : (Op)) (v : W) :
    trace ℝ (W) (change g k a L M v) =
      g.tensor v (L a) + g.tensor k v * trace ℝ (W) M -
        (g.tensor v (M k) + g.tensor a v * trace ℝ (W) L) := by
  rw [change,map_sub,map_add,map_add,trace_smulRight,trace_smulRight,map_smul,map_smul,
    comp_apply,comp_apply]
  rfl

end Cone
end
end Radar.Maxwell
