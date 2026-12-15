import Alternating
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Coordinates are fixed. Change the metric from G to r² G.
The coordinate connection is tested by torsion and differentiation
of actual metric readings along straight lines. -/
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

def Gradient (g : Metric V) (r : (ℝ × V) → ℝ) (x b : W) :=
  0 < r x ∧ ∀ u, HasDerivAt (fun t : ℝ => r (x+t • u)) (r x * g.tensor b u) 0

def Compatible (g : Metric V) (r : (ℝ × V) → ℝ) (x : W)
    (C : (ℝ × V) → (ℝ × V) → (ℝ × V)) :=
  (∀ u v, C u v = C v u) ∧ ∀ u v w,
    HasDerivAt (fun t : ℝ => r (x+t • u)^2 * g.tensor v w)
      (r x^2 * (g.tensor (C u v) w + g.tensor v (C u w))) 0

def correction (g : Metric V) (b u v : W) :=
  g.tensor b u • v + g.tensor b v • u - g.tensor u v • b

theorem symmetry (g : Metric V) (b u v : W) :
    correction g b u v = correction g b v u := by
  rw [correction,correction,g.tensor_symm v u,add_comm]

theorem measure (g : Metric V) (b u v w : W) :
    g.tensor (correction g b u v) w + g.tensor v (correction g b u w) =
      2*g.tensor b u*g.tensor v w := by
  simp only [correction,map_sub,LinearMap.sub_apply,map_add,LinearMap.add_apply,
    map_smul,LinearMap.smul_apply,smul_eq_mul,g.tensor_symm v u,g.tensor_symm v b]
  ring

theorem Gradient.compatible (h : Gradient g r x b) : Compatible g r x (correction g b) := by
  refine ⟨symmetry g b,fun u v w => ?_⟩
  have q := ((h.2 u).pow 2).mul_const (g.tensor v w)
  simp only [zero_smul,add_zero] at q
  convert q using 1
  rw [measure]
  norm_num
  ring

theorem Gradient.pair (h : Gradient g r x b) (d : Compatible g r x C) (u v w : W) :
    g.tensor (C u v) w + g.tensor v (C u w) = 2*g.tensor b u*g.tensor v w := by
  have k := (d.2 u v w).unique (h.compatible.2 u v w)
  rw [measure] at k
  exact mul_left_cancel₀ (pow_ne_zero _ h.1.ne') k

theorem Gradient.unique (h : Gradient g r x b) (d : Compatible g r x C) :
    C = correction g b := by
  funext u v
  apply g.nondegenerate
  intro w
  have z := h.pair d u v w
  have y := h.pair d v w u
  have t := h.pair d w u v
  rw [d.1 v u] at y
  rw [d.1 w u,d.1 w v] at t
  rw [g.tensor_symm v (C u w)] at z
  rw [g.tensor_symm w (C u v),g.tensor_symm w u] at y
  rw [g.tensor_symm u (C v w)] at t
  simp only [correction,map_sub,LinearMap.sub_apply,map_add,LinearMap.add_apply,
    map_smul,LinearMap.smul_apply,smul_eq_mul]
  linarith

theorem flat_scale (g : Metric V) (x : W) : Gradient g (fun _ => 1) x 0 := by
  refine ⟨zero_lt_one,fun u => ?_⟩
  simp only [map_zero,LinearMap.zero_apply,mul_zero]
  exact hasDerivAt_const _ _

end
end Radar.Maxwell
