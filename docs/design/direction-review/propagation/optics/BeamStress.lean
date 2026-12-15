import ModeScreen
import MovingFrame

/-! Electromagnetic stress in a local orthonormal frame, with
signature +---. Compute its value from the actual field operator.
There is no separate matter distribution to fit. -/
namespace Radar.Maxwell
noncomputable section
open Filter Topology LinearMap
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x k a b : ℝ × V} {A : (ℝ × V) →ₗ[ℝ] (ℝ × V)}

open Metric
variable {s : ℝ}

/-- In frame components the contraction of the covariant two-form
with itself is minus the trace of the square of its raised operator. -/
def stress (g : Metric V) (A : (Op)) : Form (W) :=
  g.tensor.comp (A.comp A) - (trace ℝ (W) (A.comp A) / 4) • g.tensor

theorem stress_apply (t : Skew g A) (v w : W) :
    stress g A v w = -g.tensor (A v) (A w) - trace ℝ (W) (A.comp A) / 4 * g.tensor v w := by
  simp only [stress,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [t (A v)]

def flux (g : Metric V) (k : W) : Form (W) := (g.tensor k).smulRight (g.tensor k)

theorem flux_apply (g : Metric V) (k v w : W) :
    flux g k v w = g.tensor k v * g.tensor k w := rfl

def Beam (g : Metric V) (k a : W) :=
  g.tensor k k = 0 ∧ g.tensor k a = 0 ∧ g.tensor a a = -1

theorem Beam.square (n : Beam g k a) (s : ℝ) :
    let B := s • polar g k a
    B.comp B = s^2 • (g.tensor k).smulRight k := by
  have ak : g.tensor a k = 0 := (g.tensor_symm _ _).trans n.2.1
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply,LinearMap.smul_apply,polar_apply,map_smul,map_sub,
    smulRight_apply,n.1,n.2.1,n.2.2,ak]
  module

theorem Beam.energy [FiniteDimensional ℝ V] (n : Beam g k a) (s : ℝ) :
    stress g (s • polar g k a) = s^2 • flux g k := by
  rw [stress,n.square s,map_smul,trace_smulRight,n.1,smul_zero,zero_div,zero_smul]
  apply LinearMap.ext
  intro v
  simp [flux]

theorem beam_axes {e u : V} (ee : g.dot e e = 1) (eu : g.dot e u = 0) (uu : g.dot u u = 1) :
    Beam g (1,e) (0,u) := by
  simp [Beam,tensor_apply,ee,eu,uu]

end
end Radar.Maxwell
