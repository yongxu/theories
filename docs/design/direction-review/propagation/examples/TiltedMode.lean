import CurvedPulse
import BeamStress

/-! Differentiate the null two-form on the new side.
The contribution parallel to the ray cancels exactly. What
remains is in the kernel of both Maxwell symbols. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace SideWave

def rayRate (g : Metric V) (k : W) (c : ℝ) : Op :=
  c • (g.tensor k).smulRight k

def armRate (g : Metric V) (k a : W) (m n : ℝ) : Op :=
  m • (g.tensor k).smulRight a + n • (g.tensor a).smulRight k

theorem symbol_eq (k a : W) (r c m n : ℝ) :
    Cone.change g k (r • a) (rayRate g k c) (armRate g k a m n) =
      symbol g k (polar g k ((m+r*c) • a)) := by
  funext v
  apply LinearMap.ext
  intro u
  rw [Cone.variation]
  simp only [symbol,rayRate,armRate,LinearMap.add_apply,LinearMap.smul_apply,
    smulRight_apply,polar_apply,map_add,map_smul,smul_eq_mul]
  module

variable [FiniteDimensional ℝ V]

theorem no_current {k a : ℝ × V} (b : Beam g k a) (r c m n : ℝ) :
    let P := Cone.change g k (r • a) (rayRate g k c) (armRate g k a m n)
    Closed g P ∧ Silent P := by
  rw [symbol_eq]
  refine ⟨polar_closed _ _ _,(transverse (polar_skew _ _ _)).mpr ?_⟩
  rw [polar_apply,b.1,zero_smul,map_smul,LinearMap.smul_apply,g.tensor_symm a k,
    b.2.1,smul_zero,zero_smul,sub_zero]

end SideWave
end
end Radar.Optics
