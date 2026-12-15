import NullSheet

/-! A smooth potential on the half plane. Both partial derivatives
are computed from the actual function. There is no radial power law. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace PotentialData

def du (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) := fderiv ℝ F z (1,0)
def dr (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) := fderiv ℝ F z (0,1)

theorem split (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) (s t : ℝ) :
    fderiv ℝ F z (s,t) = du F z * s + dr F z * t := by
  have i : (s,t) = s • ((1,0) : ℝ × ℝ) + t • ((0,1) : ℝ × ℝ) := by
    simp [Prod.smul_mk,Prod.mk_add_mk]
  rw [i,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,du,dr,mul_comm s,mul_comm t]

theorem section_deriv {F : ℝ × ℝ → ℝ} {s t : ℝ} (hi : DifferentiableAt ℝ F (s,t)) :
    HasDerivAt (fun x => F (x,t)) (du F (s,t)) s ∧
    HasDerivAt (fun y => F (s,y)) (dr F (s,t)) t := by
  exact ⟨hi.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s t)),
    hi.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id' t))⟩

end PotentialData

structure Potential where
  value : ℝ × ℝ → ℝ
  smooth : ∀ z, 0 < z.2 → ContDiffAt ℝ ∞ value z

open PotentialData
theorem Potential.smooth_b (m : Potential) {z : ℝ × ℝ} (h : 0 < z.2) :
    ContDiffAt ℝ ∞ (dr m.value) z :=
  ((m.smooth z h).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

end
end Radar.Optics
