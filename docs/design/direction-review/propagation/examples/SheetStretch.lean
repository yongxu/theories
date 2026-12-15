import SheetClass
import ChartEnergy

/-! A common dilation of phase and radius, leaving transverse
coordinates unchanged. This is an invertible event map for
any positive factor. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

def Mass.stretched (M : Mass) (c : ℝ) : Mass where
  value t := c*M.value (t/c)
  smooth := contDiff_const.mul (M.smooth.comp (contDiff_id.div_const _))

namespace Sheet
variable (S : Sheet g)

variable [FiniteDimensional ℝ V] (m : Potential)

variable {c : ℝ}

def stretch (c : ℝ) : Op := c • S.axis + S.P

omit [FiniteDimensional ℝ V] in
theorem stretch_apply (c : ℝ) (x : W) :
    S.stretch c x = c • S.axis x + S.P x := rfl

omit [FiniteDimensional ℝ V] in
theorem stretch_phase (c : ℝ) (x : W) :
    S.α (S.stretch c x) = c * S.α x := by
  simp [S.stretch_apply,S.axis_apply,S.kk,S.kl,S.kP]

omit [FiniteDimensional ℝ V] in
theorem stretch_radius (c : ℝ) (x : W) :
    S.β (S.stretch c x) = c * S.β x := by
  simp [S.stretch_apply,S.axis_apply,S.lk,S.ll,S.lP]

omit [FiniteDimensional ℝ V] in
theorem stretch_mem (u : 0 < c) (i : x ∈ S.zone) : S.stretch c x ∈ S.zone := by
  change 0 < S.β _
  rw [S.stretch_radius]
  exact mul_pos u i

omit [FiniteDimensional ℝ V] in
theorem stretch_undo (a : S.Full) (u : 0 < c) (x : W) :
    S.stretch c⁻¹ (S.stretch c x) = x := by
  have b : S.axis (S.stretch c x) = c • S.axis x := by
    rw [S.axis_apply,S.stretch_radius,S.stretch_phase,S.axis_apply,smul_add,
      smul_smul,smul_smul]
  have z : S.P (S.stretch c x) = S.P x := by
    simp [S.stretch_apply,S.axis_apply,S.pk,S.pl,S.proj]
  rw [S.stretch_apply,b,z,inv_smul_smul₀ u.ne']
  exact a x

def resize (M : Mass) (Λ : ℝ) (u : 0 < c) :
    Overlap (S.frame m) (S.frame ((M.stretched c).make (Λ/c^2))) where
  atPoint := S.stretch c
  inside _ i := S.stretch_mem u i
  smooth _ _ := (S.stretch c).toContinuousLinearMap.contDiff.contDiffAt

end Sheet
end
end Radar.Optics
