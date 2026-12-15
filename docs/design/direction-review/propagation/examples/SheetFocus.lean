import SheetCompass
import SheetEinstein

/-! Two components of the curvature measured against an
arbitrary vector field value. Their difference detects the
longitudinal part even in a dark region. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Sheet
variable (S : Sheet g)

variable [FiniteDimensional ℝ V] (m : Potential)

variable {e a b : V} (p : g.Basis3 e a b)

theorem axial (i : x ∈ S.zone) (v : W) :
    S.α ((S.frame m).riem p x S.k S.l v) = -S.bb m x * S.α v := by
  change g.tensor S.k _ = _
  rw [g.tensor_symm,S.match_riem m p i,S.tidal_reading m i,S.h_sym v S.k]
  simp only [S.kk,S.kl,S.lk,S.ll,S.h_k,S.h_l]
  ring

theorem lateral (i : x ∈ S.zone) (v : W) :
    S.pol ((S.frame m).riem p x S.k S.a v) = S.cross m x * S.α v := by
  change g.tensor S.a _ = _
  rw [g.tensor_symm,S.match_riem m p i,S.tidal_reading m i,S.h_sym v S.k]
  simp only [S.kk,S.ka,S.lk,S.la,S.h_k,S.h_a,S.aa,Q₀,LinearMap.sub_apply,
    LinearMap.smul_apply,S.Q_apply,S.axis_apply,S.pk,smul_zero,zero_smul,one_smul,
    add_zero,zero_add,sub_zero,mul_zero,zero_mul,map_smul,smul_eq_mul,
    show g.tensor S.k S.a = 0 from S.ka]
  change _ = _ * g.tensor S.k v
  ring

end Sheet
end
end Radar.Optics
