import FrameBracket
import MetricResolution

/-! A varying orthonormal frame and the measured cone with its
clock suffice. Construct the unique torsion-free metric connection,
without choosing connection coefficients as further inputs. -/
namespace Radar.LocalFrame
noncomputable section
open scoped ContDiff
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable (F : LocalFrame U (ℝ × V)) {g : Metric V} {P : Sort*} [Metric.Resolves g P] (p : P)

def koszul (g : Metric V) (x : U) (u v w : W) :=
  (g.tensor (F.bracket x u v) w - g.tensor (F.bracket x v w) u +
    g.tensor (F.bracket x w u) v) / 2

def lowerForm (g : Metric V) (x : U) (u v : W) : (W) →ₗ[ℝ] ℝ where
  toFun := F.koszul g x u v
  map_add' y z := by
    simp only [koszul,bracket_add,bracket_add_right,map_add,LinearMap.add_apply]
    ring
  map_smul' r y := by
    simp only [koszul,bracket_smul,bracket_smul_right,map_smul,LinearMap.smul_apply,
      smul_eq_mul,RingHom.id_apply]
    ring

def coeff (x : U) (u v : W) :=
  (Metric.Resolves.data p).raise (F.koszul g x u v)

include p in
theorem coeff_eq (x : U) (u v w : W) :
    g.tensor (F.coeff p x u v) w = F.koszul g x u v w :=
  (Metric.Resolves.data p).lower (F.lowerForm g x u v) w

def connection (x : U) : (W) →ₗ[ℝ] (W) →ₗ[ℝ] W :=
  LinearMap.mk₂ ℝ (F.coeff p x)
    (by
      intro u v w
      apply g.nondegenerate
      intro y
      rw [map_add,LinearMap.add_apply,F.coeff_eq p,F.coeff_eq p,F.coeff_eq p]
      simp only [koszul,bracket_add,bracket_add_right,map_add,LinearMap.add_apply]
      ring)
    (by
      intro r u w
      apply g.nondegenerate
      intro y
      rw [map_smul,LinearMap.smul_apply,F.coeff_eq p,F.coeff_eq p]
      simp only [koszul,bracket_smul,bracket_smul_right,map_smul,LinearMap.smul_apply,smul_eq_mul]
      ring)
    (by
      intro u v w
      apply g.nondegenerate
      intro y
      rw [map_add,LinearMap.add_apply,F.coeff_eq p,F.coeff_eq p,F.coeff_eq p]
      simp only [koszul,bracket_add,bracket_add_right,map_add,LinearMap.add_apply]
      ring)
    (by
      intro r u w
      apply g.nondegenerate
      intro y
      rw [map_smul,LinearMap.smul_apply,F.coeff_eq p,F.coeff_eq p]
      simp only [koszul,bracket_smul,bracket_smul_right,map_smul,LinearMap.smul_apply,smul_eq_mul]
      ring)

theorem connection_eq (x : U) (u v w : W) :
    g.tensor (F.connection p x u v) w = F.koszul g x u v w := F.coeff_eq p x u v w

theorem compatible (x : U) (u v w : W) :
    g.tensor (F.connection p x u v) w + g.tensor v (F.connection p x u w) = 0 := by
  rw [g.tensor_symm v,F.connection_eq,F.connection_eq,koszul,koszul,
    F.bracket_skew x u w,F.bracket_skew x w v,F.bracket_skew x v u]
  simp only [map_neg,LinearMap.neg_apply]
  ring

theorem torsion_free (x : U) (u v : W) :
    F.connection p x u v - F.connection p x v u = F.bracket x u v := by
  apply g.nondegenerate
  intro w
  rw [map_sub,LinearMap.sub_apply,F.connection_eq,F.connection_eq,koszul,koszul,
    F.bracket_skew x v u,F.bracket_skew x u w,F.bracket_skew x w v]
  simp only [map_neg,LinearMap.neg_apply]
  ring

theorem unique_connection (x : U) (A : (W) →ₗ[ℝ] (W) →ₗ[ℝ] W)
    (metric : ∀ u v w, g.tensor (A u v) w + g.tensor v (A u w) = 0)
    (torsion : ∀ u v, A u v - A v u = F.bracket x u v) :
    A = F.connection p x := by
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  apply g.nondegenerate
  intro w
  have m (r s t : W) := metric r s t
  simp_rw [show ∀ r s t, g.tensor s (A r t) = g.tensor (A r t) s from
    fun _ _ _ => g.tensor_symm _ _] at m
  rw [F.connection_eq,koszul,← torsion,← torsion,← torsion]
  simp only [map_sub,LinearMap.sub_apply]
  linarith [m u v w,m v u w,m w u v]

end
end Radar.LocalFrame
