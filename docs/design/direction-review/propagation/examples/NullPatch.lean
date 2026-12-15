import PotentialData

/-! An expanding null coordinate patch. The region, coframe, metric,
and transverse scaling allow arbitrary dependence of the potential
on phase and radius. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

structure Drive where
  value : ℝ → ℝ
  smooth : ContDiff ℝ ∞ value

namespace Sheet
variable (S : Sheet g)

variable [FiniteDimensional ℝ V] (m : Potential)
open PotentialData

def zone : Set (W) := {x | 0 < S.β x}
def δ (x : W) := (S.β x)⁻¹
def coord (x : W) := (S.α x,S.β x)
def B (x : W) := m.value (S.coord x)
def b (x : W) := dr m.value (S.coord x)
def bb (x : W) := dr (dr m.value) (S.coord x)
def c (x : W) := -(S.δ x) * S.B m x
def J (x : W) := du m.value (S.coord x) * S.δ x

theorem alpha_smooth : ContDiff ℝ ∞ S.α := S.α.toContinuousLinearMap.contDiff
theorem beta_smooth : ContDiff ℝ ∞ S.β := S.β.toContinuousLinearMap.contDiff
theorem open_zone : IsOpen S.zone := isOpen_lt continuous_const S.beta_smooth.continuous
omit [FiniteDimensional ℝ V] in
theorem positive (h : x ∈ S.zone) : 0 < S.δ x := inv_pos.mpr h

theorem delta_smooth (h : x ∈ S.zone) : ContDiffAt ℝ ∞ S.δ x :=
  S.beta_smooth.contDiffAt.inv (show 0 < S.β x from h).ne'

theorem B_smooth (h : x ∈ S.zone) : ContDiffAt ℝ ∞ (S.B m) x :=
  (m.smooth (S.coord x) h).comp x (S.alpha_smooth.prodMk S.beta_smooth).contDiffAt

theorem b_smooth (h : x ∈ S.zone) : ContDiffAt ℝ ∞ (S.b m) x :=
  (m.smooth_b (z := S.coord x) h).comp x (S.alpha_smooth.prodMk S.beta_smooth).contDiffAt

def direct (x : W) : (W) →L[ℝ] (W) :=
  ContinuousLinearMap.id ℝ (W) - S.B m x • (S.α.smulRight S.k).toContinuousLinearMap +
    (S.δ x-1) • S.P.toContinuousLinearMap

def inverse (x : W) : (W) →L[ℝ] (W) :=
  ContinuousLinearMap.id ℝ (W) + S.B m x • (S.α.smulRight S.k).toContinuousLinearMap +
    (S.β x-1) • S.P.toContinuousLinearMap

theorem direct_apply (x v : W) :
    S.direct m x v = v - (S.B m x * S.α v) • S.k + (S.δ x-1) • S.P v := by
  rw [← smul_smul]
  rfl

theorem inverse_apply (x v : W) :
    S.inverse m x v = v + (S.B m x * S.α v) • S.k + (S.β x-1) • S.P v := by
  rw [← smul_smul]
  rfl

omit [FiniteDimensional ℝ V] in
theorem cancels (h : x ∈ S.zone) : S.β x * S.δ x = 1 := mul_inv_cancel₀ (show 0 < S.β x from h).ne'

theorem direct_inverse (h : x ∈ S.zone) (v : W) :
    S.direct m x (S.inverse m x v) = v := by
  rw [S.direct_apply,S.inverse_apply]
  simp only [map_add,map_smul,S.kk,S.kP,S.pk,S.proj,smul_eq_mul,mul_zero,add_zero,smul_zero]
  have t : S.δ x * S.β x = 1 := (mul_comm _ _).trans (S.cancels h)
  linear_combination (norm := module) t • (S.P v)

theorem inverse_direct (h : x ∈ S.zone) (v : W) :
    S.inverse m x (S.direct m x v) = v := by
  rw [S.inverse_apply,S.direct_apply]
  simp only [map_add,map_sub,map_smul,S.kk,S.kP,S.pk,S.proj,smul_eq_mul,mul_zero,add_zero,sub_zero,smul_zero]
  linear_combination (norm := module) (S.cancels h) • (S.P v)

end Sheet
end
end Radar.Optics
