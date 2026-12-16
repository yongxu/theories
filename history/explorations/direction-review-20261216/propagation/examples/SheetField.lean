import SheetConnection

/-! The direction and amplitude of a plane-fronted expanding
pulse in the physical coframe. Compute both covariant derivatives. -/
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

variable (m : Potential) (q : (ℝ × V) → ℝ)

def arm (x : W) := q x • S.a
def emitter := wave g (fun _ => S.k) (S.arm q)
def L (x : W) := S.b m x • S.α.smulRight S.k + S.δ x • S.P

theorem L_apply (x v : W) :
    S.L m x v = (S.b m x * S.α v) • S.k + S.δ x • S.P v := by
  rw [← smul_smul]
  rfl

theorem Ωk (x v : W) : S.Ω m x v S.k = S.L m x v := by
  rw [Ω,S.turn_apply,S.R_apply,S.h_sym v S.k,S.h_k,S.kk,S.lk,S.L_apply]
  simp

theorem Ωa (x v : W) : S.Ω m x v S.a = -(S.pol v • S.Z m x) := by
  rw [Ω,S.turn_apply,S.R_apply,S.h_sym v S.a,S.h_a,S.ka,S.la]
  simp

variable [FiniteDimensional ℝ V]

theorem direction_cov (x : W) : Cov (S.frame m) (S.Ω m x) x (fun _ => S.k) (S.L m x) := by
  refine ⟨differentiableAt_const _,fun u => ?_⟩
  simp [LocalFrame.D,S.Ωk]

def dq (x : W) := ((fderiv ℝ q x).comp ((S.frame m).vec x)).toLinearMap
def M (x : W) := (S.dq m q x).smulRight S.a - q x • S.pol.smulRight (S.Z m x)

theorem M_apply (x v : W) :
    S.M m q x v = S.dq m q x v • S.a - (q x * S.pol v) • S.Z m x := by
  rw [← smul_smul]
  rfl

theorem amplitude_cov (t : DifferentiableAt ℝ q x) :
    Cov (S.frame m) (S.Ω m x) x (S.arm q) (S.M m q x) := by
  have a : DifferentiableAt ℝ (S.arm q) x := t.smul_const S.a
  refine ⟨a,fun v => ?_⟩
  have i : (S.frame m).D v (S.arm q) x = S.dq m q x v • S.a :=
    (S.point m a v).unique ((S.point m t v).smul_const S.a)
  rw [S.M_apply,i]
  have e : S.Ω m x v (S.arm q x) = q x • S.Ω m x v S.a := by
    apply g.nondegenerate
    intro z
    rw [map_smul g.tensor,LinearMap.smul_apply,smul_eq_mul,S.lowered,S.lowered,arm]
    simp only [map_smul,smul_eq_mul]
    ring
  rw [e,S.Ωa]
  module

end Sheet
end
end Radar.Optics
