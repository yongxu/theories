import SheetOperator
import SheetPulse

/-! Compute all terms for arbitrary potential and arbitrary
expansion rank. The contraction is geometric on the open half
plane, where curvature_eq identifies the radial operator. -/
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

theorem trace_Q (x : W) : trace ℝ (W) (S.Q m x) = 2*S.cross m x := by
  simp only [Q,map_add,map_smul,axis,trace_smulRight,S.kk,S.lk,S.kl,smul_eq_mul]
  ring

omit [FiniteDimensional ℝ V] in
theorem QP (x v : W) :
    S.Q₀ m x (S.P v) = -(2*S.weight m x) • S.P v := by
  rw [Q₀,LinearMap.sub_apply,LinearMap.smul_apply,S.Q_apply,S.axis_apply,S.kP,S.lP,S.proj]
  simp

omit [FiniteDimensional ℝ V] in
theorem H_Q (x v w : W) : S.H w (S.Q m x v) = 0 := by
  rw [S.h_sym,S.Q_apply,S.axis_apply]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,S.h_k,S.h_l,smul_zero,add_zero]

def ric (x v w : W) := trace ℝ (W) (S.radial m x v w)

def beamRic (x : W) := S.active * S.J m x
def baseRic (x : W) := S.bb m x + S.active * S.cross m x
def sideRic (x : W) := 2*(S.cross m x - (S.active-1)*S.weight m x)

theorem contracted (x v w : W) :
    S.ric m x v w = S.beamRic m x * S.α v * S.α w +
      S.baseRic m x * (S.α v*S.β w + S.β v*S.α w) + S.sideRic m x*S.H v w := by
  rw [ric,radial,map_sub,map_add,map_sub,map_add,map_smul,trace_smulRight,map_smul,
    trace_smulRight,map_smul,S.trace_Q,trace_smulRight,S.H_Q]
  rw [comp_apply,S.QP,S.read_zero,S.turn_apply]
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,S.kl,S.lk,S.kk,S.ll,
    smul_eq_mul,g.tensor_symm w (S.P v),S.h_apply,beamRic,baseRic,sideRic,active]
  ring

def raisedRic (x : W) :=
  S.beamRic m x • S.α.smulRight S.k + S.baseRic m x • S.axis + S.sideRic m x • S.P

theorem scalar (x : W) :
    trace ℝ (W) (S.raisedRic m x) = 2*S.baseRic m x + S.active*S.sideRic m x := by
  simp only [raisedRic,map_add,map_smul,axis,trace_smulRight,S.kk,S.kl,S.lk,smul_eq_mul,active]
  ring

theorem lower_Ric (x v w : W) : g.tensor (S.raisedRic m x v) w = S.ric m x v w := by
  rw [S.contracted]
  simp only [raisedRic,LinearMap.add_apply,LinearMap.smul_apply,smulRight_apply,S.axis_apply,
    map_add,map_smul,smul_eq_mul,S.h_apply,α,β]
  ring

end Sheet
end
end Radar.Optics
