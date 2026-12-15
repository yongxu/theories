import TiltedFront

/-! A normalized null direction and a unit polarization.
The old and new rays are distinct away from the chosen center. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace SideWave
open Dark
variable (S : Sheet g) (o : ℝ × V) (d : ℝ) {e a b : V} (p : g.Basis3 e a b)

theorem beta (x : W) : S.β (K S o x) = 1 := (g.tensor_symm _ _).trans (leg S o x)

theorem split (x : W) : S.α (K S o x) = height S o x := by
  rw [K,map_sub,map_add,map_smul,S.kk,S.kl,Y,S.kP,smul_eq_mul,mul_one,zero_add,sub_zero]

theorem normal (x : W) : g.tensor (K S o x) (K S o x) = 0 := by
  rw [direction,split,beta]
  have k : g.tensor (Y S o x) S.k = 0 := (g.tensor_symm _ _).trans (S.kP _)
  have l : g.tensor (Y S o x) S.l = 0 := (g.tensor_symm _ _).trans (S.lP _)
  rw [K,map_sub,map_add,map_smul,k,l,smul_eq_mul,height]
  ring

theorem beam (x : W) : Beam g (K S o x) (E S o x) := by
  refine ⟨normal S o x,?_,?_⟩
  · rw [E,map_add,map_smul,leg,direction,S.ka,S.la,g.tensor_symm (Y S o x) S.a,Sheet.pol,
      smul_eq_mul]
    ring
  simp only [E,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    show g.tensor S.l S.l = 0 from S.ll,show g.tensor S.a S.l = 0 from S.al,
    show g.tensor S.l S.a = 0 from S.la,show g.tensor S.a S.a = -1 from S.aa]
  ring

variable [FiniteDimensional ℝ V]

theorem y_smooth : ContDiff ℝ ∞ (Y S o) :=
  S.P.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)

include p in
theorem h_smooth : ContDiff ℝ ∞ (height S o) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have a := (y_smooth S o).contDiffAt (x := x)
  exact (LocalFrame.smooth_tensor p a a).neg.div_const _

include p in
theorem phase_smooth : ContDiff ℝ ∞ (phase S o d) :=
  (contDiff_const.add S.alpha_smooth).add (S.beta_smooth.mul (h_smooth S o p))

include p in
theorem k_smooth : ContDiff ℝ ∞ (K S o) :=
  (contDiff_const.add ((h_smooth S o p).smul contDiff_const)).sub (y_smooth S o)

theorem e_smooth : ContDiff ℝ ∞ (E S o) :=
  contDiff_const.add ((S.pol.toContinuousLinearMap.contDiff.comp
    (y_smooth S o)).smul contDiff_const)

end SideWave
end
end Radar.Optics
