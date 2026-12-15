import RayReading
import SheetReduced
import SheetSingle

/-! The rescaled generator is still geodesic up to its choice of
parameter. As a result the residual scalar is constant on fronts.
One timelike derivative decides all its components. -/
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

variable {e a b : V} {p : g.Basis3 e a b} {S m} {A : (S.frame m).Units}
  {R : (ℝ × V) → ℝ}

theorem axis_geo (A : (S.frame m).Units) (p : g.Basis3 e a b) (i : x ∈ S.zone) :
    ∃ c : ℝ, A.frame.omega p x S.k S.k = c • S.k := by
  refine ⟨-(g.tensor (A.grad p x) S.k),?_⟩
  rw [A.omega p i,S.match_omega m p i,S.Ωk,S.L_apply,S.kk,S.pk,mul_zero,zero_smul,
    smul_zero,add_zero,smul_zero,zero_add,show g.tensor S.k S.k = 0 from S.kk,
    zero_smul,zero_sub,neg_smul]

theorem side_slope (src : ∀ y ∈ S.zone, A.frame.AlongRay p y S.k (R y))
    (i : x ∈ S.zone) (v : W) :
    A.frame.D v (fun y => A.frame.ricci p y S.l S.k) x =
      S.α v * A.frame.D S.l (fun y => A.frame.ricci p y S.l S.k) x := by
  have z : S.α (v - S.α v • S.l) = 0 := by rw [map_sub,map_smul,S.kl,smul_eq_mul,
    mul_one,sub_self]
  have t := LocalFrame.side_rest p src S.kk S.lk S.ll i (axis_geo A p i)
    (v - S.α v • S.l) z
  rw [LocalFrame.D,map_sub,map_smul,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at t
  exact t

end Sheet
end
end Radar.Optics
