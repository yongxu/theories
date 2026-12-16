import ScaleConnection

/-! Compute curvature directly, keeping both first and second
derivatives of the rate. -/
namespace Radar.Ruler
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable (A : Ruler (ℝ × V)) {g : Metric V} {e a b : V} (p : g.Basis3 e a b)
  {x : ℝ × V}

def response (g : Metric V) (v w : W) : Module.End ℝ (W) :=
  g.tensor v w • LinearMap.id - (g.tensor w).smulRight v

theorem response_apply (g : Metric V) (v w z : W) :
    response g v w z = g.tensor v w • z - g.tensor z w • v := by
  rw [g.tensor_symm z w]
  rfl

variable {A} {B : (ℝ × V) → ℝ × V} (d : A.Gradient g B)
include d

theorem Gradient.derivative (h : x ∈ A.region) (u v w : W) :
    A.frame.D u (A.frame.omega p) x v w = g.tensor v w • A.frame.D u B x -
      g.tensor (A.frame.D u B x) w • v := by
  haveI := p.finite
  let L := LinearMap.toContinuousLinearMap (response g v w)
  have eq (y) (hy : y ∈ A.region) : A.frame.omega p y v w = L (B y) :=
    (d.omega p hy v w).trans (response_apply g v w (B y)).symm
  rw [← A.frame.omega_deriv p h,A.frame.D_congr h eq,← response_apply]
  exact DFunLike.congr_fun (L.hasFDerivAt.comp x
    ((d.1 x h).differentiableAt (by simp)).hasFDerivAt).fderiv (A.frame.vec x u)

theorem Gradient.commutator (h : x ∈ A.region) (u v w : W) :
    A.frame.omega p x u (A.frame.omega p x v w) -
      A.frame.omega p x v (A.frame.omega p x u w) -
      A.frame.omega p x (A.frame.bracket x u v) w =
      g.tensor (B x) (B x) • (g.tensor u w • v - g.tensor v w • u) := by
  simp only [d.omega p h,d.bracket h]
  simp only [map_sub,map_smul,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,g.tensor_symm v u,g.tensor_symm v (B x),g.tensor_symm u (B x)]
  module

theorem Gradient.curvature (h : x ∈ A.region) (u v w : W) :
    A.frame.riem p x u v w =
      (g.tensor v w • A.frame.D u B x - g.tensor (A.frame.D u B x) w • v) -
      (g.tensor u w • A.frame.D v B x - g.tensor (A.frame.D v B x) w • u) +
      g.tensor (B x) (B x) • (g.tensor u w • v - g.tensor v w • u) := by
  rw [LocalFrame.riem,d.derivative p h,d.derivative p h,← d.commutator p h]
  abel

end
end Radar.Ruler
