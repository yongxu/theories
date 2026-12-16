import Ruler

/-! Compute the frame bracket and connection from the gradient
of the reciprocal length factor. -/
namespace Radar.Ruler
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable (A : Ruler (ℝ × V)) {g : Metric V} {e a b : V} (p : g.Basis3 e a b)
  {x : ℝ × V}

def Gradient (g : Metric V) (B : W → W) :=
  (∀ y ∈ A.region, ContDiffAt ℝ ∞ B y) ∧
  (∀ y ∈ A.region, ∀ v, fderiv ℝ A.rate y v = g.tensor (B y) v)

theorem change (h : x ∈ A.region) (u v : W) :
    A.frame.D u A.frame.vec x v = A.rate x • (fderiv ℝ A.rate x u • v) := by
  have s : ContDiffAt ℝ ∞ A.frame.vec x := A.frame.smooth _ h
  have j := A.frame.D_congr h (f := fun y => A.frame.vec y v)
    (g := fun y => A.rate y • v) (fun _ hy => A.vec hy v) u
  rw [A.frame.D_fixed s] at j
  have d := ((A.smooth _ h).differentiableAt (by simp)).hasFDerivAt.smul_const v
  rw [j,LocalFrame.D,d.fderiv,A.vec h,map_smul]
  rfl

variable {A} {B : (ℝ × V) → ℝ × V} (d : A.Gradient g B)
include d

theorem Gradient.bracket (h : x ∈ A.region) (u v : W) :
    A.frame.bracket x u v = g.tensor (B x) u • v - g.tensor (B x) v • u := by
  apply (A.frame.move x).injective
  change A.frame.vec x _ = A.frame.vec x _
  rw [A.frame.bracket_eq,A.change h,A.change h,d.2 x h,d.2 x h,A.vec h,smul_sub]

theorem Gradient.omega (h : x ∈ A.region) (u v : W) :
    A.frame.omega p x u v = g.tensor u v • B x - g.tensor (B x) v • u := by
  apply g.nondegenerate
  intro w
  rw [A.frame.omega_apply,A.frame.connection_eq,LocalFrame.koszul,
    d.bracket h,d.bracket h,d.bracket h]
  simp only [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
    g.tensor_symm v u,g.tensor_symm w u,g.tensor_symm w v]
  ring

end
end Radar.Ruler
