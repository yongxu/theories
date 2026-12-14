import SmoothConnection

/-! The metric evaluated on two changing vectors. -/
namespace Radar
noncomputable section
open scoped ContDiff
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b)

def Metric.Basis3.continuousTensor : (W) →L[ℝ] (W) →L[ℝ] ℝ := by
  haveI := p.finite
  let A : (W) →ₗ[ℝ] (W) →L[ℝ] ℝ := {
    toFun := fun y => (g.tensor y).toContinuousLinearMap
    map_add' := by
      intro i j
      apply ContinuousLinearMap.ext
      intro k
      exact LinearMap.congr_fun (map_add g.tensor i j) k
    map_smul' := by
      intro t i
      apply ContinuousLinearMap.ext
      intro j
      exact LinearMap.congr_fun (map_smul g.tensor t i) j }
  exact A.toContinuousLinearMap

theorem Metric.Basis3.read (v w : W) :
    p.continuousTensor v w = g.tensor v w := rfl

variable (F : LocalFrame U (ℝ × V)) {x : U} {Y Z : U → ℝ × V}

include p in
theorem LocalFrame.smooth_tensor (a : ContDiffAt ℝ ∞ Y x) (b : ContDiffAt ℝ ∞ Z x) :
    ContDiffAt ℝ ∞ (fun y => g.tensor (Y y) (Z y)) x :=
  (p.continuousTensor.contDiff.contDiffAt.comp x a).clm_apply b

include p in
theorem LocalFrame.D_pair (a : ContDiffAt ℝ ∞ Y x) (b : ContDiffAt ℝ ∞ Z x)
    (u : W) : F.D u (fun y => g.tensor (Y y) (Z y)) x =
    g.tensor (F.D u Y x) (Z x) + g.tensor (Y x) (F.D u Z x) := by
  let Q := p.continuousTensor
  have diff : F.D u (fun y => Q (Y y)) x = Q (F.D u Y x) := by
    exact DFunLike.congr_fun
      (Q.hasFDerivAt.comp x (a.differentiableAt (by simp)).hasFDerivAt).fderiv (F.vec x u)
  have s := Q.contDiff.contDiffAt.fun_comp x a
  change F.D u (fun y => Q (Y y) (Z y)) x = _
  rw [F.D_apply s b,diff]
  rfl

end
end Radar
