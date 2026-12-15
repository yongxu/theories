import FieldTraceIdentity

/-! Pointwise differentiability on every vector suffices
in finite dimension. Differentiate the actual trace without
assuming smooth operator coordinates. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Source
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {F : LocalFrame U (ℝ × V)} {z : U}
  {Ω : (ℝ × V) → (ℝ × V) → (ℝ × V)}
  {A B : (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {H : U → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {P : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

variable [FiniteDimensional ℝ V]
local notation "COp" => (ℝ × V) →L[ℝ] (ℝ × V)

def onFrame (H : U → (Op)) (x : U) : COp := (H x).toContinuousLinearMap

def total (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    (COp) →L[ℝ] ℝ :=
  ((trace ℝ (W)).comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap

abbrev Columns (H : U → (Op)) (z : U) :=
  ∀ v, DifferentiableAt ℝ (fun y => H y v) z

theorem continuous_columns (h : Columns H z) : DifferentiableAt ℝ (onFrame H) z := by
  classical
  let b := Module.finBasis ℝ (W)
  let c (i : Fin (Module.finrank ℝ (W))) := (b.coord i).toContinuousLinearMap
  have m : onFrame H = fun y => ∑ i, (c i).smulRight (H y (b i)) := by
    funext y
    apply ContinuousLinearMap.ext
    intro u
    simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,c]
    change H y u = ∑ i, b.repr u i • H y (b i)
    exact (congrArg (H y) (b.sum_repr u)).symm.trans (by simp only [map_sum,map_smul])
  rw [m]
  refine DifferentiableAt.fun_sum (fun i _ => ?_)
  exact ((ContinuousLinearMap.smulRightL ℝ (W) (W)) (c i)).differentiableAt.comp z (h _)

theorem moving (F : LocalFrame U (ℝ × V)) (h : Columns H z) {f : U → ℝ × V}
    (p : DifferentiableAt ℝ f z) (u : W) :
    F.D u (fun y => H y (f y)) z =
      (F.D u (onFrame H) z) (f z) + H z (F.D u f z) := by
  change F.D u (fun y => onFrame H y (f y)) z = _
  unfold LocalFrame.D
  rw [fderiv_clm_apply (continuous_columns h) p]
  exact add_comm _ _

theorem column (F : LocalFrame U (ℝ × V)) (h : Columns H z) (u v : W) :
    F.D u (fun y => H y v) z = F.D u (onFrame H) z v := by
  rw [moving F h (f := fun _ => v) (differentiableAt_const v)]
  simp [LocalFrame.D]

theorem varying_trace (h : Columns H z) :
    DifferentiableAt ℝ (fun y => trace ℝ (W) (H y)) z := by
  change DifferentiableAt ℝ ((total V) ∘ onFrame H) z
  exact (total V).differentiableAt.comp z (continuous_columns h)

theorem scalar_rate (F : LocalFrame U (ℝ × V)) (h : Columns H z) (u : W) :
    F.D u (fun y => trace ℝ (W) (H y)) z =
      trace ℝ (W) (F.D u (onFrame H) z).toLinearMap := by
  have t := (total V).hasFDerivAt.comp z (continuous_columns h).hasFDerivAt
  change fderiv ℝ ((total V) ∘ onFrame H) z (F.vec z u) = _
  rw [t.fderiv]
  rfl

end Source
end
end Radar.Optics
