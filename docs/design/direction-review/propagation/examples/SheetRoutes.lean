import SheetCone
import SheetTravel

/-! Causal reachability on the shared events is unchanged even
when paths in the larger spacetime can leave the shared subspace. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Axes
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {h : Metric U}
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : Metric Z}
  (X : Axes g) (Y : Axes h) (L : Axes f)

theorem coord (x : W) : Y.patch.coord (X.send Y x) = X.patch.coord x :=
  Prod.ext (X.wave Y x) (X.radius Y x)

theorem inside (x : W) : X.send Y x ∈ Y.patch.zone ↔ x ∈ X.patch.zone := by
  simp only [Sheet.zone,Set.mem_setOf_eq,X.radius Y]

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ U] (m : Potential)

theorem back (p : x ∈ X.patch.zone) (v : W) :
    X.send Y ((X.patch.frame m).back x v) =
      (Y.patch.frame m).back (X.send Y x) (X.send Y v) := by
  rw [X.patch.back m p,Y.patch.back m ((X.inside Y _).mpr p)]
  simp only [map_add,map_smul,X.plane Y,X.k Y,X.wave Y,X.radius Y,Sheet.B,X.coord Y]

theorem direct (p : x ∈ X.patch.zone) (v : W) :
    X.send Y ((X.patch.frame m).vec x v) =
      (Y.patch.frame m).vec (X.send Y x) (X.send Y v) := by
  rw [X.patch.vec m p,Y.patch.vec m ((X.inside Y _).mpr p)]
  simp only [map_add,map_sub,map_smul,X.plane Y,X.k Y,X.wave Y,Sheet.δ,X.radius Y,
    Sheet.B,X.coord Y]

theorem time (c : X.Complete) (p : x ∈ X.patch.zone) (u v : W) :
    (Y.patch.frame m).metricAt h (X.send Y x) (X.send Y u) (X.send Y v) =
    (X.patch.frame m).metricAt g x u v := by
  rw [LocalFrame.metric_read,← X.back Y m p,← X.back Y m p,
    X.preserves Y c,LocalFrame.metric_read]

def reachable (x y : W) :=
  LocalFrame.Joined X.patch.zone ((X.patch.frame m).causal g) x y

theorem project (path : X.reachable m x v) :
    Y.reachable m (X.send Y x) (X.send Y v) := by
  induction path with
  | join _ _ r s => exact LocalFrame.Joined.join r s
  | segment c d i a b =>
    refine LocalFrame.Joined.segment (X.send Y ∘ c) (X.send Y ∘ d)
      (fun t j => (X.inside Y _).mpr (i t j)) ?_ ?_
    · intro t j
      exact (X.send Y).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (a t j)
    intro t j
    rw [LocalFrame.causal_iff,Function.comp_apply,Function.comp_apply,← X.back Y m (i t j)]
    exact X.safe Y (((X.patch.frame m).causal_iff g _ _).mp (b t j))

theorem routes (c : X.Complete) (x v : W) :
    Y.reachable m (X.send Y x) (X.send Y v) ↔ X.reachable m x v := by
  refine ⟨fun p => ?_,X.project Y m⟩
  simpa only [X.undo Y c] using Y.project X m p

end Axes
end
end Radar.Optics
