import ClockPaths

/-! Extend any illuminated four-dimensional solution of this
class at zero cosmological constant to any finite higher ambient
dimension. Preserve the launched field and all common clock bounds. -/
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

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ U] (m : Potential)

variable {m X} {q : (ℝ × V) → ℝ} {j : ℝ}

theorem lift (p : X.Complete) (s : X.patch.Solution m q j 0)
    (i : x ∈ X.patch.zone) (lit : q x ≠ 0) (n : 3 < Module.finrank ℝ U) :
    ∃ F, EqOn q (X.patch.strength F) X.patch.zone ∧
    Y.patch.Solution m (Y.patch.strength F) j 0 ∧
    X.Agreement Y m F ∧ X.Hidden Y m ∧
    ∀ strict u v T, Y.timed m strict (X.send Y u,0) (X.send Y v,T) ↔ X.timed m strict (u,0) (v,T) := by
  obtain ⟨k,_,_,M,F,d,h,e,a⟩ := s.forces i lit
  obtain ⟨z,r⟩ := Y.spare n
  have y : Y.patch.active = 2 := Sheet.two_active Y.ortho
  exact ⟨F,e,Sheet.Data.solution ⟨k,y,.inl rfl,M,F,d,h,fun _ _ => rfl,a⟩,
    X.agree Y m p F,⟨z,r,X.extra Y r,Y.fixed r m⟩,X.all_bounds Y m p⟩

end Axes
end
end Radar.Optics
