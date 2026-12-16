import MeasureAxes
import TwoTrace
import ContractedBianchi

/-! Match a measured Ricci operator against the curvature
of the frame. The raising operation preserves regularity. -/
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

variable {f : U → ℝ} {κ : ℝ}

variable {Γ : U → (ℝ × V) → (ℝ × V) → (ℝ × V)}
  {S : U → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

local notation "O" => ((1,0) : ℝ × V)

variable {r : g.Resolution} {Y : U → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

def Raised (F : LocalFrame U (ℝ × V)) (r : g.Resolution) (Y : U → (Op)) :=
  ∀ z ∈ F.region, ∀ v w, g.tensor (Y z v) w = F.ricci r z v w

omit [FiniteDimensional ℝ V] in
theorem measured (F : LocalFrame U (ℝ × V)) (r : g.Resolution) : ∃ Y, Raised F r Y := by
  choose Y h using fun z => r.raise_map (F.ricci r z)
  exact ⟨Y,fun z _ => h z⟩

omit [FiniteDimensional ℝ V] in
theorem Raised.sym (h : Raised F r Y) (i : z ∈ F.region) (v w : W) :
    g.tensor (Y z v) w = g.tensor (Y z w) v := by
  rw [h z i,h z i,F.ricci_sym r i]

omit [FiniteDimensional ℝ V] in
theorem Raised.columns (h : Raised F r Y) (i : z ∈ F.region) : Columns Y z := by
  intro v
  have e := r.smooth_raise (x := z) (f := fun y w => F.ricci r y v w) (F.smooth_ricci r i v)
  apply (e.differentiableAt (by simp)).congr_of_eventuallyEq
  filter_upwards [F.opened.mem_nhds i] with y j
  apply g.nondegenerate
  intro w
  exact (h y j v w).trans (r.lower (F.ricci r y v) w).symm

omit [FiniteDimensional ℝ V] in
theorem Raised.scalar (h : Raised F r Y) (i : z ∈ F.region) :
    trace ℝ (W) (Y z) = r.diagonal (fun v => F.ricci r z v v) := by
  rw [r.contract]
  simp_rw [h z i]

omit [FiniteDimensional ℝ V] in
theorem rotation_is_levi (F : LocalFrame U (ℝ × V)) (r : g.Resolution) (z : U) :
    Levi F g z (fun u v => F.omega r z u v) :=
  ⟨F.torsion r z,F.metric r z⟩

end Source
end
end Radar.Optics
