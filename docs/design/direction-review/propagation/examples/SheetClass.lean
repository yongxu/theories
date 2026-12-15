import SheetNeed
import SheetIdentities

/-! Exact classification under the metric and polarization
assumptions. The converse also includes fields with dark intervals
and does not constrain representative values outside the chart. -/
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

variable {S m} {q : (ℝ × V) → ℝ} {j Λ : ℝ}

theorem Data.solution (p : S.Data m q j Λ) : S.Solution m q j Λ := by
  obtain ⟨pos,n,z,M,f,d,h,e,a⟩ := p
  have agree (x) (i : x ∈ S.zone) : q =ᶠ[𝓝 x] S.strength f :=
    e.eventuallyEq_of_mem (S.open_zone.mem_nhds i)
  have r (x) (i : x ∈ S.zone) : DifferentiableAt ℝ q x :=
    (S.differentiable f i (d _)).congr_of_eventuallyEq (agree x i)
  refine ⟨pos,r,fun x i => ?_,fun x i => ?_⟩
  · apply (S.source_free m q i (r x i)).mpr
    obtain ⟨t,u⟩ := S.has_profile m f i (d _)
    refine ⟨⟨t,fun v => ?_⟩,.inl n⟩
    simpa only [gradientTerm,dq,(agree x i).fderiv_eq,e i] using u v
  rw [S.matter_eq]
  apply (S.light_iff m n _ _ _).mpr
  obtain ⟨k,g,l⟩ := S.from_mass m M Λ n i a
  refine ⟨?_,g,l,z⟩
  rw [k,(h _).deriv,e i,strength]
  ring

theorem solution_iff (i : x ∈ S.zone) (lit : q x ≠ 0) :
    S.Solution m q j Λ ↔ S.Data m q j Λ :=
  ⟨fun z => z.forces i lit,Data.solution⟩

theorem make_solution (S : Sheet g) (M : Mass) (f : ℝ → ℝ) (pos : 0 < j)
    (n : S.active = 2) (z : Λ = 0 ∨ S.Full)
    (d : Differentiable ℝ f) (h : ∀ s, HasDerivAt M.value (j*f s^2) s) :
    S.Solution (M.make Λ) (S.strength f) j Λ :=
  Data.solution ⟨pos,n,z,M,f,d,h,fun _ _ => rfl,fun _ _ _ => rfl⟩

end Sheet
end
end Radar.Optics
