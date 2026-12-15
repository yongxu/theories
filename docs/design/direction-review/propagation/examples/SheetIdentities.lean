import SheetPotential
import SheetSource
import SheetFalloff

/-! Verify the partial derivative identities for any representative
of the potential on the open region. Values outside are immaterial. -/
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

variable (m : Potential)

open PotentialData

theorem partials {M : Potential} (e : ∀ s r : ℝ, 0 < r → m.value (s,r) = M.value (s,r))
    (s r : ℝ) (i : 0 < r) :
    du m.value (s,r) = du M.value (s,r) ∧
    dr m.value (s,r) = dr M.value (s,r) ∧
    dr (dr m.value) (s,r) = dr (dr M.value) (s,r) := by
  have lift (y : ℝ × ℝ) (h : 0 < y.2) : m.value =ᶠ[𝓝 y] M.value := by
    filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds h)] with z t
    exact e _ _ t
  have d : dr m.value =ᶠ[𝓝 (s,r)] dr M.value := by
    filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds i)] with z t
    rw [dr,dr,(lift z t).fderiv_eq]
  refine ⟨?_,?_,?_⟩
  · rw [du,du,(lift (s,r) i).fderiv_eq]
  · rw [dr,dr,(lift (s,r) i).fderiv_eq]
  change fderiv ℝ (dr m.value) (s,r) (0,1) = fderiv ℝ (dr M.value) (s,r) (0,1)
  rw [d.fderiv_eq]

variable (M : Mass) (Λ : ℝ)

theorem from_mass (n : S.active = 2) (i : x ∈ S.zone)
    (e : ∀ s r : ℝ, 0 < r → m.value (s,r) = (M.make Λ).value (s,r)) :
    S.J m x = deriv M.value (S.α x) * S.δ x^2 ∧
    S.sideRic m x = Λ ∧ S.baseRic m x = Λ := by
  have r : 0 < S.β x := i
  obtain ⟨d,a,b⟩ := partials m e (S.α x) _ r
  simp only [sideRic,baseRic,weight,cross,n,bb,c,Sheet.b,J,δ,B,coord,e _ _ r,d,a,b,
    M.dphase Λ _ r,M.dsize Λ _ r,M.dsize2 Λ _ r]
  simp only [Mass.make]
  constructor
  · ring
  constructor <;> field_simp <;> ring

end Sheet
end
end Radar.Optics
