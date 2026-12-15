import Standard
import BeamStress

/-! Carry the actual observer to the time axis by an isometry.
The stress measurement is covariant under this change of frame. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace ObserverFlux
local notation "O" => ((1,0) : ℝ × V)
variable [FiniteDimensional ℝ V] {k : ℝ × V} {A : (ℝ × V) →ₗ[ℝ] (ℝ × V)}

theorem rest (g : Metric V) (f : Future v) (t : g.tensor v v = 1) :
    ∃ M : (W) ≃ₗ[ℝ] (W), M O = v ∧ ∀ a b, g.tensor (M a) (M b) = g.tensor a b := by
  obtain ⟨C,d,z,_⟩ := g.unique_straight v f t
  have h (a b) : g.tensor (C.map a) (C.map b) = g.tensor a b :=
    g.calibration C d.1 d.2.1 a b
  have i : Function.Injective C.map := by
    intro a b eq
    apply g.nondegenerate
    intro w
    rw [← h,← h b,eq]
  exact ⟨LinearEquiv.ofBijective C.map ⟨i,(LinearMap.injective_iff_surjective.mp i)⟩,z,h⟩

variable (M : (ℝ × V) ≃ₗ[ℝ] (ℝ × V)) (h : ∀ a b, g.tensor (M a) (M b) = g.tensor a b)
include h

omit [FiniteDimensional ℝ V] in
theorem skew (s : Skew g A) : Skew g (M.symm.conj A) := by
  intro u v
  rw [← h,← h u,LinearEquiv.conj_apply]
  simp only [comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,
    LinearEquiv.symm_symm]
  exact s _ _

omit [FiniteDimensional ℝ V] in
theorem carry (v w : W) :
    stress g (M.symm.conj A) v w = stress g A (M v) (M w) := by
  have eq : (M.symm.conj A).comp (M.symm.conj A) = M.symm.conj (A.comp A) := by
    apply LinearMap.ext
    intro y
    simp [LinearEquiv.conj_apply]
  have b (u v) : g.tensor (M.symm u) v = g.tensor u (M v) := by
    rw [← h,LinearEquiv.apply_symm_apply]
  rw [stress,eq,trace_conj',stress]
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.comp_apply,LinearEquiv.conj_apply,LinearEquiv.coe_coe,LinearEquiv.symm_symm,b,h]

end ObserverFlux
end
end Radar.Optics
