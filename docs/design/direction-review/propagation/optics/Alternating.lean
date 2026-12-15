import LorentzBasis
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! An alternating field is read as G(Au,v). Its raised operator
A has zero trace even for an indefinite metric. No coordinates,
finite list of spatial axes or choice of orientation is used. -/
namespace Radar.Maxwell
noncomputable section
open Filter Topology LinearMap
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x k a b : ℝ × V} {A : (ℝ × V) →ₗ[ℝ] (ℝ × V)}

def Skew (g : Metric V) (A : (ℝ × V) →ₗ[ℝ] (ℝ × V)) :=
  ∀ u v, g.tensor (A u) v = -g.tensor u (A v)

theorem Skew.swap (h : Skew g A) (u v : W) :
    g.tensor (A u) v = -g.tensor (A v) u := by rw [h u v,g.tensor_symm u]

theorem Skew.diagonal (h : Skew g A) (u : W) :
    g.tensor (A u) u = 0 := by linarith [h.swap u u]

theorem Skew.scale (h : Skew g A) (s : ℝ) : Skew g (s • A) := by
  intro u v
  simp [h u v]

variable [FiniteDimensional ℝ V]

def identify (g : Metric V) : (ℝ × V) ≃ₗ[ℝ] Module.Dual ℝ (ℝ × V) :=
  LinearEquiv.ofBijective g.tensor (by
    have inj : Function.Injective g.tensor :=
      fun _ _ h => g.nondegenerate (LinearMap.congr_fun h)
    exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show Module.finrank ℝ (ℝ × V) = Module.finrank ℝ (Module.Dual ℝ (ℝ × V))
        by simp)).mp inj⟩)

theorem Skew.traceless (h : Skew g A) : trace ℝ (W) A = 0 := by
  let i := identify g
  have eq : i.conj A = -(Module.Dual.transpose A) := by
    apply LinearMap.ext
    intro f
    obtain ⟨u,rfl⟩ := i.surjective f
    rw [LinearEquiv.conj_apply,comp_apply,comp_apply]
    change i (A (i.symm (i u))) = _
    rw [i.symm_apply_apply]
    exact LinearMap.ext (fun v => h u v)
  have r := trace_conj' A i
  rw [eq] at r
  have t := (trace ℝ (Module.Dual ℝ (ℝ × V))).map_neg (Module.Dual.transpose A)
  rw [trace_transpose'] at t
  linarith

end
end Radar.Maxwell
