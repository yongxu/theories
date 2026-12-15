import NullEinstein
import ResponseModel

/-! Use the actual geometry from the extension experiments.
Compare every proposed connection and tidal tensor with those
constructed from the very same smooth frame. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}


namespace Extra.Model
open Source
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {M : Model U V} {z y : U} {κ Λ : ℝ}

def Geometric (M : Model U V) (g : Metric V) :=
  ∀ z ∈ M.frame.region, M.Geometry g z

def Coupled (M : Model U V) (g : Metric V) (κ : ℝ) :=
  0 < κ ∧ M.Geometric g ∧
    (∀ z ∈ M.frame.region, Vacuum M.frame (M.Ω z) g z M.field) ∧
    ∀ z ∈ M.frame.region, RayBalance g (M.Y z) (M.field z) κ

theorem Geometric.agrees (h : M.Geometric g) (r : g.Resolution) (i : z ∈ M.frame.region)
    (u v : W) : M.frame.omega r z u v = M.Ω z u v :=
  congrFun (congrFun ((rotation_is_levi M.frame r z).unique (h z i).levi) u) v

theorem Geometric.matching (h : M.Geometric g) (r : g.Resolution) (i : z ∈ M.frame.region)
    (u v w : W) : M.frame.riem r z u v w = M.tide z v w u := by
  have d (u v w : W) :
      M.frame.D u (M.frame.omega r) z v w = M.frame.D u (fun y => M.Ω y v w) z :=
    (M.frame.omega_deriv r i u v w).symm.trans
      (M.frame.D_congr i (fun _ j => h.agrees r j v w) u)
  rw [← (h z i).curvature]
  simp only [LocalFrame.riem,d,h.agrees r i,bend]

theorem Geometric.raised (h : M.Geometric g) (r : g.Resolution) : Raised M.frame r M.Y := by
  intro z i v w
  rw [(h z i).ricci,M.frame.ricci_trace]
  exact congrArg (trace ℝ (W)) (LinearMap.ext fun u => (h.matching r i u v w).symm)

variable [FiniteDimensional ℝ V]

theorem coupled_iff :
    M.Coupled g κ ↔ ∃ Λ, M.Solution g κ Λ := by
  obtain ⟨r⟩ := g.resolves
  constructor
  · rintro ⟨a,b,d,t⟩
    obtain ⟨Λ,w⟩ := ((b.raised r).equation (fun z i => (b z i).levi) d κ).mp t
    exact ⟨Λ,a,b,d,w⟩
  rintro ⟨Λ,h⟩
  exact ⟨h.positive,h.geometry,h.free,fun z i v =>
    (h.gravity z i).force (h.free z i).1 (g.null v)⟩

theorem Coupled.four (h : M.Coupled g κ) (i : z ∈ M.frame.region)
    (j : y ∈ M.frame.region) (m : invariant M.field z ≠ invariant M.field y) :
    trace ℝ (W) (M.Y z) = trace ℝ (W) (M.Y y) ↔ Module.finrank ℝ (W) = 4 := by
  obtain ⟨r⟩ := g.resolves
  exact (h.2.1.raised r).scalar_test (fun z i => (h.2.1 z i).levi)
    h.2.2.1 h.2.2.2 i j h.1.ne' m

end Extra.Model
end
end Radar.Optics
