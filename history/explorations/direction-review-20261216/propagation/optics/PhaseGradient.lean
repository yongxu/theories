import FrameLevi
import NullTransport

/-! The null covector comes from the observed wavefronts.
Derive the symmetry of its Hessian as well as both differentiated
orthogonality constraints. Pointwise equality alone would not suffice. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {k l a u v : ℝ × V} {L M : (ℝ × V) →ₗ[ℝ] (ℝ × V)} {θ : ℝ}

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {x : U}
  {F : LocalFrame U (ℝ × V)} {Ω : (ℝ × V) → (ℝ × V) → (ℝ × V)}
  {K A : U → ℝ × V} {s : U → ℝ}

def Fronts (F : LocalFrame U (ℝ × V)) (g : Metric V) (s : U → ℝ) (K : U → W) (x : U) :=
  ContDiffAt ℝ ∞ s x ∧ ∀ᶠ y in 𝓝 x, ∀ u, F.D u s y = g.tensor (K y) u

variable [FiniteDimensional ℝ V]

theorem slot (g : Metric V) (d : DifferentiableAt ℝ K x) (v : W) :
    HasFDerivAt (fun y => g.tensor (K y) v)
      ((g.tensor v).toContinuousLinearMap.comp (fderiv ℝ K x)) x := by
  have e : (fun y => g.tensor (K y) v) = (g.tensor v).toContinuousLinearMap ∘ K :=
    funext fun _ => g.tensor_symm _ _
  rw [e]
  exact (g.tensor v).toContinuousLinearMap.hasFDerivAt.comp x d.hasFDerivAt

theorem phase_rule (h : x ∈ F.region) (t : Levi F g x Ω) (p : Fronts F g s K x)
    (d : Cov F Ω x K L) (u v : W) : g.tensor (L u) v = g.tensor u (L v) := by
  have m (a b : W) : F.D a (F.D b s) x = g.tensor b (F.D a K x) := by
    have e : F.D b s =ᶠ[𝓝 x] (fun y => g.tensor (K y) b) :=
      p.2.mono fun _ i => i b
    rw [LocalFrame.D,e.fderiv_eq,(slot g d.1 b).fderiv]
    rfl
  have w := F.commutator h p.1 u v
  rw [m,m,p.2.self_of_nhds,← t.torsion,map_sub] at w
  rw [d.2 u,d.2 v,g.tensor_symm _ v,map_add,map_add]
  linarith only [w,t.metric u (K x) v,t.metric v (K x) u,
    g.tensor_symm v (Ω u (K x)),g.tensor_symm u (Ω v (K x))]

theorem orthogonal (t : Levi F g x Ω) (d : Cov F Ω x K L) (z : Cov F Ω x A M)
    (h : ∀ᶠ y in 𝓝 x, g.tensor (K y) (A y) = 0) (u : W) :
    g.tensor (L u) (A x) + g.tensor (K x) (M u) = 0 := by
  rw [← d.pair t z,LocalFrame.D]
  have e : (fun y => g.tensor (K y) (A y)) =ᶠ[𝓝 x] (fun _ => 0) := h
  simp [e.fderiv_eq]

theorem normal (t : Levi F g x Ω) (d : Cov F Ω x K L)
    (h : ∀ᶠ y in 𝓝 x, g.tensor (K y) (K y) = 0) (u : W) : g.tensor (L u) (K x) = 0 := by
  have q := orthogonal t d d h u
  rw [g.tensor_symm (K x)] at q
  linarith

end
end Radar.Optics
