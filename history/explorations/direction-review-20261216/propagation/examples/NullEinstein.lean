import EinsteinDivergence

/-! Assume a source-free two-form and its full quadratic
Ricci response on all null directions with constant coupling.
This specifies the trace-free part of the source in advance.
The smooth frame supplies the geometry. Recover the two trace
terms and a common constant on the connected region. -/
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

omit [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ V] in
theorem on_rays (g : Metric V) (α : ℝ) (Y : U → (Op)) (z : U) (A : Op) (κ : ℝ) :
    RayBalance g (geometry α Y z) A κ ↔ RayBalance g (Y z) A κ := by
  simp only [RayBalance,geometry_pair,g.null,mul_zero,sub_zero]

theorem Raised.stress (h : Raised F r Y) (i : z ∈ F.region) (l : Levi F g z Ω)
    (b : RayBalance g (Y z) (H z) κ) :
    Fits F Ω g z H κ (geometry (1/2) Y) := by
  refine ⟨fun v w => ?_,(on_rays g _ _ _ _ _).mpr b,h.conserved i l⟩
  rw [geometry_pair,geometry_pair,h.sym i v w,g.tensor_symm v w]

theorem Raised.equation (h : Raised F r Y)
    (l : ∀ z ∈ F.region, Levi F g z (Γ z))
    (m : ∀ z ∈ F.region, Vacuum F (Γ z) g z H) (κ : ℝ) :
    (∀ z ∈ F.region, RayBalance g (Y z) (H z) κ) ↔
      ∃ Λ, ∀ z ∈ F.region, LocalLaw g (Y z) (H z) κ Λ := by
  constructor
  · intro u
    obtain ⟨C,b⟩ := (recover l m).mp
      (fun z i => h.stress i (l z i) (u z i))
    refine ⟨-C,fun z i v w => ?_⟩
    have a := b z i v w
    rw [geometry_pair] at a
    linarith only [a]
  rintro ⟨Λ,b⟩ z i v
  exact (b z i).force (m z i).1 (g.null v)

theorem Raised.scalar_test (h : Raised F r Y)
    (l : ∀ z ∈ F.region, Levi F g z (Γ z))
    (m : ∀ z ∈ F.region, Vacuum F (Γ z) g z H)
    (b : ∀ z ∈ F.region, RayBalance g (Y z) (H z) κ)
    {y : U} (i : z ∈ F.region) (j : y ∈ F.region) (k : κ ≠ 0)
    (o : invariant H z ≠ invariant H y) :
    trace ℝ (W) (Y z) = trace ℝ (W) (Y y) ↔ Module.finrank ℝ (W) = 4 := by
  have c := equal_trace l m (fun z i => h.stress i (l z i) (b z i)) i j
  simp only [k,o,or_false] at c
  rw [geometry,trace_mix,trace_mix] at c
  constructor
  · intro e
    apply c.mp
    rw [e]
  intro a
  have f := c.mpr a
  rw [a] at f
  norm_num at f
  linarith only [f]

end Source
end
end Radar.Optics
