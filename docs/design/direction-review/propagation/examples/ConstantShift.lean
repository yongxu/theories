import VacuumTrace
import Mathlib.Analysis.Calculus.MeanValue

/-! Integrate the measured rates on one connected region.
An unfixed additive constant is real freedom. A constant field
invariant cannot determine the coefficient by variation. -/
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

omit [FiniteDimensional ℝ V] in
theorem combine {h : U → ℝ} (a b : ℝ)
    (m : ∀ z ∈ F.region, DifferentiableAt ℝ f z)
    (d : ∀ z ∈ F.region, DifferentiableAt ℝ h z) :
    (∀ z ∈ F.region, ∀ v, a * F.D v f z + b * F.D v h z = 0) ↔
    ∃ C, ∀ z ∈ F.region, a * f z + b * h z = C := by
  let q (y : U) := a * f y + b * h y
  have w (z : U) (i : z ∈ F.region) := ((m z i).hasFDerivAt.const_mul a).add
    ((d z i).hasFDerivAt.const_mul b)
  have p (z : U) (i : z ∈ F.region) (v : W) :
      F.D v q z = a * F.D v f z + b * F.D v h z :=
    DFunLike.congr_fun (w z i).fderiv _
  constructor
  · intro l
    apply F.opened.exists_is_const_of_fderiv_eq_zero F.connected (f := q)
      (fun z i => (w z i).differentiableAt.differentiableWithinAt)
    intro z i
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨t,rfl⟩ := (F.move z).surjective v
    exact (p z i t).trans (l z i t)
  rintro ⟨C,l⟩ z i v
  rw [← p z i v,F.D_congr i (f := q) (g := fun _ => C) l v]
  simp [LocalFrame.D]

theorem single_shift (κ : ℝ)
    (l : ∀ z ∈ F.region, Levi F g z (Γ z))
    (h : ∀ z ∈ F.region, Vacuum F (Γ z) g z H)
    (d : ∀ z ∈ F.region, DifferentiableAt ℝ f z) :
    (∀ z ∈ F.region, Conserved F (Γ z) g z (mix κ (square H) f)) ↔
      ∃ C : ℝ, ∀ z ∈ F.region, f z = C - κ * invariant H z / 4 := by
  have c := combine κ 4 (f := invariant H)
    (fun z i => varying_trace (square_diff (h z i).2.1)) d
  have b (z : U) (i : z ∈ F.region) := conserved_iff (κ := κ) i (l z i)
    (fun y j => (h y j).1) (h z i) (d z i)
  constructor
  · intro a
    obtain ⟨C,r⟩ := c.mp (fun z i => (b z i).mp (a z i))
    exact ⟨C/4,fun z i => by linarith only [r z i]⟩
  rintro ⟨C,r⟩ z i
  apply (b z i).mpr
  exact c.mpr ⟨4*C,fun y j => by linarith only [r y j]⟩ z i

end Source
end
end Radar.Optics
