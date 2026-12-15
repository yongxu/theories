import ConstantShift
import OneReading

/-! Do not assume the shape of the response tensor.
A symmetric tensor measured only on light rays is determined
up to a scalar. Read it at rest to recover a regular function. -/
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

def residual (g : Metric V) (S H : U → (Op)) (κ : ℝ) (u : W) (z : U) :=
  g.tensor (S z u) u - κ * electricSq g (H z) u

theorem smooth_residual (g : Metric V) (κ : ℝ) (u : W) (b : Columns S z)
    (d : Columns H z) : DifferentiableAt ℝ (residual g S H κ u) z :=
  (slot g (b u) u).differentiableAt.sub
    (((pair_deriv g (d u) (d u)).differentiableAt.neg).const_mul κ)

omit [FiniteDimensional ℝ V] in
theorem preserved (i : z ∈ F.region) (p : ∀ y ∈ F.region, S y = H y)
    (q : Conserved F Ω g z S) : Conserved F Ω g z H := by
  obtain ⟨h,P,m,c⟩ := q
  refine ⟨fun v => (h v).congr_of_eventuallyEq ?_,P,?_,c⟩
  · filter_upwards [F.opened.mem_nhds i] with y j using by rw [p y j]
  intro u v w
  have r := F.D_congr i (f := fun y => g.tensor (S y v) w)
    (g := fun y => g.tensor (H y v) w) (fun y j => by dsimp only;rw [p y j]) u
  rw [m,r,p z i]

def Fits (F : LocalFrame U (ℝ × V)) (Ω : W → W → W) (g : Metric V) (z : U)
    (H : U → (Op)) (κ : ℝ) (S : U → (Op)) :=
  (∀ v w, g.tensor (S z v) w = g.tensor (S z w) v) ∧
    RayBalance g (S z) (H z) κ ∧ Conserved F Ω g z S

def calibrated (κ : ℝ) (H : U → (Op)) (C : ℝ) : U → (Op) :=
  mix κ (square H) (fun z => C - κ * invariant H z / 4)

theorem only (l : ∀ z ∈ F.region, Levi F g z (Γ z))
    (h : ∀ z ∈ F.region, Vacuum F (Γ z) g z H)
    (a : ∀ z ∈ F.region, Fits F (Γ z) g z H κ S) :
    ∃ C, ∀ z ∈ F.region, S z = calibrated κ H C z := by
  have t : g.tensor O O = 1 := by simp [Metric.tensor_apply]
  let f := residual g S H κ O
  have d (z : U) (i : z ∈ F.region) : DifferentiableAt ℝ f z :=
    smooth_residual g κ O (a z i).2.2.1 (h z i).2.1
  have e (z : U) (i : z ∈ F.region) : S z = mix κ (square H) f z :=
    (a z i).2.1.shift (a z i).1 (h z i).1 t
  obtain ⟨C,b⟩ := (single_shift κ l h d).mp
    (fun z i => preserved i e (a z i).2.2)
  refine ⟨C,fun z i => ?_⟩
  rw [e z i,calibrated,mix,mix,b z i]

end Source
end
end Radar.Optics
