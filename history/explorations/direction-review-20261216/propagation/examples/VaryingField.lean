import DarkDirections

/-! Field variation guarantees a usable light direction at
one of these very two events. This needs neither curvature nor
a specified dimension. A fixed coupling can then be read as a ratio. -/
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

variable {y : U}

theorem space_lower (l : ∀ z ∈ F.region, Levi F g z (Γ z))
    (m : ∀ z ∈ F.region, Vacuum F (Γ z) g z H) (i : z ∈ F.region) (j : y ∈ F.region)
    (o : invariant H z ≠ invariant H y) : 1 < Module.finrank ℝ V := by
  by_contra! n
  have zero (u : U) : calibrated 0 H 0 u = 0 := by simp [calibrated,mix]
  have q (u : U) (a : u ∈ F.region) : Fits F (Γ u) g u H 1 (calibrated 0 H 0) := by
    have h := allowed l m 0 0 u a
    exact ⟨h.1,fun w => by rw [h.2.1 w,dark_small n (m u a).1 w,zero_mul,one_mul],h.2.2⟩
  have e := (equal_trace l m q i j).mp (by rw [zero,zero])
  have r := (e.resolve_right (not_or.mpr ⟨one_ne_zero,o⟩))
  rw [Module.finrank_prod,Module.finrank_self] at r
  omega

theorem witness (l : ∀ z ∈ F.region, Levi F g z (Γ z))
    (m : ∀ z ∈ F.region, Vacuum F (Γ z) g z H) (i : z ∈ F.region) (j : y ∈ F.region)
    (o : invariant H z ≠ invariant H y) :
    ∃ u, (u = z ∨ u = y) ∧ ∃ w : V, electricSq g (H u) (‖w‖,w) ≠ 0 := by
  by_contra! d
  have n := space_lower l m i j o
  apply o
  unfold invariant square
  rw [dark_large n (m z i).1 (d z (Or.inl rfl)),dark_large n (m y j).1 (d y (Or.inr rfl))]

theorem read_coupling (l : ∀ z ∈ F.region, Levi F g z (Γ z))
    (m : ∀ z ∈ F.region, Vacuum F (Γ z) g z H) (i : z ∈ F.region) (j : y ∈ F.region)
    (o : invariant H z ≠ invariant H y) :
    ∃ u, (u = z ∨ u = y) ∧ ∃ w : V,
      let k : W := (‖w‖,w)
      electricSq g (H u) k ≠ 0 ∧
        ∀ (Y : U → (Op)) (κ : ℝ), (∀ p ∈ F.region, RayBalance g (Y p) (H p) κ) →
          κ = g.tensor (Y u k) k / electricSq g (H u) k := by
  obtain ⟨u,a,w,b⟩ := witness l m i j o
  have v : u ∈ F.region := a.elim (fun r => r.symm ▸ i) (fun r => r.symm ▸ j)
  exact ⟨u,a,w,b,fun Y κ t => (eq_div_iff b).mpr (t u v w).symm⟩

end Source
end
end Radar.Optics
