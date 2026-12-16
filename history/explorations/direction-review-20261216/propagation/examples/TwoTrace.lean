import SourceRecovery

/-! A test immune to the one constant. Specify two events
without presuming that their field invariants differ.
The two degenerate branches must remain in the statement. -/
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

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
theorem corrected_trace (κ : ℝ) (H : U → (Op)) (C : ℝ) (z : U) :
    let n : ℝ := Module.finrank ℝ (W)
    trace ℝ (W) (calibrated κ H C z) =
      C * n + (4-n) * κ * invariant H z / 4 := by
  rw [calibrated,trace_mix]
  unfold invariant
  ring

theorem two_events (l : ∀ z ∈ F.region, Levi F g z (Γ z))
    (h : ∀ z ∈ F.region, Vacuum F (Γ z) g z H)
    (a : ∀ z ∈ F.region, Fits F (Γ z) g z H κ S)
    (i : z ∈ F.region) (j : y ∈ F.region) :
    4 * (trace ℝ (W) (S z) - trace ℝ (W) (S y)) =
      (4 - (Module.finrank ℝ (W) : ℝ)) * κ * (invariant H z - invariant H y) := by
  obtain ⟨C,e⟩ := only l h a
  rw [e z i,e y j,corrected_trace,corrected_trace]
  ring

theorem equal_trace (l : ∀ z ∈ F.region, Levi F g z (Γ z))
    (h : ∀ z ∈ F.region, Vacuum F (Γ z) g z H)
    (a : ∀ z ∈ F.region, Fits F (Γ z) g z H κ S)
    (i : z ∈ F.region) (j : y ∈ F.region) :
    trace ℝ (W) (S z) = trace ℝ (W) (S y) ↔
      Module.finrank ℝ (W) = 4 ∨ κ = 0 ∨ invariant H z = invariant H y := by
  have r := two_events l h a i j
  have e : 4 - (Module.finrank ℝ (W) : ℝ) = 0 ↔ Module.finrank ℝ (W) = 4 := by
    rw [sub_eq_zero,eq_comm]
    norm_cast
  rw [← sub_eq_zero,← mul_eq_zero_iff_left (by norm_num : (4:ℝ) ≠ 0),r,
    mul_eq_zero,mul_eq_zero,e,sub_eq_zero,or_assoc]

end Source
end
end Radar.Optics
