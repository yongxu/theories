import SideLaunch

/-! The transverse difference can be isolated without
knowing the wave component. A nonzero difference then removes
that component from the first reading as well. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Sheet
open Source Extra
variable {S : Sheet g} {m : Potential} {κ Λ : ℝ}
  {A : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {B : (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {T : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

variable [FiniteDimensional ℝ V]
local notation "q" => (S.electric A)

variable {y : ℝ × V}
local notation "Y" => (S.raisedRic m)
local notation "G" => (S.baseRic m)
local notation "Z" => (S.sideRic m)
local notation "C" => (S.offset m A κ)
local notation "M" => (S.magnetic A)
local notation "N" => (Module.finrank ℝ (LinearMap.range S.P))

variable (h : S.Interacts m A κ) (i : x ∈ S.zone)

private theorem rider_base (a : S.Rider u) :
    g.tensor (Y x u) u = S.beamRic m x * S.α u ^ 2 + G x := by
  rw [S.lower_Ric,S.contracted,S.h_apply,a.screen,map_zero,LinearMap.zero_apply]
  linear_combination G x * a.balance

private theorem tilted_base (a : S.SideLaunch u v) :
    g.tensor (Y x v) v =
      (g.tensor u v)^2*g.tensor (Y x u) u + Z x * (1-(g.tensor u v)^2) := by
  obtain ⟨b,c,d⟩ := a.slots
  rw [S.lower_Ric,S.contracted,b,c,d,rider_base a.rider]
  linear_combination (g.tensor u v)^2 * G x * a.rider.balance

include h i

theorem Interacts.tilt_difference (a : S.SideLaunch u v) :
    electricSq g (A x) v = (g.tensor u v)^2 * electricSq g (A x) u +
      ((g.tensor u v)^2 - 1) * M x := by
  have b := tilted_base (m := m) (x := x) a
  rw [h.diagonal i,h.diagonal i,a.rider.unit,a.unit,h.active i] at b
  apply mul_left_cancel₀ h.positive.ne'
  change κ * -g.tensor (A x v) (A x v) = κ * (_ * -g.tensor (A x u) (A x u) +
    _ * -g.tensor (A x S.a) (A x S.a))
  linear_combination b

theorem Interacts.clean_reading (a : S.Rider u) (b : M x ≠ 0) :
    electricSq g (A x) u = q x ^ 2 := by
  have t := rider_base (m := m) (x := x) a
  rw [h.diagonal i,a.unit,h.beam_zero i b] at t
  apply mul_left_cancel₀ h.positive.ne'
  unfold offset at t
  unfold electricSq
  linarith only [t]

end Sheet
end
end Radar.Optics
