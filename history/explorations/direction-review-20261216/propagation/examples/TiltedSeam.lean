import TiltedEnergy

/-! The two terms have separated supports for a positive delay.
All comparisons here hold in a neighborhood, including at the
onset of the old pulse and the end of the added one. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace SideWave
open Dark
variable (S : Sheet g) (o : ℝ × V) (d : ℝ) {e a b : V} (p : g.Basis3 e a b)

variable [FiniteDimensional ℝ V]

theorem early (i : x ∈ S.zone) (past : S.α x < 0) :
    total S o d =ᶠ[𝓝 x] addedField S o d := by
  filter_upwards [S.open_zone.mem_nhds i,
    S.alpha_smooth.continuous.continuousAt.eventually (Iio_mem_nhds past)] with y j h
  rw [total,S.amplitude,(off S j (le_of_lt h)).2.2,zero_smul,zero_add]

include p in
theorem late (a : 0 < phase S o d x) :
    total S o d =ᶠ[𝓝 x] S.emitter (S.strength glow) := by
  filter_upwards [(phase_smooth S o d p).continuous.continuousAt.eventually
    (Ioi_mem_nhds a)] with y j
  rw [total,dark_at S o d (le_of_lt j),add_zero]

theorem still (i : x ∈ S.zone) (a : 0 < phase S o d x) :
    ∀ᶠ y in 𝓝 x, (gauge S o d p).grad p y = 0 := by
  filter_upwards [S.open_zone.mem_nhds i,
    (phase_smooth S o d p).continuous.continuousAt.eventually
      (Ioi_mem_nhds a)] with y j h
  apply g.nondegenerate
  intro v
  have z : (gauge S o d p).rate =ᶠ[𝓝 y] (fun _ => 1) := unchanged S o d p j h
  rw [← LocalFrame.Units.gradient,LocalFrame.D,z.fderiv_eq]
  simp

theorem same_ricci (i : x ∈ S.zone) (a : 0 < phase S o d x) :
    (gauge S o d p).frame.ricci p x = (S.frame start).ricci p x := by
  have f := still S o d p i a
  have h : (gauge S o d p).hess p x = 0 :=
    LinearMap.ext ((gauge S o d p).stationary p x f)
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro w
  rw [(gauge S o d p).ricci p i,untouched S o d p i a.le,h,f.self_of_nhds]
  simp

end SideWave
end
end Radar.Optics
