import TiltedLaw
import TiltedMaxwell

/-! Check Maxwell and Einstein on the full connected region,
including both wavefronts. Every causal path can still be used. -/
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

theorem alternative_solution (delay : 0 < d) (n : S.active = 2) :
    Electrovac (gauge S o d p).frame p (total S o d) 2 0 := by
  refine ⟨?_,gravity S o d p delay n⟩
  intro y i
  rcases lt_or_ge (S.α y) 0 with neg|pos
  · exact vacuum_near (early_vacuum S o d p i neg) (early S o d i neg) rfl rfl
  have a := lt_of_lt_of_le (add_pos_of_pos_of_nonneg delay pos) (delayed S o d i)
  have u := replacing S o d p i a
  exact vacuum_near ((original S p n).free y i) (late S o d p a) u.1 u.2

theorem common_region (i : x ∈ S.zone) (pos : -d < S.α x) :
    let A := gauge S o d p
    ∀ᶠ y in 𝓝 x, y ∈ S.zone ∧ A.frame.vec y = (S.frame start).vec y ∧
      total S o d y = S.emitter (S.strength glow) y := by
  have r := lt_of_lt_of_le (show 0 < d + S.α x by linarith) (delayed S o d i)
  filter_upwards [S.open_zone.mem_nhds i,(phase_smooth S o d p).continuous.continuousAt.eventually
    (Ioi_mem_nhds r),late S o d p r] with y j t q
  exact ⟨j,(replacing S o d p j t).1,q⟩

end SideWave
end
end Radar.Optics
