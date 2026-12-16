import QuarterTurn
import Five

/-! Identical angular record in either case. The time and
energy data diverge in the flat example and compensate exactly
in the example with constant transverse size. -/
namespace Radar.Maxwell
noncomputable section
open Filter Topology LinearMap
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x k a b : ℝ × V} {A : (ℝ × V) →ₗ[ℝ] (ℝ × V)}

variable {r : (ℝ × V) → ℝ} {F : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {C : (ℝ × V) → (ℝ × V) → (ℝ × V)}
  {P Q : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

namespace Cone
open Metric Set
local notation "O" => ((1,0) : ℝ × V)
variable {e p q : V} {t T : ℝ}

open Relay.Lattice
variable [FiniteDimensional ℝ V]

def TwoStops (g : Metric V) (r : W → ℝ) (F : W → (Op)) (e : V)
    (c d : ℝ → ℝ) (m n : ℝ) :=
  ‖e‖ = 1 ∧ band g r F e 1 2 1 ∧ Clock r e 1 1 c ∧ Clock r e 2 1 d ∧
    First g r F e 1 1 ∧ First g r F e 2 1 ∧
    signal g r F e 1 0 * (c 1 - c 0)^2 = m ∧ signal g r F e 2 0 * (d 1 - d 0)^2 = n

theorem separate (s : g.Triad e p q) (rank : Module.finrank ℝ (W) = 4) :
    TwoStops g (fun _ => 1) (field g e p q) e id id 1 (1/4) := by
  have w := static g rank
  refine ⟨plane_unit s.ee,run s w 1 zero_lt_one 2,flat_clock _ _ _,flat_clock _ _ _,
    quarter s w zero_lt_one,quarter s w zero_lt_two,?_,?_⟩
  · rw [initial_power s w zero_lt_one]
    norm_num
  rw [initial_power s w zero_lt_two]
  norm_num

theorem together (s : g.Triad e p q) :
    TwoStops g frozen (field g e p q) e (fun u => (1:ℝ)⁻¹*u) (fun u => (2:ℝ)⁻¹*u) 1 1 := by
  have w := fixed g
  have one := plane_unit s.ee
  refine ⟨one,run s w 1 zero_lt_one 2,frozen_clock zero_lt_one one 1,
    frozen_clock zero_lt_two one 1,quarter s w zero_lt_one,quarter s w zero_lt_two,?_,?_⟩
  · rw [initial_power s w zero_lt_one,frozen,event_radius e one zero_lt_one]
    norm_num
  rw [initial_power s w zero_lt_two,frozen,event_radius e one zero_lt_two]
  norm_num

omit [FiniteDimensional ℝ V] in
theorem two_examples :
    (∃ e p q, TwoStops (euclidean 3) (fun _ => 1) (field (euclidean 3) e p q) e id id 1 (1/4)) ∧
    (∃ e p q, TwoStops (euclidean 4) frozen (field (euclidean 4) e p q) e
      (fun u => (1:ℝ)⁻¹*u) (fun u => (2:ℝ)⁻¹*u) 1 1) := by
  have m : (euclidean 3).Three := Metric.of_rank (by simp [E])
  have n := m.spacetime
  obtain ⟨e,p,q,z⟩ := m
  obtain ⟨i,j,k,w,_⟩ := attained
  exact ⟨⟨e,p,q,separate z.toTriad n⟩,⟨i,j,k,together w⟩⟩

end Cone
end
end Radar.Maxwell
