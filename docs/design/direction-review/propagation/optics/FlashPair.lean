import FlashMeter
import Five

/-! Exact pulse integrals in one expanding model and in every
finite spatial dimension at least two with frozen width. -/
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

variable {s u : ℝ} {R C₀ M D N H : ℝ → ℝ} {v : ℝ × V}

open Relay.Lattice
variable [FiniteDimensional ℝ V]

def Results (g : Metric V) (r : W → ℝ) (e p : V) (y : ℝ) :=
  ‖e‖ = 1 ∧ Between g r (flash g e p) e (fun _ => 1) (fun _ => 2) ∧
    Watch g r (flash g e p) e 1 (1/30) ∧ Watch g r (flash g e p) e 2 y ∧
    ∀ t : ℝ, 0 < t → ∀ s : ℝ, flash g e p (event e s t) ≠ 0 ↔ s ∈ Ioo (0:ℝ) 1

theorem expanding (d : Plane g e p) (rank : Module.finrank ℝ (W) = 4) :
    Results g (fun _ => 1) e p (1/60) := by
  have w := static g rank
  refine ⟨plane_unit d.pp,joined d w packet_diff (fun _ _ => zero_lt_one) (fun _ _ => zero_lt_two),?_,?_,
    fun _ h _ => ⟨fun m => Classical.byContradiction fun n => m (dark d n h),
      fun i => bright d i h⟩⟩
  · convert total d w zero_lt_one zero_lt_one (fun _ => rfl) using 1
    norm_num
  convert total d w zero_lt_two zero_lt_one (fun _ => rfl) using 1
  norm_num

theorem constant_width (d : Plane g e p) :
    Results g frozen e p (1/30) := by
  have w := fixed g
  have m := plane_unit d.pp
  refine ⟨m,joined d w packet_diff (fun _ _ => zero_lt_one) (fun _ _ => zero_lt_two),?_,?_,
    fun _ h _ => ⟨fun z => Classical.byContradiction fun n => z (dark d n h),
      fun i => bright d i h⟩⟩
  · convert total d w zero_lt_one (inv_pos.mpr zero_lt_one)
      (fun _ => by rw [frozen,event_radius e m zero_lt_one]) using 1
    norm_num
  convert total d w zero_lt_two (inv_pos.mpr zero_lt_two)
    (fun _ => by rw [frozen,event_radius e m zero_lt_two]) using 1
  norm_num

theorem pick_plane (g : Metric V) (rank : 2 ≤ Module.finrank ℝ V) :
    ∃ e p, Plane g e p := by
  haveI : Nontrivial V := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℝ V)
  obtain ⟨x,h⟩ := exists_ne (0 : V)
  obtain ⟨y,z,q⟩ := missing (g.dot (unit x)) (by rw [Module.finrank_self]; omega)
  exact ⟨_,_,g.dot_unit h,g.unit_right q,g.dot_unit z⟩

omit [FiniteDimensional ℝ V] in
theorem pulse_examples :
    (∃ e p, Results (euclidean 3) (fun _ => 1) e p (1/60)) ∧
    ∀ n : ℕ, 2 ≤ n → ∃ e p, Results (euclidean n) frozen e p (1/30) := by
  constructor
  · obtain ⟨e,p,d⟩ := pick_plane (euclidean 3) (by simp [E])
    exact ⟨_,_,expanding d (by simp [E])⟩
  intro n h
  obtain ⟨e,p,d⟩ := pick_plane (euclidean n) (by simpa [E])
  exact ⟨_,_,constant_width d⟩

end Cone
end
end Radar.Maxwell
