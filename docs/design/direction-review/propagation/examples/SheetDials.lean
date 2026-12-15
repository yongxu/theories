import SheetStation
import SmoothFlashes

/-! Two proper-time records and two independent amplitude counters.
All four functions can be written without any reference to the
ambient dimension. Both trajectories run in the very same chart. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Sheet
variable (S : Sheet g)

variable [FiniteDimensional ℝ V] (m : Potential)

open Maxwell.Cone
variable {j : ℝ}

def engine (j : ℝ) := (Mass.fromPulse j smooth_flashes).make 0
def nearRate (j s : ℝ) := Real.sqrt (2*Mass.amount j flashes s)
def farRate (j s : ℝ) := Real.sqrt (2*(1+Mass.amount j flashes s/(2+max s 0)))
def nearCount := totalTo (atRest flashes)
def farCount := totalTo (aboard flashes)

def observes (j : ℝ) (R D N : ℝ → ℝ) :=
  Detector (S.frame (engine j)) g S.α (fun _ => S.k) (S.arm (S.strength flashes))
    (S.station R) (totalTo D) N

omit [FiniteDimensional ℝ V] in
theorem value_here (j s r : ℝ) :
    S.B (engine j) (S.pointAt s r) = Mass.amount j flashes s / r := by
  rw [B,S.at_coord]
  simp [engine,Mass.make,Mass.fromPulse]

theorem coupled (n : S.active = 2) (pos : 0 < j) :
    S.Solution (engine j) (S.strength flashes) j 0 :=
  S.make_solution (Mass.fromPulse j smooth_flashes) flashes pos n (.inl rfl)
    (smooth_flashes.differentiable (by simp)) (Mass.amount_rate j smooth_flashes.continuous)

theorem stations (n : S.active = 2) (a : S.FutureAxes) (pos : 0 < j) :
    S.observes j (fun _ => 1) (nearRate j) nearCount ∧
    S.observes j cruise (farRate j) farCount := by
  have act := S.coupled n pos
  have k : Continuous (Mass.amount j flashes) := (Mass.fromPulse j smooth_flashes).smooth.continuous
  constructor
  · have c : Continuous (nearRate j) := (continuous_const.mul k).sqrt
    apply act.reads a (fun _ _ => zero_lt_one) c (smooth_rest smooth_flashes.continuous)
    intro s i
    exact ⟨0,Mass.amount j flashes s,hasDerivAt_const _ _,by simp [station,S.value_here],
      Mass.amount_pos pos _ i.1.le,rfl,by simp [atRest]⟩
  have den (s : ℝ) : 0 < 2+max s 0 := add_pos_of_pos_of_nonneg zero_lt_two (le_max_right _ _)
  have c : Continuous (farRate j) :=
    (continuous_const.mul (continuous_const.add (k.div (by fun_prop) (fun _ => (den _).ne')))).sqrt
  apply act.reads a (fun _ i => away i) c (smooth_aboard smooth_flashes.continuous)
  intro s i
  refine ⟨1,1+Mass.amount j flashes s/cruise s,(hasDerivAt_id' s).const_add 2,
    by rw [station,S.value_here],add_pos one_pos (div_pos (Mass.amount_pos pos _ i.1.le) (away i)),
    ?_,?_⟩
  · rw [farRate,cruise,max_eq_left i.1.le]
  rw [aboard,cruise,max_eq_left i.1.le]

end Sheet
end
end Radar.Optics
