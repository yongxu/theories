import ZeroCrossing
import TwoGates

/-! Two local integrals over the same pulse. No simultaneous
clocks, no resolved polarization, no distance estimates and
no prescribed receiver velocities or frequency labels. -/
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

variable [FiniteDimensional ℝ V]

def Between (g : Metric V) (r : W → ℝ) (F : W → (Op)) (e : V) (R H : ℝ → ℝ) :=
  ∀ s ∈ Ioo (0:ℝ) 1, ∀ t ∈ uIcc (R s) (H s), OpenPath g r F (event e s t)

theorem exchange (one : ‖e‖ = 1) (h : 0 < t) (le : t ≤ T)
    (m : ∀ z ∈ Icc t T, OpenPath g r F (event e s z))
    (other : Module.finrank ℝ (W) ≠ 4) :
    density g r F e s t = density g r F e s T := by
  have d := flat_on le (fun z i => rate_squared one (h.trans_le i.1) (m z i) other)
  exact congrArg Real.sqrt d.symm

theorem Between.same (w : Between g r F e R H) (one : ‖e‖ = 1)
    (i : s ∈ Ioo (0:ℝ) 1) (z : 0 < R s) (q : 0 < H s)
    (other : Module.finrank ℝ (W) ≠ 4) :
    density g r F e s (R s) = density g r F e s (H s) := by
  have t := w s i
  rcases le_total (R s) (H s) with m|m
  · rw [uIcc_of_le m] at t
    exact exchange one z m t other
  rw [uIcc_of_ge m] at t
  exact (exchange one q m t other).symm

theorem counters (one : ‖e‖ = 1) (p : Passage g r F e R C₀ M)
    (q : Passage g r F e H D N) (w : Between g r F e R H)
    (other : Module.finrank ℝ (W) ≠ 4) : ∀ s ∈ Icc (0:ℝ) 1, Early M s = Early N s := by
  have v (s) (i : s ∈ Ioo (0:ℝ) 1) : HasDerivAt (M-N) 0 s := by
    have x := p.per_front one i (w s i _ left_mem_uIcc)
    have y := q.per_front one i (w s i _ right_mem_uIcc)
    rw [w.same one i (p.inside _ i) (q.inside _ i) other] at x
    simpa only [sub_self] using x.sub y
  exact fun _ i => common_rate p.counter q.counter v i

theorem pulse_test (one : ‖e‖ = 1) (p : Passage g r F e R C₀ M)
    (q : Passage g r F e H D N) (w : Between g r F e R H)
    (m : M 1-M 0 ≠ N 1-N 0) : Module.finrank ℝ (W) = 4 :=
  Classical.byContradiction fun other => m (counters one p q w other 1 (right_mem_Icc.mpr zero_le_one))

theorem two_gates (one : ‖e‖ = 1) (p : Passage g r F e R C₀ M)
    (q : Passage g r F e H D N) (w : Between g r F e R H)
    (i : s ∈ Icc 0 1) (j : u ∈ Icc 0 1) {a b c d : ℝ}
    (m : contrast (units a b M) (units c d N) s u ≠ 0) : Module.finrank ℝ (W) = 4 := by
  by_contra other
  exact m (by rw [rescaled,no_contrast (counters one p q w other) i j,mul_zero])

end Cone
end
end Radar.Maxwell
