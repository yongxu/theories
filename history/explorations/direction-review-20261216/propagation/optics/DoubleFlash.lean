import TwoGates
import OnePulse
import Increments

/-! A moving and a stationary receiver can compare the relative
amounts of two flashes. Allow arbitrary shapes on both live intervals. -/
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

def LitTime (s : ℝ) := s ∈ Ioo (0:ℝ) (1/3) ∨ s ∈ Ioo (2/3:ℝ) 1

def blink (s : ℝ) := packet (3*s) - packet (3*s-2)

theorem blink_diff : Differentiable ℝ blink := by
  intro z
  have h := ((hasDerivAt_id' z).const_mul (3:ℝ)).differentiableAt
  have a := (packet_diff (3*z)).comp z h
  have b := (packet_diff (3*z-2)).comp z (h.sub_const 2)
  exact a.sub b

theorem blink_on (s : ℝ) : blink s ≠ 0 ↔ LitTime s := by
  have a : 3*s ∈ Ioo (0:ℝ) 1 ↔ s ∈ Ioo (0:ℝ) (1/3) := by
    simp only [mem_Ioo]; constructor <;> rintro ⟨x,y⟩ <;> constructor <;> linarith
  have b : 3*s-2 ∈ Ioo (0:ℝ) 1 ↔ s ∈ Ioo (2/3:ℝ) 1 := by
    simp only [mem_Ioo]; constructor <;> rintro ⟨x,y⟩ <;> constructor <;> linarith
  unfold blink LitTime
  rw [← a,← b]
  by_cases i : 3*s ∈ Ioo (0:ℝ) 1
  · have j : 3*s-2 ∉ Ioo (0:ℝ) 1 := fun z => by linarith [i.2,z.1]
    simp [pulse_off j,(pulse_pos i).ne',i]
  rw [pulse_off i,zero_sub,neg_ne_zero]
  by_cases j : 3*s-2 ∈ Ioo (0:ℝ) 1
  · simp [j,(pulse_pos j).ne']
  simp [pulse_off j,i,j]

def totalTo (w : ℝ → ℝ) (s : ℝ) := ∫ t in (0:ℝ)..s, w t

theorem total_deriv {w : ℝ → ℝ} (h : Continuous w) (s : ℝ) :
    HasDerivAt (totalTo w) (w s) s :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 s)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

theorem total_cont {w : ℝ → ℝ} (h : Continuous w) : Continuous (totalTo w) :=
  continuous_iff_continuousAt.mpr fun s => (total_deriv h s).continuousAt

theorem increases {w : ℝ → ℝ} (h : Continuous w) (lt : s < u)
    (z : ∀ y ∈ Ioo s u, 0 < w y) : 0 < totalTo w u - totalTo w s := by
  obtain ⟨b,i,m⟩ := exists_hasDerivAt_eq_slope (totalTo w) w lt (total_cont h).continuousOn
    (fun y _ => total_deriv h y)
  rw [eq_div_iff (sub_pos.mpr lt).ne'] at m
  exact m ▸ mul_pos (z b i) (sub_pos.mpr lt)

end Cone
end
end Radar.Maxwell
