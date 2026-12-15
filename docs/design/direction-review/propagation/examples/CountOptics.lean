import TrainPair

/-! The charged pulse completes a finite but not
preassigned number of immediate direct trips. The neutral
pulse returns at powers of the same dilation. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {s r z t w : ℝ}
  (p : g.Basis3 e a b) (d : s^2 = 1)
local notation "K" => ((1,e) : ℝ × V)

variable [FiniteDimensional ℝ V] {c : ℝ} (hc : 1 < c) {x y : ℝ × V}
local notation "send" => (signalOrder g e d)
local notation "Pth" => (flight p d 1)
local notation "Qth" => (flight p d 0)
local notation "Lab" => (marked p d 0)
local notation "Red" => (marked p d 1)
local notation "Blue" => (guide e c s '' Ioo 0 1)

open Counting

include hc

theorem counted (j : ℕ) : ∀ᶠ t in 𝓝[>] 0, ∀ n,
    Stops (arrival p d) t ((c^2)^j*t) n → CountAt send Lab Red Blue ((Qth).path t) j n := by
  filter_upwards [one_pair p d hc j] with t g
  intro n b
  obtain ⟨m,r,h⟩ := g
  rw [b.only r]
  exact h.last

theorem counted_three (j : ℕ) : ∀ᶠ t in 𝓝[>] 0, ∀ m n k,
    Blocks (arrival p d) t ((c^2)^j) m n k →
      Record send Lab Red Blue ((Qth).path t) j m n k := by
  filter_upwards [counted p d hc j,counted p d hc (2*j),counted p d hc (3*j)] with t a b f
  intro m n k h
  rw [Nat.mul_comm 2 j,pow_mul] at b
  rw [Nat.mul_comm 3 j,pow_mul] at f
  exact ⟨a _ h.1,by rw [Nat.mul_comm 2 j];exact b _ h.2.1,
    by rw [Nat.mul_comm 3 j];exact f _ h.2.2⟩

end
end Radar.Radiation.Signal
