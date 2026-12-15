import ReturnTrigger
import EchoBracket
import OneSend

/-! Place a second launch at a charged return. The
two races then give the same direction, for each fixed count
at sufficiently small times. -/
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

open Menu

def checkpoint (c : ℝ) (n : ℕ) := arrivalOf (arrival p d) (c^2) (repeats n)

theorem red_plan {X : Type*} (P B : Set X) (n : ℕ) : plans P B (repeats n) = List.replicate n P := by
  simp [repeats,plans]

theorem next_run (c : ℝ) (n : ℕ) (t : ℝ) :
    checkpoint p d c (n+1) t = arrival p d (checkpoint p d c n t) := by
  unfold checkpoint
  rw [show repeats (n+1) = false :: repeats n from List.replicate_succ]
  exact (end_blue _ _ _ _).2

include hc

theorem marker (n : ℕ) : ∀ᶠ t in 𝓝[>] 0,
    let y := checkpoint p d c n t
    ReturnAt p d (List.replicate n Red) t y ∧ y < c^2*t ∧
      ReturnAt p d [Blue] y (c^2*y) ∧ ReturnAt p d [Red,Blue] y (c^2*arrival p d y) := by
  have i := one_lt_pow₀ hc (by decide : 2 ≠ 0)
  have h := Menu.short (quartic_limit p d)
  have near : Tendsto (checkpoint p d c n) (𝓝[>] 0) (𝓝[>] 0) := by
    induction n with
    | zero => exact tendsto_id
    | succ n ih =>
      convert (red_small p d).comp ih using 1
      exact funext (next_run p d c n)
  have b := blue_soon p d hc
  filter_upwards [each_word p d hc (repeats n),Menu.earlier i h
    (w := repeats n) (v := [true]) (.inl (red_depth n)),
    near.eventually b,near.eventually (red_soon p d),((red_small p d).comp near).eventually b]
    with t j k a l m
  rw [red_plan] at j
  exact ⟨j,k,a,l.next m⟩

theorem early_checkpoint {n : ℕ} (a : upTo s (c^2) n) : ∀ᶠ t in 𝓝[>] 0,
    let y := checkpoint p d c n t
    c^2*y < arrival p d (c^2*t) ∧
      c^2*arrival p d y < arrival p d (c^2*arrival p d t) := by
  have u := low (one_lt_pow₀ hc (by decide : 2 ≠ 0)) (Menu.short (quartic_limit p d)) a
  filter_upwards [u,(red_small p d).eventually u] with t b j
  rw [(end_blue _ _ _ _).1] at b
  rw [(end_blue _ _ _ _).1,(end_blue _ _ _ _).2] at j
  exact ⟨b,j⟩

theorem late_checkpoint {n : ℕ} (a : ¬upTo s (c^2) n) : ∀ᶠ t in 𝓝[>] 0,
    let y := checkpoint p d c n t
    arrival p d (c^2*t) < c^2*y ∧
      arrival p d (c^2*arrival p d t) < c^2*arrival p d y := by
  have u := high d (one_lt_pow₀ hc (by decide : 2 ≠ 0)) (Menu.short (quartic_limit p d)) a
  filter_upwards [u,(red_small p d).eventually u] with t b j
  rw [(end_blue _ _ _ _).1] at b
  rw [(end_blue _ _ _ _).1,(end_blue _ _ _ _).2] at j
  exact ⟨b,j⟩

end
end Radar.Radiation.Signal
