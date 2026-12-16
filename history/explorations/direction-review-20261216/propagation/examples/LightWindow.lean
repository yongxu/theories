import BlockTrace

/-! A single early interval supports arbitrary
finite histories so long as the last neutral return remains
inside it. No intersection over an infinite set of route bounds
is used. -/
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

namespace Memory
open Counting
variable {n N : ℕ} {y₀ : ℝ}

def Window (c z : ℝ) :=
  Sharp (arrival p d) s z ∧ ReadyRed p d z ∧ ∀ t ∈ Ioc 0 z,
    t ∈ openRun s ∧ ReturnAt p d [guide e c s '' Ioo 0 1] t (c^2*t)

variable {p d}

theorem blue_inside (m : 1 < c^2) (a : 0 < t)
    (b : BlueTimes (c^2) t N ≤ z) (l : n ≤ N) :
    BlueTimes (c^2) t n ∈ Ioc 0 z := by
  exact ⟨mul_pos (pow_pos (one_pos.trans m) _) a,
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ m.le l) a.le).trans b⟩

theorem Window.neutral (w : Window p d c z) (m : 1 < c^2) (a : 0 < t)
    (b : BlueTimes (c^2) t N ≤ z) :
    Train send (Direct p d) Lab Blue ((Qth).path t)
      (fun j => (Qth).path (BlueTimes (c^2) t j)) N := by
  have h : BlueTimes (c^2) t 0 = t := by simp [BlueTimes]
  have y := train_of_steps p d Blue (BlueTimes (c^2) t) N
    (w.2.2 _ (blue_inside m a b (Nat.zero_le N))).1 (by
      intro i l
      have j := blue_inside m a b l.le
      rw [show BlueTimes (c^2) t (i+1) = c^2*BlueTimes (c^2) t i by
        rw [BlueTimes,BlueTimes,pow_succ' (c^2) i,mul_assoc]]
      exact ⟨lt_mul_of_one_lt_left j.1 m,(w.2.2 _ j).2⟩)
  rw [h] at y
  exact y

theorem Window.charged (w : Window p d c z) (l : y₀ ≤ z)
    (r : Stops (arrival p d) t y₀ n) :
    (arrival p d)^[n] t ∈ openRun s ∧ (arrival p d)^[n+1] t ∈ openRun s := by
  have e (i : ℕ) (b : i ≤ n) : (arrival p d)^[i] t ∈ Ioc 0 z := by
    have k := r.covers b
    exact ⟨k.1,k.2.trans l⟩
  refine ⟨(w.2.2 _ (e n le_rfl)).1,?_⟩
  rw [Function.iterate_succ_apply']
  exact (w.2.1 _ (e n le_rfl)).1

variable (p d)
include hc

theorem light_window : ∀ᶠ z in 𝓝[>] 0, Window p d c z := by
  obtain ⟨r,i,v⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((small_run d).and (blue_soon p d hc))
  filter_upwards [sharp d (quartic_limit p d),red_live p d,Ioo_mem_nhdsGT i] with z a b l
  exact ⟨a,b,fun _ k => v ⟨k.1,k.2.trans_lt l.2⟩⟩

end Memory
end
end Radar.Radiation.Signal
