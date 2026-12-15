import DarkShift

/-! A sharp counter is determined by comparisons in the mixing cone.
The formula for a binary measurement is obtained from mixing
and the cone, prior to choosing matrix coordinates. -/
namespace Radar.Carrier
noncomputable section
open LinearMap Module
variable {V P Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Metric V} {d n k : ℕ} {ε : ℝ}

open Relay
local notation "W" => (ℝ × V)
variable {u v : V} {f : (ℝ × V) → ℝ} {x y : ℝ × V}

def Fits (u : V) (x : W) (r : ℝ) :=
  ∃ j : ℕ, Future (x + (j:ℝ) • ray (-u) - r • ray u)

theorem covers (a : ‖u‖ = 1) {r : ℝ} (w : r < component g u x) : Fits u x r := by
  have b : 0 < component g u (x - r • ray u) := by
    rw [component_sub,component_ray a]
    exact sub_pos.mpr w
  obtain ⟨j,h⟩ := add_dark a b
  exact ⟨j,by rwa [show x+(j:ℝ) • ray (-u)-r • ray u = x-r • ray u+(j:ℝ) • ray (-u) by abel]⟩

theorem ceiling (g : Metric V) (a : ‖u‖ = 1) {r : ℝ} (b : Fits u x r) :
    r ≤ component g u x := by
  obtain ⟨j,h⟩ := b
  have e := (component_bounds g a h).1
  rw [component_sub,component_shift a,component_ray a] at e
  exact sub_nonneg.mp e

theorem Sharp.orders (a : Sharp f u) (p : Future x) (b : Future y)
    (m : component g u x < component g u y) : f x ≤ f y := by
  obtain ⟨j,h⟩ := add_dark a.unit (x := y-x) (g := g)
    (by rw [component_sub];exact sub_pos.mpr m)
  rw [show y-x+(j:ℝ) • ray (-u) = y+(j:ℝ) • ray (-u)-x by abel] at h
  have t := a.mono p h
  rwa [a.together _ _ b (future_scale a.dark_future (by positivity)),a.repeat_ray a.dark_future,
    a.dark,mul_zero,add_zero] at t

theorem Sharp.value (a : Sharp f u) (g : Metric V) (i : Future x) :
    f x = component g u x := by
  rcases lt_trichotomy (f x) (component g u x) with h|h|h
  · obtain ⟨r,b,c⟩ := exists_between h
    have p := ((a.bounds _ i).1.trans b.le)
    have t := a.orders (g := g) (future_scale a.bright_future p) i
      (by rw [component_ray a.unit];exact c)
    rw [a.calibrated p] at t
    exact (b.not_ge t).elim
  · exact h
  obtain ⟨r,b,c⟩ := exists_between h
  have p := (component_bounds g a.unit i).1.trans b.le
  have t := a.orders (g := g) i (future_scale a.bright_future p)
    (by rw [component_ray a.unit];exact b)
  rw [a.calibrated p] at t
  exact (c.not_ge t).elim

theorem Sharp.radar (a : Sharp f u) (g : Metric V) (i : Future x) (r : ℝ) :
    (r < f x → Fits u x r) ∧ (f x < r → ¬ Fits u x r) := by
  rw [a.value g i]
  exact ⟨covers a.unit,fun h b => h.not_ge (ceiling g a.unit b)⟩

end
end Radar.Carrier
