import FromTransmission

/-! Count accepted weight in a disjoint union of trials.
Labels are subnormalized. Additivity is needed only within
the future cone. No field of amplitudes or continuity is assumed. -/
namespace Radar.Carrier
noncomputable section
open LinearMap Module
variable {V P Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Metric V} {d n k : ℕ} {ε : ℝ}

open Relay
local notation "W" => (ℝ × V)
variable {u v : V} {f : (ℝ × V) → ℝ} {x y : ℝ × V}

def ray (u : V) : W := (1,u)

structure Counts (f : W → ℝ) : Prop where
  bounds : ∀ x, Future x → 0 ≤ f x ∧ f x ≤ x.1
  together : ∀ x y, Future x → Future y → f (x+y) = f x + f y

structure Sharp (f : W → ℝ) (u : V) : Prop extends Counts f where
  unit : ‖u‖ = 1
  bright : f (ray u) = 1
  dark : f (ray (-u)) = 0

omit [NormedSpace ℝ V] in
theorem Counts.mono (c : Counts f) (p : Future x) (b : Future (y-x)) : f x ≤ f y := by
  have t := c.together x _ p b
  rw [show x+(y-x) = y by abel] at t
  linarith [(c.bounds _ b).1]

theorem Counts.repeat_ray (c : Counts f) (h : Future x) (k : ℕ) :
    f ((k:ℝ) • x) = (k:ℝ) * f x := by
  induction k with
  | zero =>
    have z : Future (0 : W) := by simp [Future]
    simpa using c.together 0 0 z z
  | succ k e =>
    rw [Nat.cast_succ,add_smul,one_smul,c.together _ _ (future_scale h (by positivity)) h,e]
    ring

omit [NormedSpace ℝ V] in
theorem Sharp.bright_future (a : Sharp f u) : Future (ray u) := a.unit.le
omit [NormedSpace ℝ V] in
theorem Sharp.dark_future (a : Sharp f u) : Future (ray (-u)) :=
  (norm_neg u).le.trans a.unit.le

theorem Sharp.calibrated (a : Sharp f u) {r : ℝ} (h : 0 ≤ r) : f (r • ray u) = r := by
  obtain ⟨k,s⟩ := exists_nat_ge r
  have t := a.bright_future
  have d := sub_nonneg.mpr s
  have e := a.together _ _ (future_scale t h) (future_scale t d)
  rw [← add_smul,show r + (k-r) = (k:ℝ) by ring,a.repeat_ray t,a.bright,mul_one] at e
  have w (l : ℝ) (j : 0 ≤ l) : f (l • ray u) ≤ l := by
    simpa only [ray,Prod.smul_fst,smul_eq_mul,mul_one] using (a.bounds _ (future_scale t j)).2
  exact le_antisymm (w _ h) (by linarith only [w _ d,e])

end
end Radar.Carrier
