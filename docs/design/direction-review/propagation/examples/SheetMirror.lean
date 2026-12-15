import SheetHeld
import FlashHistory

/-! Two couplings can give proportional tidal and energy readings
at one lit instant of a held station. The exact ambiguity uses the
accumulated squared profile, not the current amplitude alone. -/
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

open Maxwell.Cone
variable [FiniteDimensional ℝ V] {b : ℝ × V} (d : S.Second b) (n : S.active = 2)
  {j k t : ℝ}

omit [FiniteDimensional ℝ V] in
theorem mirror_value {F H : ℝ} (p : 0 < j) (a : 0 < k) (f : F ≠ 0) (h : 0 < H) :
    j*(F^2/(2*(1+j*H))) / (2*(1+j*H)) =
    k*(F^2/(2*(1+k*H))) / (2*(1+k*H)) ↔ j = k ∨ j*k*H^2 = 1 := by
  have u : 0 < 1+j*H := by positivity
  have v : 0 < 1+k*H := by positivity
  have r : j*(1+k*H)^2-k*(1+j*H)^2 = (j-k)*(1-j*k*H^2) := by ring
  rw [← sub_eq_zero (a := j) (b := k),eq_comm (a := j*k*H^2),← sub_eq_zero (a := 1),
    ← mul_eq_zero,← r,sub_eq_zero]
  field_simp

theorem energy_lit (p : 0 < j) (h : LitTime t) : 0 < (S.snapshot j t b).energy := by
  rw [S.rest_power p (lit_time h).1.le]
  exact div_pos (sq_pos_of_ne_zero ((flashes_on t).mpr h))
    (mul_pos zero_lt_two (Mass.amount_pos p _ (lit_time h).1.le))

include d n

theorem ambiguity (p : 0 < j) (a : 0 < k) (h : LitTime t) :
    (S.snapshot j t b).same (S.snapshot k t b) ↔ j = k ∨ j*k*history t^2 = 1 := by
  have i := (lit_time h).1.le
  have r := S.rest_fits d n p i
  have s := S.rest_fits d n a i
  have u := S.rest_plane d p i
  have v := S.rest_plane d a i
  rw [Sample.complete (S.snapshot j t b) (S.snapshot k t b)
    (by rw [u];exact mul_pos zero_lt_two (Mass.amount_pos p _ i))
    (by rw [v];exact mul_pos zero_lt_two (Mass.amount_pos a _ i))
    (S.energy_lit p h) (S.energy_lit a h) r.2.1 s.2.1,Sample.background,Sample.background,
    r.2.2,s.2.2,zero_div,zero_div,and_iff_left rfl,Sample.signal,Sample.signal,r.1,s.1,
    S.rest_power p i,S.rest_power a i,u,v,built_up,built_up]
  exact mirror_value p a ((flashes_on t).mpr h) (history_pos h)

theorem two_samples (p : 0 < j) (a : 0 < k) {s : ℝ}
    (u : LitTime s) (v : LitTime t) (l : s < t) :
    (S.snapshot j s b).same (S.snapshot k s b) ∧
      (S.snapshot j t b).same (S.snapshot k t b) ↔ j = k := by
  rw [S.ambiguity d n p a u,S.ambiguity d n p a v]
  refine ⟨fun z => ?_,fun e => ⟨.inl e,.inl e⟩⟩
  by_contra b
  have x := z.1.resolve_left b
  have y := z.2.resolve_left b
  have r := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (change_history v l)
    (history_pos u).le (show 2 ≠ 0 by decide)) (mul_pos p a)
  exact (x.trans y.symm).not_lt r

end Sheet
end
end Radar.Optics
