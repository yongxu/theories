import EveryWinding
import NoShortcut

/-! All nine readings agree, now with two accurate freely falling
clocks on the flat cylinder. Each pulse uses the first arrival
among all lifts. -/
namespace Radar.Gradiometer.Cylinder
noncomputable section
open Real Set Filter Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}
variable {d B : ℝ} (hd : 0 < d) (hB : 0 < B)

def Three (Q : Cover (space V) g Turns) (C R : Clock (space V).flat.frame p) (d T : ℝ) :=
  Q.Trip C R (-T) (-d) 0 ∧ Q.Trip C R (-d) 0 d ∧ Q.Trip C R 0 d T

theorem cylinder_record {T : ℝ} (lt : d < T) (early : T < 2*d) (delay : B⁻¹*d = T-d)
    (speed : d ≤ B*d) :
    Three p (circle p hd hB) (central p) (remote p d hB) d T := by
  refine ⟨⟨mem_univ _,leaves p hd hB 0 ?_ ?_ ?_ ?_,returns p hd hB 0 ?_ ?_ ?_ ?_⟩,
    ⟨mem_univ _,leaves p hd hB 0 ?_ ?_ ?_ ?_,returns p hd hB (-1) ?_ ?_ ?_ ?_⟩,
    ⟨mem_univ _,leaves p hd hB 1 ?_ ?_ ?_ ?_,returns p hd hB (-1) ?_ ?_ ?_ ?_⟩⟩
  all_goals norm_num <;> linarith only [lt,early,delay,speed,hd]

def boost (d : ℝ) := d/(arrival d-d)

variable (h : d ∈ Ioo (0:ℝ) 1)
include h

theorem boost_positive : 0 < boost d :=
  div_pos h.1 (sub_pos.mpr (later_than_first h))

theorem boost_large : 1 < boost d :=
  (one_lt_div (sub_pos.mpr (later_than_first h))).mpr (by linarith [sooner h])

theorem tuned :
    let B := boost_positive h
    let Q := circle p h.1 B
    let C := central p
    let R := remote p d B
    C.Free ∧ R.Free ∧ Three p Q C R d (arrival d) ∧ Q.SelfReturn C (-d) (arrival d) := by
  have pos := h.1
  have m := boost_positive h
  have e : (boost d)⁻¹*d = arrival d-d := by
    rw [boost,inv_div,div_mul_cancel₀ _ pos.ne']
  have t := cylinder_record p pos m (later_than_first h) (sooner h) e
    (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right (boost_large h).le pos.le))
  have f : (central p).Free := line_free p _ _ _ _ _ _ _
  refine ⟨f,line_free p _ _ _ _ _ _ _,t,?_⟩
  have u := later_than_first h
  exact (t.2.1.or_return t.2.2 f (by linarith) (by linarith) (pos.trans u) u).resolve_left
    (by linarith only [mul_lt_mul_of_pos_left (sooner h) pos])

end
end Radar.Gradiometer.Cylinder
