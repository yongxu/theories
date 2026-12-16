import FlatFit
import TwoEchoes

/-! Exact loss of information. The second return can be faked in
flat spacetime if we discard the transponder's elapsed proper time. -/
namespace Radar.Gradiometer
noncomputable section
open Real Set Filter Topology
open Ruler
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}
variable {d : ℝ} (h : d ∈ Ioo (0:ℝ) 1)

include h

theorem later_than_first : d < arrival d := by
  have j : d/2 ∈ Ioo (0:ℝ) 1 := ⟨half_pos h.1,by linarith [h.2]⟩
  have c := cos_pos_of_mem_Ioo (fits h)
  have cc := cos_pos_of_mem_Ioo (fits j)
  have dbl := sin_two_mul (d/2)
  have sq := cos_two_mul (d/2)
  rw [show 2*(d/2)=d by ring] at dbl sq
  have m : tan (d/2) < sin d := by
    rw [tan_eq_sin_div_cos,div_lt_iff₀ cc,dbl]
    have pos : 1 < 2*cos (d/2)^2 := by linarith
    linarith only [mul_lt_mul_of_pos_left pos (sine j)]
  have u := arctan_strictMono m
  rw [arctan_tan (fits j).1 (fits j).2] at u
  unfold arrival
  linarith

theorem missing_reading :
    Log (falling p 0) (falling p (mirror d)) d (arrival d) ∧
    (∃ m, 0 < m ∧ m < d ∧ ∃ R, R.Free ∧ Tape (waiting p) R d m (arrival d)) ∧
    (∀ (A : Ruler W), ∀ C R : Clock A.flat.frame p, C.Free → ¬ Log C R d (arrival d)) := by
  have early := sooner h
  let m := √(d*(arrival d-d))
  have k := mul_pos h.1 (sub_pos.mpr (later_than_first h))
  have j : 0 < m := Real.sqrt_pos.mpr k
  have s : m^2 = d*(arrival d-d) := Real.sq_sqrt k.le
  have less : m < d := by
    have l := mul_lt_mul_of_pos_left early h.1
    nlinarith [h.1]
  exact ⟨curved_record p h,⟨m,j,less,construct_flat p h j (by linarith [h.2]) s.le⟩,
    fun _ _ _ f r => early.not_ge (r.flat_bound f h.1)⟩

end
end Radar.Gradiometer
