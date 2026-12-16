import FreeClocks

/-! The same central clock readings for emissions and the first
reply. Even the mirror readings of both reflections agree.
Only the final arrival differs. -/
namespace Radar.Gradiometer
noncomputable section
open Real Set Filter Topology
open Ruler
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}
variable {d : ℝ} (h : d ∈ Ioo (0:ℝ) 1)
include h

theorem flat_record : Log (waiting p) (still p h) d (2*d) := by
  let C := waiting p
  let R := still p h
  have m : -d ∈ C.duration := by
    change -d ∈ spanTime
    constructor <;> linarith [h.1,h.2]
  have u : (0:ℝ) ∈ spanTime := by constructor <;> norm_num
  have v : d ∈ spanTime := by constructor <;> linarith [h.1,h.2]
  have w : 2*d ∈ spanTime := by constructor <;> linarith [h.1,h.2]
  have b : Convex ℝ (curved p).flat.region := convex_region p
  refine ⟨m,u,first b (C.inside _ m) R u p.ee h.1 ?_,
    first b (R.inside _ u) C v (opposite g p.ee) h.1 ?_,
    first b (C.inside _ u) R v p.ee h.1 ?_,
    first b (R.inside _ v) C w (opposite g p.ee) h.1 ?_⟩
  all_goals simp [C,R,waiting,still,inertial,Prod.mk_sub_mk,two_mul]

theorem curved_record : Log (falling p 0) (falling p (mirror d)) d (arrival d) := by
  let C := falling p 0
  let R := falling p (mirror d)
  have a := start_fits h
  have b := convex_region p
  have u := fits h
  have s := sine h
  have z : 0 < radius d := div_pos (mul_pos zero_lt_two s) (add_pos zero_lt_one (cos_pos_of_mem_Ioo u))
  refine ⟨a,zero_in,first b (C.inside _ a) R zero_in p.ee z ?_,
    first b (R.inside _ zero_in) C u (opposite g p.ee) z ?_,
    first b (C.inside _ zero_in) R u p.ee s ?_,
    first b (R.inside _ u) C (echo_fits h) (opposite g p.ee) s ?_⟩
  · change event e 0 (mirror d) - event e (-d) 0 = _
    rw [event,event,send,mirror_Y h]
    simp [X,Y,Prod.mk_sub_mk]
  · change event e d 0 - event e 0 (mirror d) = _
    rw [event,event,central,mirror_Y h]
    simp [X,Y,Prod.mk_sub_mk]
  · change event e d (mirror d) - event e 0 0 = _
    rw [event,event,(meets h).1,(meets h).2]
    simp [X,Y]
  · change event e (arrival d) 0 - event e d (mirror d) = _
    rw [event,event,receive,(meets h).1,(meets h).2]
    simp [Y,Prod.mk_sub_mk,two_mul]

theorem separates :
    Log (waiting p) (still p h) d (2*d) ∧
      Log (falling p 0) (falling p (mirror d)) d (arrival d) ∧
      arrival d < 2*d ∧
      ¬ Log (waiting p) (still p h) d (arrival d) ∧
      ¬ Log (falling p 0) (falling p (mirror d)) d (2*d) := by
  have m := flat_record p h
  have n := curved_record p h
  exact ⟨m,n,sooner h,fun t => (sooner h).ne (t.unique m),fun t => (sooner h).ne (n.unique t)⟩

end
end Radar.Gradiometer
