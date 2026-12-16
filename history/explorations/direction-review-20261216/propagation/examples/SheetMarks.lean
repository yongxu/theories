import FlashMarks
import SheetMirror

/-! Counter-defined marks, including uniqueness and independent
gain and zero settings. An arbitrary pair of lit marks breaks the
one-sample ambiguity. -/
namespace Radar.Optics.Sheet
noncomputable section
open Maxwell.Cone Set

def markAt (M : ℝ → ℝ) (n t : ℝ) := 4*(M t-M 0) = n*(M 1-M 0)

theorem mark_units {a : ℝ} (p : 0 < a) (b : ℝ) (M : ℝ → ℝ) (n t : ℝ) :
    markAt (units a b M) n t ↔ markAt M n t := by
  unfold markAt units
  constructor
  · intro h
    apply mul_left_cancel₀ p.ne'
    linear_combination h
  intro h
  linear_combination a * h

theorem lit_unique {s t : ℝ} (p : LitTime s) (h : nearCount s = nearCount t) : t = s := by
  have f : 0 < atRest flashes s := abs_pos.mpr ((flashes_on s).mpr p)
  have m := smooth_rest smooth_flashes.continuous
  rcases lt_trichotomy t s with l|r|l
  · exact False.elim (h.not_gt (grows m (fun _ => abs_nonneg _) l (right_mem_Icc.mpr l.le) f))
  · exact r
  exact False.elim (h.not_lt (grows m (fun _ => abs_nonneg _) l (left_mem_Icc.mpr l.le) f))

theorem marks {a : ℝ} (p : 0 < a) (b t : ℝ) :
    (markAt (units a b nearCount) 1 t ↔ t = 1/6) ∧
    (markAt (units a b nearCount) 3 t ↔ t = 5/6) := by
  have q : 4*nearCount (1/6) = nearCount 1 ∧ 4*nearCount (5/6) = 3*nearCount 1 ∧
      2*nearCount (1/2) = nearCount 1 :=
    quarters (f := fun r => |r|) abs_neg smooth_flashes.continuous.abs abs_zero
  have z : nearCount 0 = 0 := by simp [nearCount,totalTo]
  rw [mark_units p,mark_units p]
  unfold markAt
  rw [z,sub_zero,sub_zero,one_mul]
  constructor
  · constructor
    · intro h
      exact lit_unique (by norm_num [LitTime] : LitTime (1/6)) (by linarith only [h,q.1])
    rintro rfl
    exact q.1
  constructor
  · intro h
    exact lit_unique (by norm_num [LitTime] : LitTime (5/6)) (by linarith only [h,q.2.1])
  rintro rfl
  exact q.2.1

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
  [FiniteDimensional ℝ V] (S : Sheet g) {b : ℝ × V} (d : S.Second b) (n : S.active = 2)
  {j k s t u v a c : ℝ}

include d n

theorem marked_pair (p : 0 < j) (q : 0 < k) (f : 0 < a) (h : 0 < c) (r z : ℝ)
    (ss : markAt (units a r nearCount) 1 s) (tt : markAt (units a r nearCount) 3 t)
    (uu : markAt (units c z nearCount) 1 u) (vv : markAt (units c z nearCount) 3 v) :
    (S.snapshot j s b).same (S.snapshot k u b) ∧
    (S.snapshot j t b).same (S.snapshot k v b) ↔ j = k := by
  rw [(marks f r _).1.mp ss,(marks f r _).2.mp tt,(marks h z _).1.mp uu,(marks h z _).2.mp vv]
  exact S.two_samples d n p q (by norm_num [LitTime]) (by norm_num [LitTime]) (by norm_num)

end
end Radar.Optics.Sheet
