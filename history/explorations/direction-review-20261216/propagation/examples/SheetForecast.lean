import SheetMarks

/-! A dimensionless reading from the two local tidal measurements
predicts a third quantity, the final to initial ratio of transverse
curvature. The final curvature is absent from both input samples. -/
namespace Radar.Optics.Sheet
noncomputable section
open Maxwell.Cone Set

def gainRatio (p q : Sample) := Real.sqrt (p.signal/q.signal)
def forecast (r : ℝ) := (3*r-1)/(3-r)

theorem change_units {p q p' q' : Sample} (a : p.same p') (b : q.same q') :
    gainRatio p q = gainRatio p' q' := by
  rw [gainRatio,gainRatio,(p.invariant _ a).1,(q.invariant _ b).1]

theorem squared_quarters :
    4*history (1/6) = history 1 ∧ history (5/6) = 3*history (1/6) ∧
    2*history (1/2) = history 1 := by
  have q := quarters (f := fun t => t^2) (fun t => neg_sq t)
    (smooth_flashes.continuous.pow 2) (by norm_num)
  change 4*history (1/6) = history 1 ∧ 4*history (5/6) = 3*history 1 ∧
    2*history (1/2) = history 1 at q
  exact ⟨q.1,by linarith [q.1,q.2.1],q.2.2⟩

theorem forecast_eq {z : ℝ} (h : 0 < z) :
    let r := (1+3*z)/(1+z)
    1 < r ∧ r < 3 ∧ forecast r = 1+4*z := by
  have u : 0 < 1+z := by positivity
  have a : (1+3*z)/(1+z) < 3 := (div_lt_iff₀ u).mpr (by linarith)
  refine ⟨(one_lt_div u).mpr (by linarith),a,?_⟩
  rw [forecast,div_eq_iff (sub_pos.mpr a).ne']
  field_simp
  ring

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
  [FiniteDimensional ℝ V] (S : Sheet g) {b : ℝ × V} (d : S.Second b) (n : S.active = 2)
  {j t : ℝ}

include d n

theorem ratio_at (p : 0 < j) (i : 0 ≤ t) :
    (S.snapshot j t b).signal = j*flashes t^2 / (2*Mass.amount j flashes t)^2 := by
  rw [Sample.signal,(S.rest_fits d n p i).1,S.rest_power p i,S.rest_plane d p i]
  ring

theorem from_marks (p : 0 < j) :
    gainRatio (S.snapshot j (1/6) b) (S.snapshot j (5/6) b) =
    (1+3*(j*history (1/6)))/(1+j*history (1/6)) := by
  have a : 0 < history (1/6) := history_pos (by norm_num [LitTime])
  have f : flashes (1/6) ≠ 0 := (flashes_on _).mpr (by norm_num [LitTime])
  have e : flashes (5/6) = -flashes (1/6) := by
    rw [← flashes_reversal,show (1:ℝ)-1/6 = 5/6 by ring]
  have r : 0 < (1+3*(j*history (1/6)))/(1+j*history (1/6)) := by positivity
  rw [gainRatio,S.ratio_at d n p (by norm_num : (0:ℝ) ≤ 1/6),
    S.ratio_at d n p (by norm_num : (0:ℝ) ≤ 5/6),e,neg_sq,built_up,built_up,squared_quarters.2.1]
  refine Eq.trans (congrArg Real.sqrt ?_) (Real.sqrt_sq r.le)
  field_simp

theorem predict (p : 0 < j) :
    let r := gainRatio (S.snapshot j (1/6) b) (S.snapshot j (5/6) b)
    1 < r ∧ r < 3 ∧
    forecast r = (S.snapshot j 1 b).plane/(S.snapshot j 0 b).plane := by
  rw [S.from_marks d n p,S.rest_plane d p zero_le_one,S.rest_plane d p le_rfl]
  have k := forecast_eq (mul_pos p (history_pos (by norm_num [LitTime] : LitTime (1/6))))
  refine ⟨k.1,k.2.1,?_⟩
  have z : history 0 = 0 := by simp [history,totalTo]
  rw [k.2.2,built_up,built_up,z,← squared_quarters.1]
  ring

end
end Radar.Optics.Sheet
