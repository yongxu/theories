import SmoothFlashes

/-! Cumulative squared field and the independent amplitude counter
at a held receiver. A lit point already makes a strict change over
any nontrivial interval ending or beginning at that point. -/
namespace Radar.Optics
noncomputable section
open Set Maxwell.Cone intervalIntegral

variable {s t u : ℝ}

theorem lit_time (p : LitTime t) : 0 < t ∧ t < 1 := by
  rcases p with ⟨a,b⟩ | ⟨a,b⟩ <;> constructor <;> linarith

theorem grows {w : ℝ → ℝ} (a : Continuous w) (b : ∀ t, 0 ≤ w t)
    (l : s < t) (p : u ∈ Icc s t) (f : 0 < w u) : totalTo w s < totalTo w t := by
  have r : 0 < ∫ x in s..t, w x := by
    simpa using integral_lt_integral_of_continuousOn_of_le_of_exists_lt l
      (continuousOn_const (c := (0:ℝ))) a.continuousOn (fun x _ => b x) ⟨u,p,f⟩
  unfold totalTo
  rw [← integral_add_adjacent_intervals (a.intervalIntegrable 0 s) (a.intervalIntegrable s t)]
  exact lt_add_of_pos_right _ r

def history := totalTo (fun u => flashes u^2)

theorem history_pos (p : LitTime t) : 0 < history t := by
  have h := (lit_time p).1
  have a := grows (smooth_flashes.continuous.pow 2) (fun _ => sq_nonneg _)
    h (right_mem_Icc.mpr h.le) (sq_pos_of_ne_zero ((flashes_on t).mpr p))
  simpa [history,totalTo] using a

theorem change_history (p : LitTime t) (h : s < t) : history s < history t :=
  grows (smooth_flashes.continuous.pow 2) (fun _ => sq_nonneg _) h
    (right_mem_Icc.mpr h.le) (sq_pos_of_ne_zero ((flashes_on t).mpr p))

theorem built_up (j s : ℝ) : Mass.amount j flashes s = 1 + j * history s := by
  unfold Mass.amount history Mass.load totalTo
  rw [integral_const_mul]

end
end Radar.Optics
