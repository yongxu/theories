import LineIndex

/-! Recover both indices from the line alone. The sign is
irrelevant, since the first coordinate is always positive. -/
namespace Relay.Deadline
noncomputable section
open Set Lattice Filter Radar Radar.CausalCuts

theorem pair_id {s t : ℝ} (p : 0 < s) (q : 0 < t)
    (e : py s = py t) : s = t := by
  have h : 0 < 1+s^2 := by positivity
  have k : 0 < 1+t^2 := by positivity
  unfold py at e
  field_simp at e
  exact (sq_eq_sq₀ p.le q.le).mp (by linarith)

theorem height_id {s t : ℝ} (p : 0 < s) (q : 0 < t)
    (e : ht s = ht t) : s = t := by
  unfold ht at e
  field_simp at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp
    (show (s-t)*(s*t+1) = 0 by linarith)).resolve_right (by positivity))

theorem no_origin (i k : ℕ) : line i k ≠ 0 := by
  have p := length i k
  have h : 0 < distance k := by unfold distance len; positivity
  exact norm_pos_iff.mp (p.symm ▸ h)

theorem indices {i j k l : ℕ} {c : ℝ} (a : line i k = c • line j l) :
    i = j ∧ k = l := by
  have x : px (i+1) = c * px (j+1) := by
    simpa [line,point,axis] using congrArg (fun v : E 3 => v 0) a
  have y : py (i+1) = c * py (j+1) := by
    simpa [line,point,axis] using congrArg (fun v : E 3 => v 1) a
  have z : ht (k+2) = c * ht (l+2) := by
    simpa [line,point,axis] using congrArg (fun v : E 3 => v 2) a
  have cp : 0 < c := pos_of_mul_pos_left
    (show 0 < c * px (j+1) by rw [← x]; unfold px; positivity) (by unfold px; positivity)
  have d : c = 1 := by
    have eq := circle (i+1)
    rw [x,y,mul_pow,mul_pow,← mul_add,circle,mul_one] at eq
    exact (sq_eq_sq₀ cp.le zero_le_one).mp (by rw [eq,one_pow])
  rw [d,one_mul] at y z
  have u := pair_id (by positivity) (by positivity) y
  have v := height_id (by positivity) (by positivity) z
  exact ⟨by exact_mod_cast add_right_cancel u,by exact_mod_cast add_right_cancel v⟩

end
end Relay.Deadline
