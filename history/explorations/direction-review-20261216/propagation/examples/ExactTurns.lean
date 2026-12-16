import StepperDrift
import PulseTrain

/-! The timing error for the whole train depends on
the last deadline, uniformly in the launch time and count. Inside
a safe fraction of a count the exact integer is forced. -/
namespace Radar.Radiation.Signal.Memory
noncomputable section
open Filter Topology Set Menu Counting

variable {s t u v w y : ℝ} {F : ℝ → ℝ} {i j k n : ℕ}

def Sharp (F : ℝ → ℝ) (s y : ℝ) :=
  y < 1/1024 ∧ Fine F s y ∧ ∀ u ∈ Ioc 0 y, Accurate F s u

theorem sharp (d : s^2 = 1)
    (h : Tendsto (Expansion.err (1+s) F) (𝓝[>] 0) (𝓝 (quartic s+1/3))) :
    ∀ᶠ y in 𝓝[>] 0, Sharp F s y := by
  obtain ⟨r,i,v⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (near_unit d h)
  filter_upwards [fine (Menu.short h),
    Ioo_mem_nhdsGT (lt_min (show (0:ℝ) < 1/1024 by norm_num) i)] with y f a
  obtain ⟨b,c⟩ := lt_min_iff.mp a.2
  exact ⟨b,f,fun _ h => v ⟨h.1,h.2.trans_lt c⟩⟩

theorem Sharp.shrink (h : Sharp F s y) (k : v ≤ y) : Sharp F s v :=
  ⟨k.trans_lt h.1,h.2.1.shrink k,fun u a => h.2.2 u ⟨a.1,a.2.trans k⟩⟩

theorem total_drift (h : Sharp F s y) (p : Stops F t y n) (l : i ≤ n+1) :
    |level s t-level s (F^[i] t)-i| ≤ 32*(F^[i] t-t) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have a := ih (Nat.le_of_succ_le l)
    have b := h.2.2 _ (p.covers (Nat.le_of_succ_le_succ l))
    unfold Accurate at b
    rw [Function.iterate_succ_apply',Nat.cast_succ,show
      level s t-level s (F (F^[i] t))-(i+1:ℝ) =
      (level s t-level s (F^[i] t)-i)+(level s (F^[i] t)-level s (F (F^[i] t))-1) by ring]
    exact (abs_add_le _ _).trans ((add_le_add a b).trans_eq (by ring))

theorem small_drift (h : Sharp F s y) (p : Stops F t y n) (l : i ≤ n+1) :
    |level s t-level s (F^[i] t)-i| < 1/8 := by
  apply (total_drift h p l).trans_lt
  have k : F^[i] t < 2*y := by
    rcases l.eq_or_lt with rfl|a
    · rw [Function.iterate_succ_apply']
      have j := p.covers (le_refl n)
      exact ((h.2.1.2 _ j).2.1).trans_le (mul_le_mul_of_nonneg_left j.2 zero_le_two)
    have j := p.covers (Nat.le_of_lt_succ a)
    linarith [j.1,j.2]
  linarith [h.1,p.start.1]

theorem exact_turns (d : s^2 = 1) (h : Sharp F s y) (p : t ∈ Ioc 0 y)
    (l : n + (1:ℝ)/4 ≤ level s t - level s y)
    (r : level s t - level s y ≤ n+(3:ℝ)/4) :
    Stops F t y n ∧ F^[n] t < y := by
  obtain ⟨k,q⟩ := stop d h.2.1 p
  have u := p.1.trans_le p.2
  have i := q.covers (le_refl k)
  have b : s ≤ 2 := by rcases sq_eq_one_iff.mp d with e|e <;> linarith
  have m := level_down i.1 i.2 (show y ≤ 1/2 by linarith [h.1]) b
  have w : F^[k+1] t ≤ 1/2 := by
    rw [Function.iterate_succ_apply']
    linarith [h.1,i.2,(h.2.1.2 _ i).2.1]
  have v := level_down u q.after.le w b
  have a := abs_lt.mp (small_drift h q (Nat.le_succ k))
  have c := abs_lt.mp (small_drift h q (le_refl (k+1)))
  rw [Nat.cast_succ] at c
  have e : n = k := by
    rcases lt_trichotomy n k with e|e|e
    · have j : (n:ℝ)+1 ≤ k := by exact_mod_cast e
      linarith
    · exact e
    have j : (k:ℝ)+1 ≤ n := by exact_mod_cast e
    linarith
  subst n
  refine ⟨q,i.2.lt_of_ne fun e => ?_⟩
  rw [e] at a
  linarith

end
end Radar.Radiation.Signal.Memory
