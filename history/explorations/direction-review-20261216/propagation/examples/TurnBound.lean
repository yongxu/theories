import TurnWindow

/-! The number completed by a deadline is finite.
Its two bounds differ by at most the effect of rounding
and the two small log corrections. -/
namespace Radar.Radiation.Signal.Counting
noncomputable section
open Filter Topology Set Menu

variable {s M t u v a b ε : ℝ} {F : ℝ → ℝ} {i j k n : ℕ}

variable (d : s^2 = 1) (f : Fine F s v)
include d f

theorem stop_before (j : t ∈ Ioc 0 v)
    (r : level (s-error) t - level (s-error) v < n) : ∃ k, Stops F t v k := by
  induction n generalizing t with
  | zero =>
    have l := level_down j.1 j.2 (show v ≤ 1/2 by linarith [f.1]) (margins d).1
    norm_num at r
    linarith
  | succ n ih =>
    rcases lt_or_ge v (F t) with a|a
    · exact ⟨0,j.1,j.2,a⟩
    obtain ⟨b,_,_,k⟩ := f.2 t j
    rw [Nat.cast_succ] at r
    obtain ⟨i,r⟩ := ih (t := F t) ⟨j.1.trans b,a⟩ (by linarith)
    exact ⟨i+1,j.1,j.2,r⟩

theorem stop (j : t ∈ Ioc 0 v) : ∃ k, Stops F t v k := by
  obtain ⟨n,o⟩ := exists_nat_gt (level (s-error) t - level (s-error) v)
  exact stop_before d f j o

theorem count_bound (b : Stops F t v n) :
    level (s+error) t - level (s+error) v < (n:ℝ)+1 ∧
    (n:ℝ) ≤ level (s-error) t - level (s-error) v := by
  induction n generalizing t with
  | zero =>
    have j := b.start
    obtain ⟨_,m,k,_⟩ := f.2 _ j
    have l := level_down (j.1.trans_le j.2) b.2.2.le (show F t ≤ 1/2 by linarith [f.1,j.2])
      (margins d).2
    have o := level_down j.1 j.2 (show v ≤ 1/2 by linarith [f.1]) (margins d).1
    rw [Nat.cast_zero]
    exact ⟨by linarith,sub_nonneg.mpr o⟩
  | succ n ih =>
    obtain ⟨_,_,m,k⟩ := f.2 _ b.start
    obtain ⟨a,h⟩ := ih b.2.2
    rw [Nat.cast_succ]
    constructor <;> linarith

end
end Radar.Radiation.Signal.Counting
