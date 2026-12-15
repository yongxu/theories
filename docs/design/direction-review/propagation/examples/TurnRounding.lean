import TurnBlocks

/-! Subtract cumulative bounds. The rounding errors at two
endpoints contribute at most one count in either direction, counting
simultaneous returns at the right endpoint. -/
namespace Radar.Radiation.Signal.Counting
noncomputable section
open Filter Topology Set Menu

variable {s D t u v a b ε : ℝ} {F : ℝ → ℝ} {i j k n : ℕ}

variable {L A X : ℝ} {p q r : ℕ}

def Total (s L H X : ℝ) := H - (s+error)*L - 1 ≤ X ∧ X ≤ H - (s-error)*L

def Window (s L H X : ℝ) := H - s*L - (L/4+1) ≤ X ∧ X ≤ H - s*L + (L/4+1)

def Reading (s D A L : ℝ) (p q r : ℝ) :=
  Window s L A p ∧ Window s L (A/D) q ∧ Window s L (A/D^2) r

theorem total_count (d : s^2 = 1) (h : Fine F s (D*t)) (i : 0 < D)
    (b : Stops F t (D*t) n) : Total s (Real.log D) (spanSize D t) n := by
  have j := b.start.1
  have e (u : ℝ) : level u t - level u (D*t) = spanSize D t - u*Real.log D := by
    rw [level,level,mul_inv,Real.log_mul i.ne' j.ne',spanSize,div_eq_mul_inv]
    ring
  obtain ⟨k,l⟩ := count_bound d h b
  rw [e] at k l
  exact ⟨by linarith,l⟩

theorem differences {P Q R : ℝ} (l : 0 ≤ L)
    (x : Total s L A P) (y : Total s (2*L) (A+A/D) (P+Q))
    (z : Total s (3*L) (A+A/D+A/D^2) (P+Q+R)) : Reading s D A L P Q R := by
  unfold Total error at x y z
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  rcases z with ⟨e,f⟩
  unfold Reading Window
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem reading (d : s^2 = 1) (o : 1 < D)
    (h : Fine F s (D^3*t)) (b : Blocks F t D p q r) :
    Reading s D (spanSize D t) (Real.log D) p q r := by
  have i := b.1.start.1
  have m := one_pos.trans o
  obtain ⟨_,v,w⟩ := deadlines o i
  have a := total_count d (h.shrink (v.trans w).le) m b.1
  have j := total_count d (h.shrink w.le) (pow_pos m _) b.2.1
  have k := total_count d h (pow_pos m _) b.2.2
  have u : spanSize (D^2) t = spanSize D t + spanSize D t / D := by
    unfold spanSize
    field_simp
    ring
  have e : spanSize (D^3) t = spanSize D t + spanSize D t / D + spanSize D t / D^2 := by
    unfold spanSize
    field_simp
    ring
  rw [u,Real.log_pow,Nat.cast_ofNat,Nat.cast_add] at j
  rw [e,Real.log_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_add] at k
  exact differences (Real.log_pos o).le a j k

end
end Radar.Radiation.Signal.Counting
