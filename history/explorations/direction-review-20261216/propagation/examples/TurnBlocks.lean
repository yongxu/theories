import TurnBound

/-! Keep a single uninterrupted charged pulse. Count
arrivals in three consecutive blocks, including the right
endpoints but excluding the left endpoints. -/
namespace Radar.Radiation.Signal.Counting
noncomputable section
open Filter Topology Set Menu

variable {s D t u v a b ε : ℝ} {F : ℝ → ℝ} {i j k n : ℕ}

variable {p q r : ℕ}

def Blocks (F : ℝ → ℝ) (t D : ℝ) (p q r : ℕ) :=
  Stops F t (D*t) p ∧ Stops F t (D^2*t) (p+q) ∧ Stops F t (D^3*t) (p+q+r)

theorem Stops.later (a : Stops F t u n) (b : Stops F t v j) (o : u ≤ v) : n ≤ j := by
  induction n generalizing t j with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases j with
    | zero => exact False.elim (b.2.2.not_ge (a.2.2.start.2.trans o))
    | succ j => exact Nat.succ_le_succ (ih a.2.2 b.2.2)

theorem Blocks.only {p' q' r' : ℕ} (a : Blocks F t D p q r) (b : Blocks F t D p' q' r') :
    p = p' ∧ q = q' ∧ r = r' := by
  have x := a.1.only b.1
  have y := a.2.1.only b.2.1
  have z := a.2.2.only b.2.2
  omega

theorem Fine.shrink (h : Fine F s v) (l : u ≤ v) : Fine F s u :=
  ⟨l.trans h.1,fun _ j => h.2 _ ⟨j.1,j.2.trans l⟩⟩

def spanSize (D t : ℝ) := (1-D⁻¹)/t

theorem deadlines (o : 1 < D) (i : 0 < t) :
    t < D*t ∧ D*t < D^2*t ∧ D^2*t < D^3*t :=
  ⟨lt_mul_of_one_lt_left i o,mul_lt_mul_of_pos_right (by nlinarith) i,
    mul_lt_mul_of_pos_right (pow_lt_pow_right₀ o (by decide)) i⟩

theorem three_blocks (d : s^2 = 1) (o : 1 < D) (i : 0 < t)
    (h : Fine F s (D^3*t)) : ∃ p q r, Blocks F t D p q r := by
  obtain ⟨a,b,c⟩ := deadlines o i
  obtain ⟨k,x⟩ := stop d (h.shrink (b.trans c).le) ⟨i,a.le⟩
  obtain ⟨l,y⟩ := stop d (h.shrink c.le) ⟨i,(a.trans b).le⟩
  obtain ⟨m,z⟩ := stop d h ⟨i,(a.trans (b.trans c)).le⟩
  have e := x.later y b.le
  have f := y.later z c.le
  refine ⟨k,l-k,m-l,x,?_,?_⟩
  · rwa [Nat.add_sub_of_le e]
  rwa [Nat.add_sub_of_le e,Nat.add_sub_of_le f]

theorem shots (h : Tendsto (correctionAt F 1) (𝓝[>] 0) (𝓝 (1+s))) (o : 1 < D) :
    ∀ᶠ t in 𝓝[>] 0, Fine F s (D^3*t) :=
  (Expansion.forward (pow_pos (one_pos.trans o) 3)).eventually (fine h)

end
end Radar.Radiation.Signal.Counting
