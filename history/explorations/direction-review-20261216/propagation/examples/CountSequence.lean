import ScheduleTurns

/-! At the j-th neutral arrival the correct total is
separated from either rounding boundary. In particular no red
arrival can be simultaneous. -/
namespace Radar.Radiation.Signal.Memory
noncomputable section
open Filter Topology Set Menu Counting

variable {s t u v w y : ℝ} {F : ℝ → ℝ} {i j k n : ℕ}

variable {M : ℝ} {b N L T : ℕ}

def BlueTimes (M t : ℝ) (i : ℕ) := M^i*t

def ListFits (F : ℝ → ℝ) (M t : ℝ) (N : ℕ) (k : ℕ → ℕ) :=
  ∀ j ∈ Icc 1 N, Stops F t (BlueTimes M t j) (cumulative k j) ∧
    F^[cumulative k j] t < BlueTimes M t j

theorem rounded (m : 32 ≤ M) (l : Real.log M = L) {a : ℕ → ℕ}
    (h : Prescribed s M b N L a) (j : i ∈ Icc 1 N) :
    let t := start M b N
    let y := BlueTimes M t i
    (cumulative a i:ℝ)+1/4 ≤ level s t-level s y ∧
     level s t-level s y ≤ (cumulative a i:ℝ)+3/4 := by
  have n := in_grid m b N j.2
  rw [if_neg (show i ≠ 0 from Nat.ne_of_gt j.1)] at n
  have u := counted_total h j.2
  have k := start_pos M b N
  have w := pow_pos (show 0 < M by linarith) i
  dsimp only [level,BlueTimes]
  rw [root,Real.log_mul w.ne' k.ne',Real.log_pow,l]
  constructor <;> linarith [n.1,n.2]

theorem fitted (d : s^2 = 1) (u : 0 < b) (l : 32 ≤ L)
    (h : Sharp F s (b:ℝ)⁻¹) {a : ℕ → ℕ}
    (k : Prescribed s (Real.exp L) b N L a) :
    ListFits F (Real.exp L) (start (Real.exp L) b N) N a := by
  intro j i
  have m := scale l
  have q := (launch_bound m u N i.2).2
  have o := one_le_pow₀ (show 1 ≤ Real.exp (L:ℝ) by linarith) (n := j)
  have r := rounded m (Real.log_exp _) k i
  have f := start_pos (Real.exp L) b N
  exact exact_turns d (h.shrink q) ⟨f,le_mul_of_one_le_left f.le o⟩ r.1 r.2

end
end Radar.Radiation.Signal.Memory
