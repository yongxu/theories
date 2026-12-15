import LoopGrid

/-! Choose the prescribed red arrivals between successive
blue ones. The two lists differ by a fixed integer in each block. -/
namespace Radar.Radiation.Signal.Memory
noncomputable section
open Filter Topology Set Menu Counting

variable {s t u v w y : ℝ} {F : ℝ → ℝ} {i j k n : ℕ}

variable {M : ℝ} {b N L T : ℕ}

def earlyBlock (M : ℝ) (b N L i : ℕ) :=
  grid M b N i - (grid M b N (i+1) + L)

def cumulative (k : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => cumulative k i + k i

def Prescribed (s M : ℝ) (b N L : ℕ) (k : ℕ → ℕ) :=
  ∀ i < N, (k i:ℝ) + grid M b N (i+1) + s*L = grid M b N i

theorem counted_total {a : ℕ → ℕ} (h : Prescribed s M b N L a) (e : i ≤ N) :
    (cumulative a i:ℝ) + grid M b N i + s*i*L = grid M b N 0 := by
  induction i with
  | zero => simp [cumulative]
  | succ i ih =>
    rw [cumulative,Nat.cast_add,Nat.cast_succ]
    linarith [ih (Nat.le_of_succ_le e),h _ e]

theorem two_lists (o : 32 ≤ M) (l : T+L ≤ b) :
    let a := earlyBlock M b N L
    (∀ i < N, T ≤ a i) ∧ Prescribed 1 M b N L a ∧
      Prescribed (-1) M b N L (fun j => a j+2*L) := by
  have k (j : ℕ) (h : j < N) :
      T ≤ earlyBlock M b N L j ∧
      earlyBlock M b N L j + grid M b N (j+1) + L = grid M b N j := by
    have v := big_gap o b h
    unfold earlyBlock
    omega
  refine ⟨fun i g => (k _ g).1,fun i g => ?_,fun i g => ?_⟩
  · rw [one_mul]
    exact_mod_cast (k i g).2
  have a : (earlyBlock M b N L i:ℝ) + grid M b N (i+1) + L = grid M b N i := by
    exact_mod_cast (k i g).2
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith

theorem scale (l : 32 ≤ L) : 32 ≤ Real.exp L := by
  have i : (32:ℝ) ≤ L := by exact_mod_cast l
  linarith [Real.add_one_le_exp (L:ℝ)]

theorem first_until (m : 32 ≤ M) (l : 0 < b) (w : 0 < t) :
    ∃ N, 0 < N ∧ 0 < start M b N ∧ start M b N < t := by
  obtain ⟨N,h⟩ := pow_unbounded_of_one_lt ((b:ℝ)⁻¹/t) (by linarith : 1 < M)
  have k := (launch_bound m l (N+1) le_rfl).2
  refine ⟨N+1,Nat.zero_lt_succ _,start_pos _ _ _,?_⟩
  have g := h.trans (pow_lt_pow_right₀ (by linarith : 1 < M) (Nat.lt_succ_self N))
  rw [div_lt_iff₀ w] at g
  exact lt_of_mul_lt_mul_left (k.trans_lt g) (pow_pos (by linarith : 0 < M) _).le

theorem last_above (m : 32 ≤ M) (b : ℕ) (u : 0 < N) :
    ((b:ℝ)+1)⁻¹ < M^N * start M b N := by
  have j := (in_grid m b N le_rfl).2
  rw [if_neg u.ne',grid,Nat.sub_self,Function.iterate_zero_apply] at j
  have i : 0 < M^N * start M b N := mul_pos (pow_pos (by linarith) _) (start_pos _ _ _)
  exact (inv_lt_comm₀ (by positivity) i).mpr (by linarith)

end
end Radar.Radiation.Signal.Memory
