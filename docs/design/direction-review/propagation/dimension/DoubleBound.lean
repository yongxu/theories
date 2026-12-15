import GuardedCosts

/-! A bound for savings on doubling is stated solely in terms
of ordinary travel charges. It controls the cost of arbitrarily
many repetitions. The bound itself is a law, not finite data. -/
namespace Relay.Guard
noncomputable section
open Filter Topology Set Radar.CausalCuts
variable {G J : Type*} [AddCommGroup G]
local notation "Label" => ℤ × G
variable {q : G → ℝ} {c : Gauge G} {b : ℝ}

def Savings (q : G → ℝ) (b : ℝ) := ∀ x, 2*q x ≤ q ((2:ℕ) • x)+b

theorem Savings.iterate (s : Savings q b) (x : G) (n : ℕ) :
    (2:ℝ)^n * (q x-b) + b ≤ q ((2^n:ℕ) • x) := by
  induction n with
  | zero => simp
  | succ n h =>
    have t := s ((2^n:ℕ) • x)
    rw [pow_succ',pow_succ',mul_smul]
    linarith

theorem Tracks.ahead (h : Tracks q c) (s : Savings q b) : Ahead q c b := by
  intro x
  have p : Tendsto (fun n : ℕ => (2:ℕ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have t : Tendsto (fun n : ℕ => (q (n • x)-b)/n) atTop (𝓝 (c.time x)) := by
    have k : Tendsto (fun n : ℕ => b/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [sub_div,sub_zero] using (h.limit x).sub k
  rw [← sub_le_iff_le_add]
  apply ge_of_tendsto (t.comp p)
  refine Eventually.of_forall (fun n => ?_)
  change q x-b ≤ (q ((2^n:ℕ) • x)-b)/(↑(2^n:ℕ):ℝ)
  rw [Nat.cast_pow,Nat.cast_ofNat,le_div_iff₀' (by positivity),le_sub_iff_add_le]
  exact s.iterate x n

theorem Tracks.savings (h : Tracks q c) (k : Ahead q c b) : Savings q (2*b) := by
  intro x
  have l := h.lower ((2:ℕ) • x)
  rw [c.copies,Nat.cast_ofNat] at l
  linarith [k x]

end
end Relay.Guard
