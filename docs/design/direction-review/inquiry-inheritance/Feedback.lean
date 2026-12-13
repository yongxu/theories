import Stake
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Protecting a later review while earning from the current block

All balances are integer ticks of 1/1024 unit. The common capacity is
twice the smaller purse. Each pays half the 48-unit opening fee and keeps
half the 96-unit review. Each receives one rounded share of the *whole*
numerator. A positive net means that income strictly exceeds the opening
fee. All sign vectors are allowed.

First fix the actions before the signs arrive. Then give the second half
access to the raw result of the first half. The latter experiment uses
the same 256 rows, scale, prices, reserve and single final settlement.
-/
namespace Feedback
open Stake
variable {I : Type} [Fintype I]

private theorem signed (a y : ℤ) (ok : y = 1 ∨ y = -1) : a*y ≤ |a| := by
  rcases ok with rfl | rfl
  · simpa using le_abs_self a
  · simpa using le_abs_self (-a)

theorem upper (S : ℕ) (a y : I → ℤ) (hy : signs y) :
    numerator S a y ≤ exposure S a := by
  apply Finset.sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_left (signed (a i) _ (hy i))
    (show 0 ≤ 2*(S:ℤ) by omega)
  linarith only [h, sq_nonneg (a i)]

/-- Rounding cannot buy another tick. The upper boundary for receiving r
and the lower boundary for receiving r+1 differ by exactly one numerator
unit, whichever neighbor has even parity. -/
theorem cap (S : ℕ) (hs : 0 < S) (a y : I → ℤ) (hy : signs y)
    (left right dueL dueR : ℤ) (safe : kept S a left right dueL dueR) :
    income S (numerator S a y) ≤ min (left-dueL) (right-dueR) := by
  let r := min (left-dueL) (right-dueR)
  have limit : numerator S a y ≤ allowance S r :=
    (upper S a y hy).trans ((pair_iff S hs a left right dueL dueR).mp safe)
  by_contra! h
  have large : r+1 ≤ income S (numerator S a y) := h
  rw [rounded_iff S hs, mul_add, mul_one] at large
  unfold allowance at limit
  omega

def fee : ℤ := 48 * 512
def reserve : ℤ := 96 * 512
def room (l r : ℤ) := 2 * min l r
def protects (l r : ℤ) (a : I → ℤ) :=
  kept 1024 a (l-fee) (r-fee) reserve reserve
def net (a y : I → ℤ) := income 1024 (numerator 1024 a y) - fee

/-- At or below 192 units there is no positive net on any continuation.
Below that line the distance from it at least doubles after each use. -/
theorem decline (l r : ℤ) (a y : I → ℤ) (safe : protects l r a) (hy : signs y) :
    96 * 1024 ≤ room (l + net a y) (r + net a y) ∧
    room (l + net a y) (r + net a y) ≤ 2 * room l r - 192 * 1024 := by
  have hi := cap 1024 (by decide) a y hy (l-fee) (r-fee) reserve reserve safe
  have low := safe y hy
  unfold room net
  unfold fee reserve at *
  omega

/-- Between blocks one is free to change the forecast after every past
outcome. Each new block again pays the fee and protects G. -/
inductive Blocks (I : Type) [Fintype I] : ℕ → ℤ → ℤ → ℤ → ℤ → Prop
  | done (l r : ℤ) : Blocks I 0 l r l r
  | use {n l r finalL finalR} (a y : I → ℤ)
      (safe : protects l r a) (allowed : signs y)
      (rest : Blocks I n (l + net a y) (r + net a y) finalL finalR) :
      Blocks I (n+1) l r finalL finalR

theorem repeated {n : ℕ} {l r finalL finalR : ℤ} (path : Blocks I n l r finalL finalR) :
    (2:ℤ)^n * (192*1024 - room l r) ≤ 192*1024 - room finalL finalR := by
  induction path with
  | done => simp
  | use a y safe allowed _ ih =>
      rw [pow_succ, mul_assoc]
      apply le_trans _ ih
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by decide) _)
      have h := (decline _ _ a y safe allowed).2
      omega

/-! With 256 rows we can ask exactly when there exists a protected
fixed forecast with a profitable continuation. On the integer grid the line through 100 and 101 is
a lower bound on the square. It bounds profit and exposure in terms
of the same sum of absolute forecasts. -/

private theorem lattice (t : ℤ) : 201 * |t| - 10100 ≤ t^2 := by
  have gap : 0 ≤ (|t| - 100) * (|t| - 101) := by
    by_cases h : |t| ≤ 100
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  linarith only [gap, sq_abs t]

theorem threshold (card : Fintype.card I = 256) (l r : ℤ)
    (a y : I → ℤ) (safe : protects l r a) (hy : signs y) (gain : 0 < net a y) :
    100855 ≤ min l r := by
  have ng : numerator 1024 a y ≤ ∑ i, (1847 * |a i| + 10100) := by
    apply Finset.sum_le_sum
    intro i _
    norm_num
    linarith only [signed (a i) _ (hy i), lattice (a i)]
  have eg : (∑ i, (2249 * |a i| - 10100)) ≤ exposure 1024 a := by
    apply Finset.sum_le_sum
    intro i _
    norm_num
    linarith only [lattice (a i)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul] at ng eg
  have win : 24577 ≤ income 1024 (numerator 1024 a y) := by
    unfold net fee at gain
    omega
  rw [rounded_iff 1024 (by decide)] at win
  have budget := (pair_iff 1024 (by decide) a (l-fee) (r-fee) reserve reserve).mp safe
  unfold allowance fee reserve at budget
  norm_num at ng eg win budget
  have size : 25852 ≤ ∑ i, |a i| := by omega
  have need : 55555548 ≤ exposure 1024 a := by omega
  omega

abbrev First := Fin 4 ⊕ Fin 124
abbrev Last := Fin 128
abbrev Batch := First ⊕ Last

def near : Batch → ℤ := Sum.elim (Sum.elim (fun _ => 100) (fun _ => 101)) (fun _ => 101)

/-- Exact entrance threshold in ticks *per person*, or 196.982421875
units of joint capacity. The witness gains one tick on all positive
outcomes. No availability of this forecast to a learner is assumed. -/
theorem exact_entrance (l r : ℤ) :
    (∃ a y : Batch → ℤ, protects l r a ∧ signs y ∧ 0 < net a y) ↔ 100855 ≤ min l r := by
  constructor
  · rintro ⟨a,y,safe,hy,gain⟩
    exact threshold (by norm_num [Batch, First, Last]) l r a y safe hy gain
  intro enough
  refine ⟨near, fun _ => 1, ?_, fun _ => Or.inl rfl, ?_⟩
  · rw [protects, pair_iff 1024 (by decide)]
    have price : exposure 1024 near = 55555548 := by
      norm_num [exposure, near, Fintype.sum_sum_type, First, Last, nsmul_eq_mul]
    rw [price]
    unfold allowance fee reserve
    omega
  · have best : numerator 1024 near (fun _ => 1) = 50334244 := by
      norm_num [numerator, near, Fintype.sum_sum_type, First, Last, nsmul_eq_mul]
    rw [net, best]
    decide

/-! The first 128 predictions are +1/8. Repeat that action on the last
128 rows if the first raw numerator is nonnegative, abstain otherwise.
The second forecast only takes the first 128 outcomes as input. -/

def entry : ℤ := 188 * 512
def past (x : First → ℤ) := numerator 1024 (fun _ => 128) x
def after (x : First → ℤ) : Last → ℤ := fun _ => if 0 ≤ past x then 128 else 0
def react (y : Batch → ℤ) : Batch → ℤ :=
  Sum.elim (fun _ => 128) (after (fun i => y (.inl i)))

theorem split_batch (y : Batch → ℤ) :
    numerator 1024 (react y) y =
      past (fun i => y (.inl i)) +
      numerator 1024 (after (fun i => y (.inl i))) (fun i => y (.inr i)) := by
  rw [numerator, Fintype.sum_sum_type]
  rfl

private theorem floor_raw (y : Batch → ℤ) (hy : signs y) :
    -35651584 ≤ numerator 1024 (react y) y := by
  let x : First → ℤ := fun i => y (.inl i)
  let z : Last → ℤ := fun i => y (.inr i)
  rw [split_batch]
  change -35651584 ≤ past x + numerator 1024 (after x) z
  by_cases go : 0 ≤ past x
  · have h := lower 1024 (fun _ => 128) z (fun i => hy (.inr i))
    have price : exposure 1024 (fun _ : Last => 128) = 35651584 := by
      norm_num [exposure, Last, nsmul_eq_mul]
    rw [price] at h
    rw [show after x = (fun _ => 128) by funext i; exact if_pos go]
    omega
  · have h := lower 1024 (fun _ => 128) x (fun i => hy (.inl i))
    have price : exposure 1024 (fun _ : First => 128) = 35651584 := by
      norm_num [exposure, First, nsmul_eq_mul]
    rw [price] at h
    change -35651584 ≤ past x at h
    rw [show numerator 1024 (after x) z = 0 by simp [numerator, after, go]]
    omega

private theorem half (card : Fintype.card I = 128) (y : I → ℤ) :
    numerator 1024 (fun _ => 128) y = 262144 * (∑ i, y i) - 2097152 := by
  simp only [numerator, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, card, nsmul_eq_mul]
  norm_num

/-- This feedback rule earns a positive net exactly when fewer than
24 of the 256 signs are negative. This only counts outcomes. -/
theorem gain_iff (y : Batch → ℤ) (hy : signs y) :
    0 < net (react y) y ↔ 208 < ∑ i, y i := by
  let x : First → ℤ := fun i => y (.inl i)
  let z : Last → ℤ := fun i => y (.inr i)
  unfold net fee
  rw [sub_pos, Int.lt_iff_add_one_le, rounded_iff 1024 (by decide), split_batch,
    Fintype.sum_sum_type]
  change _ ≤ past x + numerator 1024 (after x) z ↔ 208 < ∑ i, x i + ∑ i, z i
  have hx : past x = 262144 * (∑ i, x i) - 2097152 :=
    half (by norm_num [First]) x
  by_cases go : 0 ≤ past x
  · rw [show after x = (fun _ => 128) by funext i; exact if_pos go,
        half (by norm_num [Last]) z]
    omega
  · have hz : (∑ i, z i) ≤ ∑ _ : Last, (1:ℤ) := by
      apply Finset.sum_le_sum
      intro i _
      have h : z i = 1 ∨ z i = -1 := hy (.inr i)
      omega
    norm_num [Last, nsmul_eq_mul] at hz
    rw [show numerator 1024 (after x) z = 0 by simp [numerator, after, go]]
    omega

def finish (a y : Batch → ℤ) := room (entry + net a y) (entry + net a y)

/-- Start at 188 pooled units. Any protected fixed forecast leaves at
most 184. Feedback always leaves at least 106, including G's 96, and
reaches 200 on one legal continuation. There is no probability claim. -/
theorem separation :
    room entry entry = 188 * 1024 ∧
    (∀ a y, protects entry entry a → signs y → finish a y ≤ 184 * 1024) ∧
    (∀ y, signs y → 106 * 1024 ≤ finish (react y) y) ∧
    (∃ y, signs y ∧ finish (react y) y = 200 * 1024) := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro a y safe hy
    exact (decline _ _ a y safe hy).2.trans (by decide)
  · intro y hy
    have h : -17408 ≤ income 1024 (numerator 1024 (react y) y) := by
      rw [rounded_iff 1024 (by decide)]
      exact le_trans (by decide) (floor_raw y hy)
    unfold finish room entry net fee
    omega
  · let good : Batch → ℤ := fun _ => 1
    refine ⟨good, fun _ => Or.inl rfl, ?_⟩
    have first : past (fun _ => 1) = 31457280 := by
      norm_num [past, numerator, First, nsmul_eq_mul]
    have total : numerator 1024 (react good) good = 62914560 := by
      rw [split_batch]
      norm_num [good, after, first, numerator, Last, nsmul_eq_mul]
    unfold finish room net
    rw [total]
    decide

#print axioms upper
#print axioms cap
#print axioms decline
#print axioms repeated
#print axioms threshold
#print axioms exact_entrance
#print axioms split_batch
#print axioms gain_iff
#print axioms separation
end Feedback
