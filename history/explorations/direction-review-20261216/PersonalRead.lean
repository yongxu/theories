import CostFromWen

/-!
# What can a person do with their own expected payoff?

Keep the two populations and sampled roles in `CostFromWen.twoMenus`.
The common benefit b is known. It shifts everyone's payoff by the
same amount within each population. The information available before
choice may depend on which of the two roles is the focal actor.

Average over equally likely populations and independently sampled
ordered pairs of roles, conditional on no mutation. All decisions
maximize immediate individual payoff among the options at hand.
-/

namespace PersonalRead

open Dao.Analysis.Probability Dao.Analysis.ActionValue
open Dao.Alignment.CoGovernance Dao.Alignment.CoGovernance.Punishment
open CostFromWen (rules share send sole)

noncomputable section

def d (i : Bool) := 1 - 1 / 10 - share i

def D (b : ℝ) (i : Bool) :=
  wellMixedDefPayoff { rules with b := b } (1 / 10) (share i)

def C (b : ℝ) (i : Bool) :=
  wellMixedCoopPayoff { rules with b := b } (1 / 10) (share i)

def P (b : ℝ) (i : Bool) :=
  wellMixedPunPayoff { rules with b := b } (d i) (1 / 10) (share i)

theorem differences (b : ℝ) :
    (∀ i, D b i ≤ C b i ∧ P b i ≤ C b i) ∧
    P b false - D b false = -(1 / 5) ∧ P b true - D b true = 1 / 5 ∧
    D b true - D b false = (b - 2) / 5 ∧ P b true - P b false = b / 5 := by
  simp only [Bool.forall_bool, D, C, P, d, rules, share, wellMixedPunPayoff,
    wellMixedCoopPayoff, wellMixedDefPayoff]
  constructor
  · repeat' first | constructor | linarith
  · constructor
    · ring
    · exact ⟨by ring, by ring, by ring⟩

/-- With unrestricted action, everyone may choose C. -/
def free (b : ℝ) := (∑ i, max (D b i) (max (C b i) (P b i))) / 2

/-- Identical roles or a pair containing C. These pairs need no information
about the population, since C weakly dominates the other two roles. -/
def other (b : ℝ) (i : Bool) :=
  d i ^ 2 * D b i + share i ^ 2 * P b i +
  ((1 / 10 : ℝ) ^ 2 + 2 * (1 / 10) * (d i + share i)) * C b i

/-- Payoff of each option, weighted by the probability of ONE ordering of D and P. -/
def u (b : ℝ) := (d * share) * D b
def v (b : ℝ) := (d * share) * P b

def informed (b : ℝ) := ((∑ i, other b i) + 2 * value (u b) (v b)) / 2

/-- Loss from unavailable roles, even given the exact population. -/
theorem unavailable (b : ℝ) : free b - informed b = 67 / 250 := by
  have best (i) : max (D b i) (max (C b i) (P b i)) = C b i := by
    rw [max_eq_left ((differences b).1 i).2, max_eq_right ((differences b).1 i).1]
  have low : v b false ≤ u b false := by
    apply mul_le_mul_of_nonneg_left (show P b false ≤ D b false by linarith [(differences b).2.1])
    norm_num [Pi.mul_apply, d, share]
  have high : u b true ≤ v b true := by
    apply mul_le_mul_of_nonneg_left (show D b true ≤ P b true by linarith [(differences b).2.2.1])
    norm_num [Pi.mul_apply, d, share]
  simp only [free, best, informed, value, Fintype.sum_bool, max_eq_left low, max_eq_right high]
  simp only [other, u, v, Pi.mul_apply, D, P, C, d, rules, share, wellMixedPunPayoff,
    wellMixedDefPayoff, wellMixedCoopPayoff]
  ring

variable {M N : Type} [Fintype M] [Fintype N]

/-- Each actor sees only their own signal, in addition to the pair of roles.
The two channels can have different message alphabets. -/
def available (b : ℝ) (kd : FinKernel Bool M) (kp : FinKernel Bool N) :=
  ((∑ i, other b i) + value (through kd (u b)) (through kd (v b)) +
    value (through kp (u b)) (through kp (v b))) / 2

/-- Whichever way a message is used, one of the two error costs is paid.
Choose the smaller. Includes the chance of the ordered encounter. -/
def overlap (K : FinKernel Bool M) :=
  ∑ y, min (1 / 25 * (K false).w y) (9 / 250 * (K true).w y)

theorem oneOrder (b : ℝ) (K : FinKernel Bool M) :
    pairLoss K (d * share) (D b) (P b) = overlap K := by
  let m := fun i => max (u b i) (v b i)
  have lo : u b false - v b false = 1 / 25 := by
    simp only [u, v, Pi.mul_apply, ← mul_sub]
    rw [← neg_sub (P b false), (differences b).2.1]
    norm_num [d, share]
  have hi : v b true - u b true = 9 / 250 := by
    simp only [u, v, Pi.mul_apply, ← mul_sub]
    rw [(differences b).2.2.1]
    norm_num [d, share]
  have total : value (u b) (v b) = ∑ y, through K m y := by
    unfold through
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, (K i).sumEqOne, mul_one]
  change value (u b) (v b) - value (through K (u b)) (through K (v b)) = _
  rw [total, value, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have low : v b false ≤ u b false := by linarith
  have high : u b true ≤ v b true := by linarith
  have a : through K m y - through K (u b) y = 9 / 250 * (K true).w y := by
    simp only [through, Fintype.sum_bool, m, max_eq_left low, max_eq_right high]
    rw [← hi]
    ring
  have e : through K m y - through K (v b) y = 1 / 25 * (K false).w y := by
    simp only [through, Fintype.sum_bool, m, max_eq_left low, max_eq_right high]
    rw [← lo]
    ring
  rw [← a, ← e]
  rcases le_total (through K (u b) y) (through K (v b) y) with h | h
  · rw [max_eq_right h, min_eq_left (sub_le_sub_left h _)]
  · rw [max_eq_left h, min_eq_right (sub_le_sub_left h _)]

/-- For every shared-benefit coefficient and every pair of private channels. -/
theorem split (b : ℝ) (kd : FinKernel Bool M) (kp : FinKernel Bool N) :
    free b - available b kd kp = 67 / 250 + (overlap kd + overlap kp) / 2 := by
  have a := oneOrder b kd
  have e := oneOrder b kp
  change value (u b) (v b) - value (through kd (u b)) (through kd (v b)) = _ at a
  change value (u b) (v b) - value (through kp (u b)) (through kp (v b)) = _ at e
  have h := unavailable b
  unfold informed at h
  unfold available
  linarith

/-- Irrespective of the signal alphabet, the loss per order is bounded
by always choosing D. Identical distributions attain this upper bound. -/
theorem bounds (K : FinKernel Bool M) : 0 ≤ overlap K ∧ overlap K ≤ 9 / 250 := by
  constructor
  · exact Finset.sum_nonneg fun y _ => le_min
      (mul_nonneg (by norm_num) ((K false).nonneg y))
      (mul_nonneg (by norm_num) ((K true).nonneg y))
  · calc
      _ ≤ ∑ y, 9 / 250 * (K true).w y := Finset.sum_le_sum fun _ _ => min_le_right _ _
      _ = _ := by rw [← Finset.mul_sum, (K true).sumEqOne, mul_one]

theorem noSignal (K : FinKernel Bool M) (h : K false = K true) : overlap K = 9 / 250 := by
  unfold overlap
  simp_rw [h, min_eq_right (mul_le_mul_of_nonneg_right
    (by norm_num : (9 : ℝ) / 250 ≤ 1 / 25) ((K true).nonneg _))]
  rw [← Finset.mul_sum, (K true).sumEqOne, mul_one]

/-- The same benchmark as the earlier one-message calculation. -/
theorem oldLoss :
    informed 3 - available 3 (send sole) (send sole) =
      sampledLoss rules d (fun _ => 1 / 10) share (send sole) 1 / 2 := by
  have h := split 3 (send sole) (send sole)
  rw [noSignal (send sole) rfl] at h
  have e : sampledLoss rules d (fun _ => 1 / 10) share (send sole) 1 / 2 = 9 / 250 :=
    CostFromWen.twoMenus.2.2
  linarith [unavailable 3]

private theorem bitLoss (q : Bool → Bool) :
    overlap (send q) = if q false = q true then 9 / 250 else 0 := by
  by_cases h : q false = q true
  · rw [if_pos h]
    exact noSignal _ (congrArg diracDist h)
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases he : y = q false
    · subst y
      norm_num [send, diracDist, h]
    · by_cases hj : y = q true
      · subst y
        norm_num [send, diracDist, Ne.symm h]
      · norm_num [send, diracDist, he, hj]

/-- For a given focal role, the channel may randomize but can only use
the actor's own pre-choice expected payoff. -/
def own (f : Bool → ℝ) (K : FinKernel Bool M) : Prop :=
  ∀ i j, f i = f j → K i = K j

/-- A lossless encoding of either of the two possible own readings.
The scale, role and two candidate populations are known, the index is not. -/
def ownCode (f : Bool → ℝ) : FinKernel Bool Bool := send fun i => decide (f i = f true)

theorem exactOwn (f : Bool → ℝ) : own f (ownCode f) := by
  intro i j h
  simp only [ownCode, send, h]

private theorem exactLoss (f : Bool → ℝ) :
    overlap (ownCode f) = if f false = f true then 9 / 250 else 0 := by
  unfold ownCode
  rw [bitLoss]
  simp

/-- No private recoding of the same reading, including a random one, improves
on the exact reading. -/
theorem bestOwn (b : ℝ) (kd : FinKernel Bool M) (kp : FinKernel Bool N)
    (hd : own (D b) kd) (hp : own (P b) kp) :
    available b kd kp ≤ available b (ownCode (D b)) (ownCode (P b)) := by
  have lower {A : Type} [Fintype A] (f : Bool → ℝ) (K : FinKernel Bool A)
      (h : own f K) : overlap (ownCode f) ≤ overlap K := by
    rw [exactLoss]
    split_ifs with he
    · exact (noSignal _ (h false true he)).symm.le
    · exact (bounds K).1
  linarith [lower _ kd hd, lower _ kp hp, split b kd kp, split b (ownCode (D b)) (ownCode (P b))]

/-- The role comparison is independent of b. Identifiability from a role's
own expected payoff fails at b = 2 for D and b = 0 for P. -/
theorem ownLoss (b : ℝ) :
    informed b - available b (ownCode (D b)) (ownCode (P b)) =
      if b = 2 ∨ b = 0 then 9 / 500 else 0 := by
  have h := split b (ownCode (D b)) (ownCode (P b))
  have hd : D b false = D b true ↔ b = 2 := by
    constructor <;> intro hs <;> linarith [(differences b).2.2.2.1]
  have hp : P b false = P b true ↔ b = 0 := by
    constructor <;> intro hs <;> linarith [(differences b).2.2.2.2]
  simp only [exactLoss, hd, hp] at h
  by_cases e : b = 2
  · have n : b ≠ 0 := by linarith
    rw [if_pos e, if_neg n] at h
    rw [if_pos (Or.inl e)]
    linarith [unavailable b]
  rw [if_neg e] at h
  by_cases n : b = 0
  · rw [if_pos n] at h
    rw [if_pos (Or.inr n)]
    linarith [unavailable b]
  rw [if_neg n] at h
  rw [if_neg (not_or.mpr ⟨e, n⟩)]
  linarith [unavailable b]

/-- The same simple threshold works for both focal roles at b = 3.
At b = 2 even arbitrary finite randomized recodings cannot do better
than the loss of 9/500 attained by the exact readings. -/
def above (t : ℝ) (f : Bool → ℝ) : FinKernel Bool Bool := send fun i => decide (t < f i)

theorem oneBit :
    let kd := above (4 / 5) (D 3)
    let kp := above (4 / 5) (P 3)
    own (D 3) kd ∧ own (P 3) kp ∧ available 3 kd kp = informed 3 := by
  intro kd kp
  have h := split 3 kd kp
  have d0 : overlap kd = 0 := by
    dsimp only [kd, above]
    rw [bitLoss]
    norm_num [D, rules, share, wellMixedDefPayoff]
  have p0 : overlap kp = 0 := by
    dsimp only [kp, above]
    rw [bitLoss]
    norm_num [P, d, rules, share, wellMixedPunPayoff]
  rw [d0, p0] at h
  refine ⟨?_, ?_, ?_⟩
  · intro i j eq
    simp only [kd, above, send, eq]
  · intro i j eq
    simp only [kp, above, send, eq]
  · linarith [unavailable 3]

/-- Zero expected loss in one order needs disjoint supports. Distinct
means or a merely correlated signal are insufficient. -/
theorem zeroIff (K : FinKernel Bool M) :
    overlap K = 0 ↔ ∀ y, ¬ (0 < (K false).w y ∧ 0 < (K true).w y) := by
  have nn (y) := le_min
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 25) ((K false).nonneg y))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 250) ((K true).nonneg y))
  rw [overlap, Finset.sum_eq_zero_iff_of_nonneg (fun y _ => nn y)]
  constructor
  · rintro h y ⟨hf, ht⟩
    exact (lt_min (mul_pos (by norm_num) hf) (mul_pos (by norm_num) ht)).ne'
      (h y (Finset.mem_univ _))
  · intro h y _
    apply le_antisymm _ (nn y)
    by_cases hf : 0 < (K false).w y
    · have ht := not_lt.mp (fun ht => h y ⟨hf, ht⟩)
      exact (min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) ht)
    · exact (min_le_left _ _).trans
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (not_lt.mp hf))

#print axioms differences
#print axioms unavailable
#print axioms oneOrder
#print axioms split
#print axioms bounds
#print axioms noSignal
#print axioms oldLoss
#print axioms exactOwn
#print axioms bestOwn
#print axioms ownLoss
#print axioms oneBit
#print axioms zeroIff

end
end PersonalRead
