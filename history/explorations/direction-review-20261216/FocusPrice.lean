import BranchChoices

/-!
# The three possible pairs of values

For any full indirect binary tree on four equiprobable origins the
gain on the class question and the mutual-information deficit both
depend only on how many of its two branches are specialized. We give
the exact price in nats, not a bound, and realize all three levels.
-/

namespace FocusPrice

open WornPaths Restart ProbeReport GapProbe AdaptiveTrials
open NoisyTrials TwoQuestions TrialInformation BranchChoices
open Dao.Analysis.ActionValue Dao.Analysis.Probability
noncomputable section

def swing (q : ℝ) := q*(1-2*q)
def loss (x : ℝ) := x*(Real.log x-Real.log (1/4))
def price (q : ℝ) := loss ((1+swing q)/4) + loss ((1-swing q)/4)

variable {q : ℝ} {p : Plan}

/-- The two hypotheses with the desired truth value, in order of
their agreement with the received first report. -/
def branch (q : ℝ) (a b y : Bool) := (1-q)*bit q a y + q*bit q b y

private theorem weights (q : ℝ) (m : mixed p.first) (x pos y : Bool) :
    weight q p (AgreementLimit.fst pos) (AgreementLimit.snd pos) (x,y) =
      branch q (BranchChoices.answer p x pos) (other p x pos) y := by
  have diff : get p.first (AgreementLimit.fst pos) ≠ get p.first (AgreementLimit.snd pos) := by
    cases pos
    · exact m.2
    · exact m.1
  simp only [weight,mass,branch,BranchChoices.answer,other,memberOf]
  generalize get p.first (AgreementLimit.fst pos) = i at diff ⊢
  generalize get p.first (AgreementLimit.snd pos) = j at diff ⊢
  cases i <;> cases j <;> cases x <;> simp_all [bit,add_comm]

def winning (q : ℝ) (a b c d y : Bool) := max (branch q b d y) (branch q a c y)
def freq (q : ℝ) (a b c d y : Bool) := (branch q b d y + branch q a c y)/4

private theorem receive (h : Rate q) (m : mixed p.first) (x y : Bool) :
    (mixture h p).w (x,y) =
    freq q (BranchChoices.answer p x true) (BranchChoices.answer p x false) (other p x true) (other p x false) y := by
  unfold freq
  rw [← weights q m x false,← weights q m x true]
  simp only [mixture,NoisyTrials.report,weight,AgreementLimit.fst,AgreementLimit.snd,Bool.false_eq_true,
    if_false,if_true]
  ring

private theorem gain (r : Rate q) (a b c d : Bool) (split : a ≠ b)
    (missing : a ≠ c ∨ b ≠ d) :
    winning q a b c d true + winning q a b c d false =
      2*parity q + (if c = d then swing q else 0) := by
  have low : q*(1-q) ≤ (1-q)*(1-q) :=
    mul_le_mul_of_nonneg_right (by linarith [r.2]) (by linarith [r.2])
  have mid : q*q ≤ q*(1-q) := mul_le_mul_of_nonneg_left (by linarith [r.2]) r.1
  have big : q*(1-q)+q*(1-q) ≤ q*q+(1-q)*(1-q) := by nlinarith [sq_nonneg (1-2*q)]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [winning,branch,bit] at split missing ⊢
  all_goals
    repeat first | rw [max_eq_left (by linarith only [low,mid,big])]
                 | rw [max_eq_right (by linarith only [low,mid,big])]
    unfold parity
    try unfold swing
    ring

private theorem payment (q : ℝ) (a b c d : Bool) (split : a ≠ b) :
    loss (freq q a b c d true) + loss (freq q a b c d false) =
      if c = d then price q else 0 := by
  have z : loss (1/4) = 0 := by simp [loss]
  cases a <;> cases b <;> cases c <;> cases d <;> simp [freq,branch,bit] at split ⊢
  all_goals first
    | (unfold price swing; congr 1 <;> apply congrArg loss <;> ring1)
    | (unfold price swing; rw [add_comm]; congr 1 <;> apply congrArg loss <;> ring1)
    | (refine Eq.trans ?_ (show loss (1/4) + loss (1/4) = 0 by rw [z,add_zero])
       apply congrArg₂ (· + ·) <;> apply congrArg loss <;> ring1)

theorem accuracyExact (r : Rate q) (f : full p) (n : indirect p) :
    best q p .agree = parity q + specialized p * swing q / 4 := by
  have m := halves f n.1
  have row (x : Bool) :
      (∑ y, max (weight q p .delay .hold (x,y)) (weight q p .reverse .pass (x,y))) =
      2*parity q + cost p x * swing q := by
    have d := differs f m x
    have g := gain r _ _ _ _ d (excludes (n.2 x) d)
    have limb (y : Bool) : max (weight q p .delay .hold (x,y)) (weight q p .reverse .pass (x,y)) =
        winning q (BranchChoices.answer p x true) (BranchChoices.answer p x false) (other p x true) (other p x false) y :=
      congrArg₂ max (weights q m x false y) (weights q m x true y)
    rw [Fintype.sum_bool,limb,limb,g]
    unfold cost
    split <;> simp
  change (∑ w, max (weight q p .delay .hold w) (weight q p .reverse .pass w))/4 = _
  rw [Fintype.sum_prod_type,Fintype.sum_bool,row,row]
  simp only [specialized,Nat.cast_add]
  ring

theorem informationExact (r : Rate q) (f : full p) (n : indirect p) :
    information r late - information r p = specialized p * price q := by
  have m := halves f n.1
  have row (x : Bool) : (∑ y, loss ((mixture r p).w (x,y))) = cost p x * price q := by
    rw [Fintype.sum_bool,receive r m,receive r m,payment _ _ _ _ _ (differs f m x)]
    unfold cost
    split <;> simp
  rw [TrialInformation.exact]
  change (∑ w, loss ((mixture r p).w w)) = _
  rw [Fintype.sum_prod_type,Fintype.sum_bool,row,row]
  simp only [specialized,Nat.cast_add,add_mul]

#print axioms accuracyExact
#print axioms informationExact

end
end FocusPrice
