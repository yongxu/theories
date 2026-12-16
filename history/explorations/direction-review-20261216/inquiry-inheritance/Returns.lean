import PairEcho
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Can usage replace the cost of learning?

The conditional sign law can vary at each node. The action is committed
before that sign. The continuation, context, later fees and decision to
deliver can all depend on it. A leaf carries the actual fee and total
rounding correction. Success can specify *any* further restriction on the
history. The bounds are on joint events, never on a selected conditional
sample of successful learners.
-/

namespace Returns
open MeasureTheory ProbabilityTheory Real
open scoped NNReal
noncomputable section

abbrev Chance := Set.Icc (0 : ℝ) 1
def mean (q : Chance) := 2*q.val - 1
def credit (a y : ℝ) := 2*a*y - a^2

theorem exact (q : Chance) (a : ℝ) :
    q.val * credit a 1 + (1-q.val) * credit a (-1) =
      mean q ^ 2 - (a - mean q)^2 := by
  unfold credit mean
  ring

def contactChance (u v : PairEcho.Site) (x y : ContactEcho.Phase) : Chance :=
  ⟨PairEcho.same u v x y, (PairEcho.normalized u v x y).1, by
    linarith only [(PairEcho.normalized u v x y).2.1, (PairEcho.normalized u v x y).2.2]⟩

/-- In two independent preparations q is computed from the contact law. -/
theorem output (u v : PairEcho.Site) (x y : ContactEcho.Phase) :
    mean (contactChance u v x y) = PairEcho.signal u x * PairEcho.signal v y := by
  simp only [mean, contactChance, PairEcho.probabilitySame]
  ring

theorem contact (u v : PairEcho.Site) (x y : ContactEcho.Phase) (a : ℝ) :
    PairEcho.risk u v x y 0 - PairEcho.risk u v x y a =
      (PairEcho.signal u x * PairEcho.signal v y)^2 -
      (a - PairEcho.signal u x * PairEcho.signal v y)^2 := by
  rw [PairEcho.gain]
  ring

private theorem centered (q : Chance) (z : ℝ) :
    q.val * exp (z * (1 - mean q)) +
    (1-q.val) * exp (z * (-1 - mean q)) ≤ exp (z^2/2) := by
  let r : ℝ≥0 := ⟨q.val,q.property.1⟩
  have hr : r ≤ 1 := q.property.2
  let s : Bool → ℝ := fun b => if b then 1 else -1
  let μ := (PMF.bernoulli r hr).toMeasure
  have hb : ∀ᵐ b ∂μ, s b ∈ Set.Icc (-1 : ℝ) 1 :=
    Filter.Eventually.of_forall fun b => by cases b <;> norm_num [s]
  have eval : ∀ f : Bool → ℝ, (∫ b, f b ∂μ) = q.val*f true + (1-q.val)*f false := by
    intro f
    unfold μ
    rw [PMF.integral_eq_sum, Fintype.sum_bool]
    simp only [PMF.bernoulli_apply, cond_true, cond_false, ENNReal.coe_toReal, smul_eq_mul]
    change (r:ℝ)*f true + ((1-r : ℝ≥0):ℝ)*f false = _
    rw [NNReal.coe_sub hr, NNReal.coe_one]
    rfl
  have h := (hasSubgaussianMGF_of_mem_Icc Measurable.of_discrete.aemeasurable hb).mgf_le z
  unfold mgf at h
  rw [eval s,eval] at h
  have hs : q.val * s true + (1 - q.val) * s false = mean q := by
    simp only [s, Bool.false_eq_true, if_true, if_false, mean]
    ring
  rw [hs] at h
  norm_num [s,Real.norm_of_nonneg] at h
  exact h

/-- The test action can be arbitrary, even outside the range used by
our learners. It is the same action on both branches of this draw. -/
theorem one (q : Chance) (a c v : ℝ) :
    q.val * exp ((c + credit a 1)/12 - (v + mean q^2)/10)
    + (1 - q.val) * exp ((c + credit a (-1))/12 - (v + mean q^2)/10)
    ≤ exp (c/12 - v/10) := by
  let f := c/12 - v/10 + a*mean q/6 - a^2/12 - mean q^2/10
  have shift (y : ℝ) : exp ((c + credit a y)/12 - (v + mean q^2)/10) =
      exp (a/6 * (y - mean q)) * exp f := by
    rw [← exp_add]
    congr 1
    unfold f credit
    ring
  rw [shift,shift,← mul_assoc,← mul_assoc,← add_mul]
  refine (mul_le_mul_of_nonneg_right (centered q (a/6)) (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  unfold f
  linarith only [sq_nonneg (5*a - 6*mean q)]

/-- A context node includes any question, private information or external
randomization prior to another use. A use node permits arbitrary adaptation
after seeing its sign. A stop node records the joint condition of interest. -/
inductive Tree
  | stop (included : Bool) (fee rounding : ℝ)
  | context (q : Chance) (left right : Tree)
  | use (q : Chance) (action : ℝ) (yes no : Tree)

/-- Expected raw earnings and sum of squared conditional means, computed
under exactly the same endogenous continuation. -/
def income : Tree → ℝ
  | .stop _ _ _ => 0
  | .context q l r => q.val * income l + (1 - q.val) * income r
  | .use q a l r => q.val * (credit a 1 + income l) + (1 - q.val) * (credit a (-1) + income r)

def power : Tree → ℝ
  | .stop _ _ _ => 0
  | .context q l r => q.val * power l + (1 - q.val) * power r
  | .use q _ l r => mean q^2 + q.val * power l + (1 - q.val) * power r

theorem ceiling (plan : Tree) : income plan ≤ power plan := by
  induction plan with
  | stop => exact le_rfl
  | context q _ _ hl hr =>
    exact add_le_add (mul_le_mul_of_nonneg_left hl q.property.1)
      (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr q.property.2))
  | use q a l r hl hr =>
    rw [income, power]
    linarith only [exact q a, sq_nonneg (a - mean q), mul_le_mul_of_nonneg_left hl q.property.1,
      mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr q.property.2)]

/-- c is raw usage income so far. v is the realized (predictable) sum
of squared means. The event itself imposes the floors and ceilings.
This prevents treating the distribution on a chosen branch as the prior. -/
def chance (T R V : ℝ) : Tree → ℝ → ℝ → ℝ
  | .stop included fee rounding, c, v =>
    if included = true ∧ T ≤ fee ∧ rounding ≤ R ∧ fee ≤ c + rounding ∧ v ≤ V then 1 else 0
  | .context q l r, c, v =>
    q.val * chance T R V l c v + (1-q.val)*chance T R V r c v
  | .use q a l r, c, v =>
    q.val * chance T R V l (c + credit a 1) (v + mean q^2) +
    (1-q.val) * chance T R V r (c + credit a (-1)) (v + mean q^2)

theorem budget (T R V : ℝ) (plan : Tree) (c v : ℝ) :
    exp ((T-R)/12 - V/10) * chance T R V plan c v ≤ exp (c/12 - v/10) := by
  induction plan generalizing c v with
  | stop included fee rounding =>
    rw [chance]
    split
    · rename_i valid
      rcases valid with ⟨_,h1,h2,h3,h4⟩
      rw [mul_one, exp_le_exp]
      linarith
    · rw [mul_zero]
      exact (exp_pos _).le
  | context q l r hl hr =>
    rw [chance, mul_add, mul_left_comm _ q.val, mul_left_comm _ (1-q.val)]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hl c v) q.property.1)
      (mul_le_mul_of_nonneg_left (hr c v) (sub_nonneg.mpr q.property.2))).trans ?_
    exact le_of_eq (by ring)
  | use q a l r hl hr =>
    rw [chance, mul_add, mul_left_comm _ q.val, mul_left_comm _ (1-q.val)]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hl _ _) q.property.1)
      (mul_le_mul_of_nonneg_left (hr _ _) (sub_nonneg.mpr q.property.2))).trans (one q a c v)

theorem replacement (plan : Tree) (T R V : ℝ) :
    chance T R V plan 0 0 ≤ exp (V/10 - (T-R)/12) := by
  have h := budget T R V plan 0 0
  rw [show V/10 - (T-R)/12 = -((T-R)/12 - V/10) by ring, exp_neg, ← one_div,
    le_div_iff₀ (exp_pos _), mul_comm]
  simpa using h

/-- An untested proposal starts with half a unit. If each new multiplier
is at most 9/5, its first five paid signs cannot authorize delivery. -/
theorem six (n : ℕ) (f : Fin n → ℝ) (lo : ∀ i, 0 ≤ f i) (hi : ∀ i, f i ≤ 9/5)
    (release : 10 ≤ (1/2) * ∏ i, f i) : 6 ≤ n := by
  by_contra! short
  have h : ∏ i, f i ≤ (9/5:ℝ)^n := by
    calc
      _ ≤ ∏ _i : Fin n, (9/5 : ℝ) :=
        Finset.prod_le_prod (fun i _ => lo i) (fun i _ => hi i)
      _ = _ := by simp [div_pow]
  have top : (9/5:ℝ)^n ≤ (9/5:ℝ)^5 := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith only [release, h.trans top]

/-- Each successful search has to get past diagnosis and training. The
fixed 240 also includes F's own 32 signs. Any extra charge is allowed. -/
theorem bill (d e extra : ℕ) (hd : 6 ≤ d) (he : 6 ≤ e) :
    364 ≤ 3*48 + 2*32 + 32 + (12+2+24+3+14+d+1) + (12+2+24+3+14+e+1) + extra := by
  omega

/-- The threshold 271.06 is checked against every fixed deck separately.
This is an upper bound on a joint event with the stated fees, not on the
chance of recovery conditional on two successful proposals. -/
theorem fourPercent (plan : Tree) {V : ℝ} (h : V ≤ 27106/100) :
    chance 364 (3/1024) V plan 0 0 < 1/25 := by
  refine lt_of_le_of_lt (replacement plan _ _ _) ?_
  rw [show V/10 - (364-3/1024)/12 = -((364-3/1024)/12 - V/10) by ring, exp_neg, ← one_div]
  refine one_div_lt_one_div_of_lt (by norm_num) ?_
  refine lt_of_lt_of_le ?_ (exp_monotone (show (3225:ℝ)/1000 ≤ (364-3/1024)/12 - V/10 by linarith))
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 9)
  simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
  norm_num

/-- If the sign is leaked to the forecaster, even a fair coin pays one
unit per use. This breaches the ceiling with zero signal. -/
theorem leaked : (1/2:ℝ)*credit 1 1 + (1/2)*credit (-1) (-1) = 1 ∧
    mean ⟨(1/2:ℝ),by constructor <;> norm_num⟩ = 0 := by
  norm_num [credit,mean]

#print axioms exact
#print axioms output
#print axioms contact
#print axioms one
#print axioms ceiling
#print axioms budget
#print axioms replacement
#print axioms six
#print axioms bill
#print axioms fourPercent
#print axioms leaked
end
end Returns
